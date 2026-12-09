section \<open>Implementation of PR\&R: infrastructure and memory wrappers\<close>
theory PRR_Impl_Base
  imports
    PRR_Memory.PRR_Memory
    "PRR_LLVM_Base.Hnr_Primitives_Experiment"
    "PRR_LLVM_Base.NREST_Automation"
    "PRR_LLVM_Base.Refine_Heuristics"
begin

hide_const (open) Word.slice


section \<open>Cost bundle\<close>

abbreviation elementary_operations :: "string set" where
  "elementary_operations \<equiv> {''load'', ''store'', ''ofs_ptr'', ''add'', ''sub'', ''mul'', ''icmp_eq'', ''icmp_slt'',
     ''if'', ''call'', ''malloc'', ''free'', ''ptrcmp_eq''}"

definition one_of_each_operation :: "(string, nat) acost" where
  "one_of_each_operation = acostC (\<lambda>x. if x \<in> elementary_operations then 1 else 0)"

definition each_operation :: "nat \<Rightarrow> ecost" where "each_operation k = lift_acost (k *m one_of_each_operation)"

lemma each_operation_add: "each_operation a + each_operation b = each_operation (a + b)"
  unfolding each_operation_def lift_acost_def costmult_def one_of_each_operation_def
  by (simp add: plus_acost_alt distrib_right comp_def)

lemma each_operation_mono: "a \<le> b \<Longrightarrow> each_operation a \<le> each_operation b"
  unfolding each_operation_def lift_acost_def costmult_def less_eq_acost_def one_of_each_operation_def
  by auto

lemma each_operation_0[simp]: "each_operation 0 = 0"
  unfolding each_operation_def lift_acost_def costmult_def one_of_each_operation_def zero_acost_def
  by (simp add: zero_enat_def comp_def)

lemma wfR2_each_operation[simp]: "wfR2 (k *m one_of_each_operation)"
  unfolding wfR2_def costmult_def one_of_each_operation_def
  by (rule finite_subset[of _ elementary_operations]) auto

lemma each_operation_atom1: "n \<in> elementary_operations \<Longrightarrow> cost n (1::enat) \<le> each_operation 1"
  unfolding each_operation_def lift_acost_def costmult_def less_eq_acost_def one_of_each_operation_def cost_def zero_acost_def
  by (auto simp: one_enat_def)

lemma each_operation_atom: assumes "n \<in> elementary_operations" "r \<le> each_operation k" shows "cost n (1::enat) + r \<le> each_operation (Suc k)"
proof -
  have "cost n 1 + r \<le> each_operation 1 + each_operation k" by (rule add_mono[OF each_operation_atom1[OF assms(1)] assms(2)])
  also have "\<dots> = each_operation (Suc k)" by (simp add: each_operation_add)
  finally show ?thesis .
qed

lemma each_operation_each_operation: assumes "r \<le> each_operation k" shows "each_operation a + r \<le> each_operation (a + k)"
proof -
  have "each_operation a + r \<le> each_operation a + each_operation k" by (rule add_left_mono[OF assms])
  also have "\<dots> = each_operation (a + k)" by (rule each_operation_add)
  finally show ?thesis .
qed

lemma each_operation_refl: "each_operation a \<le> each_operation a" by simp
lemma each_operation_zero: "(0::ecost) \<le> each_operation 0" by simp

lemmas each_operation_intros = each_operation_atom each_operation_each_operation each_operation_atom1 each_operation_refl each_operation_zero

lemma cost_enat_Suc0: "cost n (enat (Suc 0)) = cost n (1::enat)" by (simp add: one_enat_def)

lemmas each_operation_norm = lift_acost_propagate lift_acost_cost cost_enat_Suc0 add.assoc add_0_left add_0_right

method uc_le = ((simp only: each_operation_norm)?, (rule each_operation_intros insertI1 insertI2)+)

text \<open>Turning a bound with a schematic count into an arithmetic side condition.\<close>
lemma each_operation_leI: "t \<le> each_operation c \<Longrightarrow> c \<le> k \<Longrightarrow> t \<le> each_operation k"
  using each_operation_mono order_trans by blast

lemma each_operation_plus_leI: "t \<le> each_operation c \<Longrightarrow> c + a \<le> b \<Longrightarrow> t + each_operation a \<le> each_operation b"
  using add_right_mono[of t "each_operation c" "each_operation a"] each_operation_add each_operation_mono order_trans by metis

lemma lift_one_of_each_operation: "lift_acost (k *m one_of_each_operation) = each_operation k" by (simp add: each_operation_def)

lemma loop_body_UcI:
  assumes "I'" "t \<le> each_operation c" "c + a \<le> b"
  shows "Some t \<le> loop_body_condition I' (a *m one_of_each_operation) (b *m one_of_each_operation)"
  apply (rule loop_body_conditionI)
  subgoal using assms each_operation_mono[of a b] by (simp add: lift_one_of_each_operation)
  subgoal using each_operation_plus_leI[OF assms(2,3)] by (simp add: lift_one_of_each_operation)
  subgoal by fact
  done

lemma loop_exit_UcI:
  assumes "a \<le> b" "Some (each_operation (b - a) + (t' + (t + cost ''call'' 1))) \<le> Qs"
  shows "Some t' \<le> loop_exit_condition Qs t (a *m one_of_each_operation) (b *m one_of_each_operation)"
  apply (rule loop_exit_conditionI)
  using assms by (simp add: costmult_minus_distrib lift_one_of_each_operation)

lemma SPEC_postI: "P v \<Longrightarrow> t \<le> T v \<Longrightarrow> Some t \<le> (if P v then Some (T v) else None)"
  by simp


lemma minus_0_acost: "x - (0::ecost) = x"
  by (cases x) (auto simp: minus_acost_alt zero_acost_def)

text \<open>Using a proved specification of a called program inside a VCG proof.\<close>
lemma gwp_SPEC_final:
  fixes m :: "('a, ecost) nrest"
  assumes "m \<le> SPEC P T" and "\<And>r. P r \<Longrightarrow> Some (t + T r) \<le> Q r"
  shows "Some t \<le> gwp m Q"
  apply (rule gwp_conseq4[OF assms(1)[unfolded SPEC_def, THEN gwp_specifies_rev_I]])
  using assms(2) by (auto simp: minus_0_acost split: if_splits)

section \<open>Arithmetic on 64 bit signed words\<close>

abbreviation "word_bound \<equiv> max_snat 64"

definition add_op :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "add_op a b = doN { ASSERT (a + b < word_bound); SPECc2 ''add'' (+) a b }"
definition sub_op :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "sub_op a b = doN { ASSERT (b \<le> a); SPECc2 ''sub'' (-) a b }"
definition mul_op :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "mul_op a b = doN { ASSERT (a * b < word_bound); SPECc2 ''mul'' (*) a b }"
definition eq_op :: "nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "eq_op a b = SPECc2 ''icmp_eq'' (=) a b"
definition less_op :: "nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "less_op a b = SPECc2 ''icmp_slt'' (<) a b"

lemmas arith_defs = add_op_def sub_op_def mul_op_def eq_op_def less_op_def

section \<open>Memory access\<close>

text \<open>The header of the memory holds the base address of each region, so an
  access to region \<open>k\<close> at offset \<open>i\<close> costs two loads and one addition.\<close>

definition mem_read :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "mem_read mem k i = doN {
     b \<leftarrow> mop_array_nth mem k;
     j \<leftarrow> add_op b i;
     v \<leftarrow> mop_array_nth mem j;
     RETURNT v }"

definition mem_write :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "mem_write mem k i v = doN {
     b \<leftarrow> mop_array_nth mem k;
     j \<leftarrow> add_op b i;
     mem \<leftarrow> mop_array_upd mem j v;
     RETURNT mem }"

definition matrix_index :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "matrix_index n s t = doN { a \<leftarrow> mul_op s n; r \<leftarrow> add_op a t; RETURNT r }"

text \<open>Rewriting eta-contracts continuations such as \<open>\<lambda>x. RETURNT x\<close>; this arity
  rule makes the monadify phase of sepref eta-expand them again.\<close>
lemma bindT_arity[sepref_monadify_arity]:
  "NREST.bindT \<equiv> \<lambda>\<^sub>2m f. SP NREST.bindT$m$(\<lambda>\<^sub>2x. f$x)"
  by (simp add: APP_def PROTECT2_def)

abbreviation "nat64_assn \<equiv> snat_assn' TYPE(64)"
abbreviation "nat64_array_assn \<equiv> array_assn nat64_assn"

sepref_register mem_read mem_write matrix_index

sepref_def mem_read_impl is "uncurry2 mem_read" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding mem_read_def arith_defs PR_CONST_def nres_acost_bind_assoc
  by sepref

sepref_def mem_write_impl is "uncurry3 mem_write" :: "nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding mem_write_def arith_defs PR_CONST_def nres_acost_bind_assoc by sepref

sepref_def matrix_index_impl is "uncurry2 matrix_index" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding matrix_index_def arith_defs PR_CONST_def nres_acost_bind_assoc by sepref

context prr_csr
begin

definition header_ok :: "nat list \<Rightarrow> bool" where
  "header_ok mem \<longleftrightarrow> length mem = memory_size n m' \<and> (\<forall>k<num_regions. mem ! k = region_base n m' k)"

lemma well_formed_memory_header'[simp]: "well_formed_memory mem \<Longrightarrow> header_ok mem"
  by (simp add: header_ok_def well_formed_memory_def)

lemma header_ok_region_set[simp]: "header_ok mem \<Longrightarrow> header_ok (region_set k i v mem)"
  by (simp add: header_ok_def region_set_header)

lemma header_ok_len: "header_ok mem \<Longrightarrow> length mem = memory_size n m'" by (simp add: header_ok_def)

lemma memory_size_lt: "memory_size n m' < word_bound"
  using size_ok by (simp add: max_snat_def)

lemma num_regions_le_memory_size: "num_regions \<le> memory_size n m'"
  by (simp add: memory_size_def region_base_ge_num_regions)

lemma nn_lt: "n * n < word_bound"
proof -
  have "n * n \<le> memory_size n m'" by (simp add: region_base_vals)
  then show ?thesis using memory_size_lt by simp
qed

lemma n_lt: "n < word_bound"
proof -
  have "n \<le> memory_size n m'" by (simp add: region_base_vals)
  then show ?thesis using memory_size_lt by simp
qed

lemma tree_parent_lt[simp]: "p \<le> n \<Longrightarrow> p \<noteq> 0 \<Longrightarrow> p - 1 < n"
  by simp

lemma matrix_index_lt_minus_one[simp]: "s < n \<Longrightarrow> p \<le> n \<Longrightarrow> p \<noteq> 0 \<Longrightarrow> s * n + (p - 1) < n * n"
  by (rule matrix_index_lt) auto

lemma matrix_index_lt_minus_one'[simp]: "s < n \<Longrightarrow> p \<le> n \<Longrightarrow> Suc 0 \<le> p \<Longrightarrow> s * n + p - Suc 0 < n * n"
  using matrix_index_lt[of s "p - 1"] by simp

lemma mem_read_spec:
  assumes "header_ok mem" "k < num_regions" "i < region_size n m' k"
  shows "mem_read mem k i \<le> SPEC (\<lambda>v. v = region_get k i mem) (\<lambda>_. each_operation 5)"
proof -
  have k: "k < length mem" using assms num_regions_le_memory_size by (simp add: header_ok_def)
  have b: "mem ! k + i < word_bound" "mem ! k + i < length mem"
    using assms region_base_lt_memory_size[OF assms(2,3)] memory_size_lt by (auto simp: header_ok_def)
  show ?thesis
    unfolding mem_read_def SPEC_def arith_defs
    apply (rule gwp_specifies_I)
    unfolding SPECc2_def mop_array_nth_def mop_list_get_def
    apply (refine_vcg \<open>-\<close>)
    using k b apply (all \<open>(simp; fail)?\<close>)
    apply (rule SPEC_postI)
    using assms apply (simp add: region_get_def header_ok_def)
    apply (rule each_operation_leI, uc_le)
    apply simp
    done
qed

lemma mem_write_spec:
  assumes "header_ok mem" "k < num_regions" "i < region_size n m' k"
  shows "mem_write mem k i v \<le> SPEC (\<lambda>r. r = region_set k i v mem) (\<lambda>_. each_operation 5)"
proof -
  have k: "k < length mem" using assms num_regions_le_memory_size by (simp add: header_ok_def)
  have b: "mem ! k + i < word_bound" "mem ! k + i < length mem"
    using assms region_base_lt_memory_size[OF assms(2,3)] memory_size_lt by (auto simp: header_ok_def)
  show ?thesis
    unfolding mem_write_def SPEC_def arith_defs
    apply (rule gwp_specifies_I)
    unfolding SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
    apply (refine_vcg \<open>-\<close>)
    using k b apply (all \<open>(simp; fail)?\<close>)
    apply (rule SPEC_postI)
    using assms apply (simp add: region_set_def header_ok_def)
    apply (rule each_operation_leI, uc_le)
    apply simp
    done
qed

lemma matrix_index_spec:
  assumes "s < n" "t < n"
  shows "matrix_index n s t \<le> SPEC (\<lambda>r. r = s * n + t) (\<lambda>_. each_operation 2)"
proof -
  have "s * n \<le> n * n" using assms by simp
  then have a: "s * n < word_bound" using nn_lt by linarith
  have b: "s * n + t < word_bound" using matrix_index_lt[OF assms] nn_lt by linarith
  show ?thesis
    unfolding matrix_index_def SPEC_def arith_defs
    apply (rule gwp_specifies_I)
    unfolding SPECc2_def
    apply (refine_vcg \<open>-\<close>)
    using a b apply (all \<open>(simp; fail)?\<close>)
    apply (rule SPEC_postI)
     apply simp
    apply (rule each_operation_leI, uc_le)
    apply simp
    done
qed

lemmas mem_read_rule = gwp_SPEC_final[OF mem_read_spec]
lemmas mem_write_rule = gwp_SPEC_final[OF mem_write_spec]
lemmas matrix_index_rule = gwp_SPEC_final[OF matrix_index_spec]

end


section \<open>Constant-time updates of the linked structures\<close>

definition settled_order_push_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "settled_order_push_prog n mem s x = doN {
     l \<leftarrow> mem_read mem 13 s;
     i \<leftarrow> matrix_index n s l;
     mem \<leftarrow> mem_write mem 5 i x;
     l1 \<leftarrow> add_op l 1;
     mem \<leftarrow> mem_write mem 13 s l1;
     RETURNT mem }"

definition stack_remove_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "stack_remove_prog n mem s t = doN {
     i \<leftarrow> matrix_index n s t;
     p \<leftarrow> mem_read mem 7 i;
     f \<leftarrow> mem_read mem 6 i;
     bp \<leftarrow> eq_op p 0;
     mem \<leftarrow> MIf bp (mem_write mem 14 s f) (doN { p1 \<leftarrow> sub_op p 1; j \<leftarrow> matrix_index n s p1; mem_write mem 6 j f });
     bellman_ford \<leftarrow> eq_op f 0;
     mem \<leftarrow> MIf bellman_ford (RETURNT mem) (doN { f1 \<leftarrow> sub_op f 1; j \<leftarrow> matrix_index n s f1; mem_write mem 7 j p });
     mem \<leftarrow> mem_write mem 8 i 0;
     RETURNT mem }"

definition stack_push_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "stack_push_prog n mem s t = doN {
     h \<leftarrow> mem_read mem 14 s;
     i \<leftarrow> matrix_index n s t;
     mem \<leftarrow> mem_write mem 6 i h;
     mem \<leftarrow> mem_write mem 7 i 0;
     bh \<leftarrow> eq_op h 0;
     mem \<leftarrow> MIf bh (RETURNT mem) (doN { h1 \<leftarrow> sub_op h 1; j \<leftarrow> matrix_index n s h1; t1 \<leftarrow> add_op t 1; mem_write mem 7 j t1 });
     t1 \<leftarrow> add_op t 1;
     mem \<leftarrow> mem_write mem 14 s t1;
     mem \<leftarrow> mem_write mem 8 i 1;
     RETURNT mem }"

definition sources_via_push_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "sources_via_push_prog n mem x u s = doN {
     i \<leftarrow> matrix_index n x u;
     c \<leftarrow> mem_read mem 11 i;
     j \<leftarrow> matrix_index n x s;
     mem \<leftarrow> mem_write mem 12 j c;
     s1 \<leftarrow> add_op s 1;
     mem \<leftarrow> mem_write mem 11 i s1;
     RETURNT mem }"

definition queue_push_prog :: "nat list \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "queue_push_prog mem s = doN {
     q \<leftarrow> mem_read mem 17 0;
     mem \<leftarrow> mem_write mem 15 q s;
     q1 \<leftarrow> add_op q 1;
     mem \<leftarrow> mem_write mem 17 0 q1;
     mem \<leftarrow> mem_write mem 16 s 1;
     RETURNT mem }"

definition queue_pop_prog :: "nat list \<Rightarrow> (nat list \<times> nat, ecost) nrest" where
  "queue_pop_prog mem = doN {
     q \<leftarrow> mem_read mem 17 0;
     q1 \<leftarrow> sub_op q 1;
     u \<leftarrow> mem_read mem 15 q1;
     mem \<leftarrow> mem_write mem 17 0 q1;
     mem \<leftarrow> mem_write mem 16 u 0;
     RETURNT (mem, u) }"

sepref_register settled_order_push_prog stack_remove_prog stack_push_prog sources_via_push_prog queue_push_prog queue_pop_prog

sepref_def settled_order_push_impl is "uncurry3 settled_order_push_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding settled_order_push_prog_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")?
  by sepref

sepref_def stack_remove_impl is "uncurry3 stack_remove_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding stack_remove_prog_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def stack_push_impl is "uncurry3 stack_push_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding stack_push_prog_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def sources_via_push_impl is "uncurry4 sources_via_push_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding sources_via_push_prog_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def queue_push_impl is "uncurry queue_push_prog" :: "nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding queue_push_prog_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def queue_pop_impl is "queue_pop_prog" :: "nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_assn"
  unfolding queue_pop_prog_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

text \<open>The standard proof method for a program whose callees have been specified.\<close>
method spec_vcg uses rules =
  (rule gwp_specifies_I, (unfold SPECc2_def)?,
   refine_vcg \<open>-\<close> rules: rules If_le_rule)

lemma Some_le_SomeI: "t \<le> T \<Longrightarrow> Some t \<le> Some T" by simp

text \<open>Finishing a postcondition goal: either the result is not the specified one,
  which contradicts the hypotheses, or the accumulated cost has to be bounded.\<close>
method spec_post uses simps splits =
  ((simp add: simps split: splits; fail) | (rule Some_le_SomeI, rule each_operation_leI, uc_le, simp))

context prr_csr
begin

lemmas mem_rules = mem_read_rule mem_write_rule matrix_index_rule

lemma settled_order_push_prog_spec:
  assumes "header_ok mem" "s < n" "region_get 13 s mem < n"
  shows "settled_order_push_prog n mem s x \<le> SPEC (\<lambda>r. r = settled_order_push s x mem) (\<lambda>_. each_operation 20)"
  unfolding settled_order_push_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule matrix_index_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: settled_order_push_def assms)?\<close>)
  done

lemma stack_remove_prog_spec:
  assumes "header_ok mem" "s < n" "t < n" "region_get 7 (s*n+t) mem \<le> n" "region_get 6 (s*n+t) mem \<le> n"
  shows "stack_remove_prog n mem s t \<le> SPEC (\<lambda>r. r = stack_remove s t mem) (\<lambda>_. each_operation 40)"
  unfolding stack_remove_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule matrix_index_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: stack_remove_def Let_def assms)?\<close>)
  done

lemma stack_push_prog_spec:
  assumes "header_ok mem" "s < n" "t < n" "region_get 14 s mem \<le> n"
  shows "stack_push_prog n mem s t \<le> SPEC (\<lambda>r. r = stack_push s t mem) (\<lambda>_. each_operation 40)"
  unfolding stack_push_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule matrix_index_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: stack_push_def Let_def assms)?\<close>)
  done

lemma sources_via_push_prog_spec:
  assumes "header_ok mem" "x < n" "u < n" "s < n"
  shows "sources_via_push_prog n mem x u s \<le> SPEC (\<lambda>r. r = sources_via_push x u s mem) (\<lambda>_. each_operation 20)"
  unfolding sources_via_push_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule matrix_index_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: sources_via_push_def assms)?\<close>)
  done

lemma queue_push_prog_spec:
  assumes "header_ok mem" "s < n" "region_get 17 0 mem < n"
  shows "queue_push_prog mem s \<le> SPEC (\<lambda>r. r = queue_push s mem) (\<lambda>_. each_operation 25)"
  unfolding queue_push_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule matrix_index_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: queue_push_def assms)?\<close>)
  done

lemma queue_pop_prog_spec:
  assumes "header_ok mem" "0 < region_get 17 0 mem" "region_get 17 0 mem \<le> n" "region_get 15 (region_get 17 0 mem - 1) mem < n"
  shows "queue_pop_prog mem \<le> SPEC (\<lambda>(r,u). r = queue_pop mem \<and> u = region_get 15 (region_get 17 0 mem - 1) mem) (\<lambda>_. each_operation 25)"
  unfolding queue_pop_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule matrix_index_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: queue_pop_def assms)?\<close>)
  done

end


section \<open>From memory to the abstract state\<close>

lemma spec_weaken: "m \<le> SPEC P T \<Longrightarrow> (\<And>r. P r \<Longrightarrow> P' r) \<Longrightarrow> m \<le> SPEC P' T"
  unfolding SPEC_def by (erule order_trans) (auto simp: le_fun_def)

lemma list_segment_head: "list_segment f h xs e \<Longrightarrow> h = e \<or> (\<exists>y\<in>set xs. h = Suc y)"
  by (cases xs) auto

lemma list_segment_ptr: "list_segment f h xs e \<Longrightarrow> t \<in> set xs \<Longrightarrow> f t = e \<or> (\<exists>y\<in>set xs. f t = Suc y)"
proof (induction xs arbitrary: h)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  then have sx: "list_segment f (f x) xs e" by simp
  show ?case
  proof (cases "t = x")
    case True then show ?thesis using list_segment_head[OF sx] by auto
  next
    case False then show ?thesis using Cons.IH[OF sx] Cons.prems(2) by auto
  qed
qed

lemma prev_links_ptr: "prev_links p a xs \<Longrightarrow> t \<in> set xs \<Longrightarrow> p t = a \<or> (\<exists>y\<in>set xs. p t = Suc y)"
proof (induction xs arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "t = x")
    case True then show ?thesis using Cons.prems(1) by simp
  next
    case False
    then have "p t = Suc x \<or> (\<exists>y\<in>set xs. p t = Suc y)" using Cons.IH[of "Suc x"] Cons.prems by simp
    then show ?thesis by auto
  qed
qed

lemma list_segment_next: "list_segment f h (ys1 @ y # ys2) 0 \<Longrightarrow> f y = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)"
proof -
  assume "list_segment f h (ys1 @ y # ys2) 0"
  then obtain c where "list_segment f c (y # ys2) 0" by (auto simp: list_segment_append)
  then have "list_segment f (f y) ys2 0" by simp
  then show ?thesis by (rule list_segment_nil_head)
qed

context prr_csr
begin

lemma well_formed_settled_order': "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> region_get 13 s mem \<le> n"
  by (simp add: well_formed_memory_def well_formed_settled_order_def)

lemma alpha_settled_order_len: assumes "well_formed_memory mem" "s < n" shows "length (alpha_settled_order mem s) = region_get 13 s mem"
  using well_formed_settled_order'[OF assms] assms by (simp add: alpha_simps min_def)

lemma alpha_settled_order_nth: assumes "well_formed_memory mem" "s < n" "p < length (alpha_settled_order mem s)" shows "alpha_settled_order mem s ! p = region_get 5 (s*n+p) mem"
  using well_formed_settled_order'[OF assms(1,2)] assms by (simp add: alpha_simps min_def)

lemma alpha_settled_order_range: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> p < length (alpha_settled_order mem s) \<Longrightarrow> alpha_settled_order mem s ! p < n"
  using alpha_settled_order_nth[of mem s p] alpha_settled_order_len[of mem s] by (simp add: well_formed_memory_def well_formed_settled_order_def)

lemma wfG:
  "well_formed_memory mem \<Longrightarrow> x \<le> n \<Longrightarrow> region_get 18 x mem = off ! x"
  "well_formed_memory mem \<Longrightarrow> j < m' \<Longrightarrow> region_get 19 j mem = dst ! j"
  "well_formed_memory mem \<Longrightarrow> j < m' \<Longrightarrow> region_get 20 j mem = wt ! j"
  by (simp_all add: well_formed_memory_def well_formed_graph_def)

lemma PS_range: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha_parent mem s t < n \<and> alpha_first_hop mem s t < n"
  by (simp add: well_formed_memory_def well_formed_parent_first_hop_def alpha_simps)

lemma ptr_range: "well_formed_memory mem \<Longrightarrow> e < m' \<Longrightarrow> alpha_edge_pointer mem e \<le> n"
  by (simp add: well_formed_memory_def well_formed_parent_first_hop_def alpha_simps)

lemma C_head: "well_formed_memory mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow>
    region_get 11 (x*n+u) mem = (case alpha_sources_via mem x u of [] \<Rightarrow> 0 | y # _ \<Rightarrow> Suc y)"
  using well_formed_sources_via_alpha[of mem x u] unfolding well_formed_sources_via_def by (auto intro: list_segment_nil_head)

lemma C_next:
  assumes "well_formed_memory mem" "x < n" "u < n" "alpha_sources_via mem x u = ys1 @ y # ys2"
  shows "region_get 12 (x*n+y) mem = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)"
proof -
  have "list_segment (region_row 12 x mem) (region_get 11 (x*n+u) mem) (ys1 @ y # ys2) 0"
    using well_formed_sources_via_alpha[OF assms(1-3)] assms(4) unfolding well_formed_sources_via_def by simp
  then have "region_row 12 x mem y = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" by (rule list_segment_next)
  moreover have "y < n" using alpha_sources_via_range[OF assms(1-3)] assms(4) by auto
  ultimately show ?thesis using assms(2) by (simp add: region_row_def)
qed

lemma C_mem_range: "well_formed_memory mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> alpha_sources_via mem x u = ys1 @ y # ys2 \<Longrightarrow> y < n"
  using alpha_sources_via_range[of mem x u] by auto

lemma H_ptrs:
  assumes "well_formed_memory mem" "s < n" "t \<in> set (alpha_stack mem s)"
  shows "region_get 6 (s*n+t) mem \<le> n" "region_get 7 (s*n+t) mem \<le> n"
proof -
  have H: "doubly_linked (region_row 6 s mem) (region_row 7 s mem) (region_get 14 s mem) (alpha_stack mem s)" "set (alpha_stack mem s) \<subseteq> {..<n}"
    using well_formed_stack_alpha[OF assms(1,2)] unfolding well_formed_stack_def by simp_all
  have t: "t < n" using H(2) assms(3) by auto
  have "region_row 6 s mem t = 0 \<or> (\<exists>y\<in>set (alpha_stack mem s). region_row 6 s mem t = Suc y)"
    using list_segment_ptr[of "region_row 6 s mem" _ "alpha_stack mem s" 0 t] H(1) assms(3) unfolding doubly_linked_def by blast
  then show "region_get 6 (s*n+t) mem \<le> n" using H(2) t by (auto simp: region_row_def)
  have "region_row 7 s mem t = 0 \<or> (\<exists>y\<in>set (alpha_stack mem s). region_row 7 s mem t = Suc y)"
    using prev_links_ptr[of "region_row 7 s mem" 0 "alpha_stack mem s" t] H(1) assms(3) unfolding doubly_linked_def by blast
  then show "region_get 7 (s*n+t) mem \<le> n" using H(2) t by (auto simp: region_row_def)
qed

lemma Htop_le: assumes "well_formed_memory mem" "s < n" shows "region_get 14 s mem \<le> n"
proof (cases "alpha_stack mem s")
  case Nil then show ?thesis using Htop_hd[OF assms] by simp
next
  case (Cons x xs)
  then have "x < n" using alpha_stack_range[OF assms(1), of x s] by simp
  then show ?thesis using Htop_hd[OF assms] Cons by simp
qed

lemma alpha_queue_distinct: "well_formed_memory mem \<Longrightarrow> distinct (alpha_queue mem)"
  by (simp add: well_formed_memory_def well_formed_queue_def alpha_queue_well_formed_memory)

lemma Q_room:
  assumes "well_formed_memory mem" "s < n" "s \<notin> set (alpha_queue mem)"
  shows "region_get 17 0 mem < n"
proof -
  have "set (alpha_queue mem) \<subseteq> {..<n} - {s}" using alpha_queue_range[OF assms(1)] assms(3) by auto
  then have "card (set (alpha_queue mem)) \<le> card ({..<n} - {s})" by (intro card_mono) auto
  also have "\<dots> = n - 1" using assms(2) by simp
  finally show ?thesis
    using distinct_card[OF alpha_queue_distinct[OF assms(1)]] alpha_queue_len[OF assms(1)] assms(2) by simp
qed

lemma queue_pop_pre:
  assumes "well_formed_memory mem" "alpha_queue mem \<noteq> []"
  shows "0 < region_get 17 0 mem" "region_get 17 0 mem \<le> n" "region_get 15 (region_get 17 0 mem - 1) mem < n"
proof -
  show "0 < region_get 17 0 mem" using alpha_queue_len[OF assms(1)] assms(2) by (cases "alpha_queue mem") auto
  show "region_get 17 0 mem \<le> n" using assms(1) by (simp add: well_formed_memory_def well_formed_queue_def)
  have "hd (alpha_queue mem) \<in> set (alpha_queue mem)" using assms(2) by simp
  then show "region_get 15 (region_get 17 0 mem - 1) mem < n" using alpha_queue_hd[OF assms] alpha_queue_range[OF assms(1)] by auto
qed

lemma alpha_distance_None_iff: "s < n \<Longrightarrow> t < n \<Longrightarrow> (alpha_distance mem s t = None) = (region_get 1 (s*n+t) mem = 0)"
  by (simp add: alpha_simps)

lemma alpha_distance_fst: "s < n \<Longrightarrow> t < n \<Longrightarrow> region_get 1 (s*n+t) mem \<noteq> 0 \<Longrightarrow> fst (the (alpha_distance mem s t)) = region_get 0 (s*n+t) mem"
  by (simp add: alpha_simps)

lemma alpha_distance_snd: "s < n \<Longrightarrow> t < n \<Longrightarrow> region_get 1 (s*n+t) mem \<noteq> 0 \<Longrightarrow> snd (the (alpha_distance mem s t)) = region_get 1 (s*n+t) mem - 1"
  by (simp add: alpha_simps)

lemma one_le_nat_iff: "(1 \<le> (x::nat)) = (x \<noteq> 0)" by auto

lemmas alpha_distance_simps = alpha_distance_None_iff alpha_distance_fst alpha_distance_snd one_le_nat_iff

subsection \<open>Effect of writes on the abstract state\<close>


lemma alpha_write_distance:
  "header_ok mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (region_set 1 (s*n+t) (Suc b) (region_set 0 (s*n+t) a mem))
    = (alpha mem)\<lparr>distance := update2 (distance (alpha mem)) s t (Some (a, b))\<rparr>"
  using alpha_distance_write[where mem=mem and s=s and t=t and a=a and b="Suc b"] by (simp add: alpha_def header_ok_len a_region_set)

lemma alpha_write_stack_key:
  "header_ok mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (region_set 10 (s*n+t) (Suc b) (region_set 9 (s*n+t) a mem))
    = (alpha mem)\<lparr>stack_key := update2 (stack_key (alpha mem)) s t (a, b)\<rparr>"
  using alpha_stack_key_write[where mem=mem and s=s and t=t and a=a and b="Suc b"] by (simp add: alpha_def header_ok_len a_region_set)

lemma alpha_write_parent:
  "header_ok mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (region_set 2 (s*n+t) v mem)
    = (alpha mem)\<lparr>parent := update2 (parent (alpha mem)) s t v\<rparr>"
  using alpha_parent_write[of mem s t v] by (simp add: alpha_def header_ok_len a_region_set)

lemma alpha_write_first_hop:
  "header_ok mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (region_set 3 (s*n+t) v mem)
    = (alpha mem)\<lparr>first_hop := update2 (first_hop (alpha mem)) s t v\<rparr>"
  using alpha_first_hop_write[of mem s t v] by (simp add: alpha_def header_ok_len a_region_set)

lemma alpha_write_settled:
  "header_ok mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (region_set 4 (s*n+t) 1 mem)
    = (alpha mem)\<lparr>settled := update2 (settled (alpha mem)) s t True\<rparr>"
  using alpha_settled_write[of mem s t] by (simp add: alpha_def header_ok_len a_region_set)

lemma alpha_write_edge_pointer:
  "header_ok mem \<Longrightarrow> e < m' \<Longrightarrow> v \<le> n \<Longrightarrow> alpha (region_set 21 e v mem)
    = (alpha mem)\<lparr>edge_pointer := (edge_pointer (alpha mem))(e := v)\<rparr>"
  using alpha_edge_pointer_write[of mem e v] by (simp add: alpha_def header_ok_len a_region_set)

lemma well_formed_memory_write_distance: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> well_formed_memory (region_set 1 (s*n+t) h (region_set 0 (s*n+t) a mem))"
  by (intro well_formed_memory_region_set_plain) auto

lemma well_formed_memory_write_stack_key: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> well_formed_memory (region_set 10 (s*n+t) h (region_set 9 (s*n+t) a mem))"
  by (intro well_formed_memory_region_set_plain) auto

lemma well_formed_memory_write_settled: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> well_formed_memory (region_set 4 (s*n+t) v mem)"
  by (intro well_formed_memory_region_set_plain) auto

lemma alpha_settled_order_push:
  assumes "well_formed_memory mem" "s < n" "length (settled_order (alpha mem) s) < n"
  shows "alpha (settled_order_push s x mem) = (alpha mem)\<lparr>settled_order := (settled_order (alpha mem))(s := settled_order (alpha mem) s @ [x])\<rparr>"
proof -
  have l: "region_get 13 s mem < n" using assms alpha_settled_order_len by simp
  show ?thesis using alpha_settled_order_settled_order_push[OF well_formed_memory_len[OF assms(1)] assms(2) l] settled_order_push_other[OF well_formed_memory_len[OF assms(1)] assms(2) l]
    by (simp add: alpha_def)
qed

lemma well_formed_memory_settled_order_push': "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> length (settled_order (alpha mem) s) < n \<Longrightarrow> x < n \<Longrightarrow> well_formed_memory (settled_order_push s x mem)"
  using well_formed_memory_settled_order_push alpha_settled_order_len by simp

lemma alpha_stack_remove:
  assumes "well_formed_memory mem" "s < n" "t \<in> set (stack (alpha mem) s)"
  shows "alpha (stack_remove s t mem) = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := removeAll t (stack (alpha mem) s))\<rparr>"
  using stack_remove_eff(2)[of mem s t] stack_remove_other[of mem s t] assms by (simp add: alpha_def)

lemma alpha_stack_push:
  assumes "well_formed_memory mem" "s < n" "t < n" "t \<notin> set (stack (alpha mem) s)"
  shows "alpha (stack_push s t mem) = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := t # stack (alpha mem) s)\<rparr>"
  using stack_push_eff(2)[of mem s t] stack_push_other[of mem s t] assms by (simp add: alpha_def)

lemma alpha_sources_via_push:
  assumes "well_formed_memory mem" "x < n" "u < n" "s < n" "\<And>u'. u' < n \<Longrightarrow> s \<notin> set (sources_via (alpha mem) x u')"
  shows "alpha (sources_via_push x u s mem) = (alpha mem)\<lparr>sources_via := update2 (sources_via (alpha mem)) x u (s # sources_via (alpha mem) x u)\<rparr>"
  using sources_via_push_eff[of mem x u s] assms by (simp add: alpha_def)

lemma alpha_queue_push:
  assumes "well_formed_memory mem" "s < n" "s \<notin> set (queue (alpha mem))"
  shows "alpha (queue_push s mem) = (alpha mem)\<lparr>queue := s # queue (alpha mem)\<rparr>"
  using queue_push_eff[of mem s] assms by (simp add: alpha_def)

lemma alpha_queue_pop:
  assumes "well_formed_memory mem" "queue (alpha mem) \<noteq> []"
  shows "alpha (queue_pop mem) = (alpha mem)\<lparr>queue := tl (queue (alpha mem))\<rparr>"
  using queue_pop_eff[of mem] assms by (simp add: alpha_def)

subsection \<open>Abstract specifications of the structural updates\<close>

lemma settled_order_push_a:
  assumes "well_formed_memory mem" "s < n" "x < n" "length (settled_order (alpha mem) s) < n"
  shows "settled_order_push_prog n mem s x \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>settled_order := (settled_order (alpha mem))(s := settled_order (alpha mem) s @ [x])\<rparr>) (\<lambda>_. each_operation 20)"
  apply (rule spec_weaken[OF settled_order_push_prog_spec])
  using assms alpha_settled_order_len apply simp_all
  using alpha_settled_order_push[OF assms(1,2,4)] well_formed_memory_settled_order_push'[OF assms(1,2,4,3)] by simp

lemma stack_remove_a:
  assumes "well_formed_memory mem" "s < n" "t \<in> set (stack (alpha mem) s)"
  shows "stack_remove_prog n mem s t \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := removeAll t (stack (alpha mem) s))\<rparr>) (\<lambda>_. each_operation 40)"
  apply (rule spec_weaken[OF stack_remove_prog_spec])
  using assms alpha_stack_range[of mem t s] H_ptrs[of mem s t] apply simp_all
  using alpha_stack_remove[OF assms] stack_remove_eff(1)[of mem s t] assms by simp

lemma stack_push_a:
  assumes "well_formed_memory mem" "s < n" "t < n" "t \<notin> set (stack (alpha mem) s)"
  shows "stack_push_prog n mem s t \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := t # stack (alpha mem) s)\<rparr>) (\<lambda>_. each_operation 40)"
  apply (rule spec_weaken[OF stack_push_prog_spec])
  using assms Htop_le[of mem s] apply simp_all
  using alpha_stack_push[OF assms] stack_push_eff(1)[of mem s t] assms by simp

lemma sources_via_push_a:
  assumes "well_formed_memory mem" "x < n" "u < n" "s < n" "\<And>u'. u' < n \<Longrightarrow> s \<notin> set (sources_via (alpha mem) x u')"
  shows "sources_via_push_prog n mem x u s \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>sources_via := update2 (sources_via (alpha mem)) x u (s # sources_via (alpha mem) x u)\<rparr>) (\<lambda>_. each_operation 20)"
  apply (rule spec_weaken[OF sources_via_push_prog_spec])
  using assms apply simp_all
  using alpha_sources_via_push[OF assms] sources_via_push_eff(1)[of mem x u s] assms by simp

lemma queue_push_a:
  assumes "well_formed_memory mem" "s < n" "s \<notin> set (queue (alpha mem))"
  shows "queue_push_prog mem s \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>queue := s # queue (alpha mem)\<rparr>) (\<lambda>_. each_operation 25)"
  apply (rule spec_weaken[OF queue_push_prog_spec])
  using assms Q_room[of mem s] apply simp_all
  using alpha_queue_push[OF assms] queue_push_eff(1)[of mem s] assms by simp

lemma queue_pop_a:
  assumes "well_formed_memory mem" "queue (alpha mem) \<noteq> []"
  shows "queue_pop_prog mem \<le> SPEC (\<lambda>(r,u). well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>queue := tl (queue (alpha mem))\<rparr> \<and> u = hd (queue (alpha mem))) (\<lambda>_. each_operation 25)"
  apply (rule spec_weaken[OF queue_pop_prog_spec])
  using assms queue_pop_pre[of mem] apply simp_all
  using alpha_queue_pop[OF assms] queue_pop_eff(1)[of mem] alpha_queue_hd[of mem] assms by auto

end


section \<open>Reading and writing the abstract state\<close>

text \<open>Region numbers are numerals; from here on keep \<open>1\<close> from being rewritten
  to \<open>Suc 0\<close>, which would make the region-1 lemmas inapplicable.\<close>
declare One_nat_def[simp del]

text \<open>Each of the following small programs reads or writes one component of
  the abstract state; their specifications are stated in terms of @{term alpha}.\<close>

definition read_unsettled :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "read_unsettled n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 4 i; b \<leftarrow> eq_op v 0; RETURNT b }"

definition read_distance_none :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "read_distance_none n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 1 i; b \<leftarrow> eq_op v 0; RETURNT b }"

definition read_distance_value :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_distance_value n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 0 i; RETURNT v }"

definition read_distance_edges :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_distance_edges n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 1 i; r \<leftarrow> sub_op v 1; RETURNT r }"

definition read_parent :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_parent n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 2 i; RETURNT v }"

definition read_first_hop :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_first_hop n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 3 i; RETURNT v }"

definition read_key_value :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_key_value n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 9 i; RETURNT v }"

definition read_key_edges :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_key_edges n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 10 i; b \<leftarrow> eq_op v 0; r \<leftarrow> MIf b (RETURNT 0) (sub_op v 1); RETURNT r }"

definition read_stack_empty :: "nat list \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "read_stack_empty mem s = doN { h \<leftarrow> mem_read mem 14 s; b \<leftarrow> eq_op h 0; RETURNT b }"

definition read_stack_top :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_stack_top mem s = doN { h \<leftarrow> mem_read mem 14 s; r \<leftarrow> sub_op h 1; RETURNT r }"

definition read_not_in_stack :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "read_not_in_stack n mem s t = doN { i \<leftarrow> matrix_index n s t; v \<leftarrow> mem_read mem 8 i; b \<leftarrow> eq_op v 0; RETURNT b }"

definition read_not_in_queue :: "nat list \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "read_not_in_queue mem s = doN { v \<leftarrow> mem_read mem 16 s; b \<leftarrow> eq_op v 0; RETURNT b }"

definition read_queue_empty :: "nat list \<Rightarrow> (bool, ecost) nrest" where
  "read_queue_empty mem = doN { v \<leftarrow> mem_read mem 17 0; b \<leftarrow> eq_op v 0; RETURNT b }"

definition read_settled_order_length :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_settled_order_length mem u = doN { v \<leftarrow> mem_read mem 13 u; RETURNT v }"

definition read_settled_order :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_settled_order n mem u p = doN { i \<leftarrow> matrix_index n u p; v \<leftarrow> mem_read mem 5 i; RETURNT v }"

definition read_edge_pointer :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_edge_pointer mem e = doN { v \<leftarrow> mem_read mem 21 e; RETURNT v }"

definition read_sources_via_head :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_sources_via_head n mem x u = doN { i \<leftarrow> matrix_index n x u; v \<leftarrow> mem_read mem 11 i; RETURNT v }"

definition read_offset :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_offset mem x = doN { v \<leftarrow> mem_read mem 18 x; RETURNT v }"

definition read_target :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_target mem j = doN { v \<leftarrow> mem_read mem 19 j; RETURNT v }"

definition read_weight :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_weight mem j = doN { v \<leftarrow> mem_read mem 20 j; RETURNT v }"

definition write_distance :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "write_distance n mem s t a b = doN { i \<leftarrow> matrix_index n s t; b1 \<leftarrow> add_op b 1; mem \<leftarrow> mem_write mem 0 i a; mem \<leftarrow> mem_write mem 1 i b1; RETURNT mem }"

definition write_stack_key :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "write_stack_key n mem s t a b = doN { i \<leftarrow> matrix_index n s t; b1 \<leftarrow> add_op b 1; mem \<leftarrow> mem_write mem 9 i a; mem \<leftarrow> mem_write mem 10 i b1; RETURNT mem }"

definition write_parent :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "write_parent n mem s t v = doN { i \<leftarrow> matrix_index n s t; mem \<leftarrow> mem_write mem 2 i v; RETURNT mem }"

definition write_first_hop :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "write_first_hop n mem s t v = doN { i \<leftarrow> matrix_index n s t; mem \<leftarrow> mem_write mem 3 i v; RETURNT mem }"

definition write_settled :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "write_settled n mem s t = doN { i \<leftarrow> matrix_index n s t; mem \<leftarrow> mem_write mem 4 i 1; RETURNT mem }"

definition write_edge_pointer :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "write_edge_pointer mem e v = doN { mem \<leftarrow> mem_write mem 21 e v; RETURNT mem }"

sepref_register read_unsettled read_distance_none read_distance_value read_distance_edges read_parent read_first_hop read_key_value read_key_edges read_stack_empty read_stack_top read_not_in_stack read_not_in_queue read_queue_empty read_settled_order_length read_settled_order read_edge_pointer read_sources_via_head read_offset read_target read_weight write_distance write_stack_key write_parent write_first_hop write_settled write_edge_pointer

sepref_def read_unsettled_impl is "uncurry3 read_unsettled" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding read_unsettled_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_distance_none_impl is "uncurry3 read_distance_none" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding read_distance_none_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_distance_value_impl is "uncurry3 read_distance_value" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_distance_value_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_distance_edges_impl is "uncurry3 read_distance_edges" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_distance_edges_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_parent_impl is "uncurry3 read_parent" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_parent_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_first_hop_impl is "uncurry3 read_first_hop" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_first_hop_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_key_value_impl is "uncurry3 read_key_value" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_key_value_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_key_edges_impl is "uncurry3 read_key_edges" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_key_edges_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_stack_empty_impl is "uncurry read_stack_empty" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding read_stack_empty_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_stack_top_impl is "uncurry read_stack_top" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_stack_top_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_not_in_stack_impl is "uncurry3 read_not_in_stack" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding read_not_in_stack_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_not_in_queue_impl is "uncurry read_not_in_queue" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding read_not_in_queue_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_queue_empty_impl is "read_queue_empty" :: "nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding read_queue_empty_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_settled_order_length_impl is "uncurry read_settled_order_length" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_settled_order_length_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_settled_order_impl is "uncurry3 read_settled_order" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_settled_order_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_edge_pointer_impl is "uncurry read_edge_pointer" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_edge_pointer_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_sources_via_head_impl is "uncurry3 read_sources_via_head" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_sources_via_head_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_offset_impl is "uncurry read_offset" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_offset_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_target_impl is "uncurry read_target" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_target_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def read_weight_impl is "uncurry read_weight" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_weight_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def write_distance_impl is "uncurry5 write_distance" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding write_distance_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def write_stack_key_impl is "uncurry5 write_stack_key" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding write_stack_key_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def write_parent_impl is "uncurry4 write_parent" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding write_parent_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def write_first_hop_impl is "uncurry4 write_first_hop" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding write_first_hop_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def write_settled_impl is "uncurry3 write_settled" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding write_settled_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def write_edge_pointer_impl is "uncurry2 write_edge_pointer" :: "nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding write_edge_pointer_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

definition read_sources_via_next :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "read_sources_via_next n mem x y = doN { i \<leftarrow> matrix_index n x y; v \<leftarrow> mem_read mem 12 i; RETURNT v }"
sepref_register read_sources_via_next
sepref_def read_sources_via_next_impl is "uncurry3 read_sources_via_next" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding read_sources_via_next_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

context prr_csr
begin

lemma read_unsettled_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "read_unsettled n mem s t \<le> SPEC (\<lambda>r. r = (\<not> settled (alpha mem) s t)) (\<lambda>_. each_operation 10)"
  unfolding read_unsettled_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas read_unsettled_rule = gwp_SPEC_final[OF read_unsettled_spec]

lemma read_distance_none_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "read_distance_none n mem s t \<le> SPEC (\<lambda>r. r = (distance (alpha mem) s t = None)) (\<lambda>_. each_operation 10)"
  unfolding read_distance_none_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_distance_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_distance_simps)?\<close>)
  done

lemmas read_distance_none_rule = gwp_SPEC_final[OF read_distance_none_spec]

lemma read_distance_value_spec:
  assumes "well_formed_memory mem" "s < n" "t < n" "distance (alpha mem) s t \<noteq> None"
  shows "read_distance_value n mem s t \<le> SPEC (\<lambda>r. r = fst (the (distance (alpha mem) s t))) (\<lambda>_. each_operation 10)"
  unfolding read_distance_value_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_distance_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_distance_simps)?\<close>)
  done

lemmas read_distance_value_rule = gwp_SPEC_final[OF read_distance_value_spec]

lemma read_distance_edges_spec:
  assumes "well_formed_memory mem" "s < n" "t < n" "distance (alpha mem) s t \<noteq> None"
  shows "read_distance_edges n mem s t \<le> SPEC (\<lambda>r. r = snd (the (distance (alpha mem) s t))) (\<lambda>_. each_operation 10)"
  unfolding read_distance_edges_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_distance_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_distance_simps)?\<close>)
  done

lemmas read_distance_edges_rule = gwp_SPEC_final[OF read_distance_edges_spec]

lemma read_parent_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "read_parent n mem s t \<le> SPEC (\<lambda>r. r = parent (alpha mem) s t) (\<lambda>_. each_operation 10)"
  unfolding read_parent_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas read_parent_rule = gwp_SPEC_final[OF read_parent_spec]

lemma read_first_hop_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "read_first_hop n mem s t \<le> SPEC (\<lambda>r. r = first_hop (alpha mem) s t) (\<lambda>_. each_operation 10)"
  unfolding read_first_hop_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas read_first_hop_rule = gwp_SPEC_final[OF read_first_hop_spec]

lemma read_key_value_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "read_key_value n mem s t \<le> SPEC (\<lambda>r. r = fst (stack_key (alpha mem) s t)) (\<lambda>_. each_operation 10)"
  unfolding read_key_value_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas read_key_value_rule = gwp_SPEC_final[OF read_key_value_spec]

lemma read_key_edges_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "read_key_edges n mem s t \<le> SPEC (\<lambda>r. r = snd (stack_key (alpha mem) s t)) (\<lambda>_. each_operation 10)"
  unfolding read_key_edges_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas read_key_edges_rule = gwp_SPEC_final[OF read_key_edges_spec]

lemma read_stack_empty_spec:
  assumes "well_formed_memory mem" "s < n"
  shows "read_stack_empty mem s \<le> SPEC (\<lambda>r. r = (stack (alpha mem) s = [])) (\<lambda>_. each_operation 10)"
  unfolding read_stack_empty_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms Htop_hd splits: list.splits)?\<close>)
  done

lemmas read_stack_empty_rule = gwp_SPEC_final[OF read_stack_empty_spec]

lemma read_stack_top_spec:
  assumes "well_formed_memory mem" "s < n" "stack (alpha mem) s \<noteq> []"
  shows "read_stack_top mem s \<le> SPEC (\<lambda>r. r = hd (stack (alpha mem) s)) (\<lambda>_. each_operation 10)"
  unfolding read_stack_top_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms Htop_hd splits: list.splits)?\<close>)
  done

lemmas read_stack_top_rule = gwp_SPEC_final[OF read_stack_top_spec]

lemma read_not_in_stack_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "read_not_in_stack n mem s t \<le> SPEC (\<lambda>r. r = (t \<notin> set (stack (alpha mem) s))) (\<lambda>_. each_operation 10)"
  unfolding read_not_in_stack_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms Hin_iff[symmetric])?\<close>)
  done

lemmas read_not_in_stack_rule = gwp_SPEC_final[OF read_not_in_stack_spec]

lemma read_not_in_queue_spec:
  assumes "well_formed_memory mem" "s < n"
  shows "read_not_in_queue mem s \<le> SPEC (\<lambda>r. r = (s \<notin> set (queue (alpha mem)))) (\<lambda>_. each_operation 10)"
  unfolding read_not_in_queue_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms inQ_iff[symmetric])?\<close>)
  done

lemmas read_not_in_queue_rule = gwp_SPEC_final[OF read_not_in_queue_spec]

lemma read_queue_empty_spec:
  assumes "well_formed_memory mem"
  shows "read_queue_empty mem \<le> SPEC (\<lambda>r. r = (queue (alpha mem) = [])) (\<lambda>_. each_operation 10)"
  unfolding read_queue_empty_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_queue_len[symmetric])?\<close>)
  done

lemmas read_queue_empty_rule = gwp_SPEC_final[OF read_queue_empty_spec]

lemma read_settled_order_length_spec:
  assumes "well_formed_memory mem" "u < n"
  shows "read_settled_order_length mem u \<le> SPEC (\<lambda>r. r = length (settled_order (alpha mem) u)) (\<lambda>_. each_operation 10)"
  unfolding read_settled_order_length_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_settled_order_len)?\<close>)
  done

lemmas read_settled_order_length_rule = gwp_SPEC_final[OF read_settled_order_length_spec]

lemma read_settled_order_spec:
  assumes "well_formed_memory mem" "u < n" "p < length (settled_order (alpha mem) u)"
  shows "read_settled_order n mem u p \<le> SPEC (\<lambda>r. r = settled_order (alpha mem) u ! p) (\<lambda>_. each_operation 10)"
  unfolding read_settled_order_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_settled_order_nth)?\<close>)
  done

lemmas read_settled_order_rule = gwp_SPEC_final[OF read_settled_order_spec]

lemma read_edge_pointer_spec:
  assumes "well_formed_memory mem" "e < m'"
  shows "read_edge_pointer mem e \<le> SPEC (\<lambda>r. r = edge_pointer (alpha mem) e) (\<lambda>_. each_operation 10)"
  unfolding read_edge_pointer_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas read_edge_pointer_rule = gwp_SPEC_final[OF read_edge_pointer_spec]

lemma read_sources_via_head_spec:
  assumes "well_formed_memory mem" "x < n" "u < n"
  shows "read_sources_via_head n mem x u \<le> SPEC (\<lambda>r. r = (case sources_via (alpha mem) x u of [] \<Rightarrow> 0 | y # _ \<Rightarrow> Suc y)) (\<lambda>_. each_operation 10)"
  unfolding read_sources_via_head_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms C_head)?\<close>)
  done

lemmas read_sources_via_head_rule = gwp_SPEC_final[OF read_sources_via_head_spec]

lemma read_offset_spec:
  assumes "well_formed_memory mem" "x \<le> n"
  shows "read_offset mem x \<le> SPEC (\<lambda>r. r = off ! x) (\<lambda>_. each_operation 10)"
  unfolding read_offset_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wfG)?\<close>)
  done

lemmas read_offset_rule = gwp_SPEC_final[OF read_offset_spec]

lemma read_target_spec:
  assumes "well_formed_memory mem" "j < m'"
  shows "read_target mem j \<le> SPEC (\<lambda>r. r = dst ! j) (\<lambda>_. each_operation 10)"
  unfolding read_target_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wfG)?\<close>)
  done

lemmas read_target_rule = gwp_SPEC_final[OF read_target_spec]

lemma read_weight_spec:
  assumes "well_formed_memory mem" "j < m'"
  shows "read_weight mem j \<le> SPEC (\<lambda>r. r = wt ! j) (\<lambda>_. each_operation 10)"
  unfolding read_weight_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wfG)?\<close>)
  done

lemmas read_weight_rule = gwp_SPEC_final[OF read_weight_spec]

lemma write_distance_spec:
  assumes "well_formed_memory mem" "s < n" "t < n" "b + 1 < word_bound"
  shows "write_distance n mem s t a b \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>distance := update2 (distance (alpha mem)) s t (Some (a, b))\<rparr>) (\<lambda>_. each_operation 15)"
  unfolding write_distance_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms well_formed_memory_write_distance alpha_write_distance[unfolded Suc_eq_plus1])?\<close>)
  done

lemmas write_distance_rule = gwp_SPEC_final[OF write_distance_spec]

lemma write_stack_key_spec:
  assumes "well_formed_memory mem" "s < n" "t < n" "b + 1 < word_bound"
  shows "write_stack_key n mem s t a b \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>stack_key := update2 (stack_key (alpha mem)) s t (a, b)\<rparr>) (\<lambda>_. each_operation 15)"
  unfolding write_stack_key_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms well_formed_memory_write_stack_key alpha_write_stack_key[unfolded Suc_eq_plus1])?\<close>)
  done

lemmas write_stack_key_rule = gwp_SPEC_final[OF write_stack_key_spec]

lemma write_parent_spec:
  assumes "well_formed_memory mem" "s < n" "t < n" "v < n"
  shows "write_parent n mem s t v \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>parent := update2 (parent (alpha mem)) s t v\<rparr>) (\<lambda>_. each_operation 15)"
  unfolding write_parent_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms well_formed_memory_region_set_P alpha_write_parent)?\<close>)
  done

lemmas write_parent_rule = gwp_SPEC_final[OF write_parent_spec]

lemma write_first_hop_spec:
  assumes "well_formed_memory mem" "s < n" "t < n" "v < n"
  shows "write_first_hop n mem s t v \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>first_hop := update2 (first_hop (alpha mem)) s t v\<rparr>) (\<lambda>_. each_operation 15)"
  unfolding write_first_hop_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms well_formed_memory_region_set_P alpha_write_first_hop)?\<close>)
  done

lemmas write_first_hop_rule = gwp_SPEC_final[OF write_first_hop_spec]

lemma write_settled_spec:
  assumes "well_formed_memory mem" "s < n" "t < n"
  shows "write_settled n mem s t \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>settled := update2 (settled (alpha mem)) s t True\<rparr>) (\<lambda>_. each_operation 15)"
  unfolding write_settled_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms well_formed_memory_write_settled alpha_write_settled)?\<close>)
  done

lemmas write_settled_rule = gwp_SPEC_final[OF write_settled_spec]

lemma write_edge_pointer_spec:
  assumes "well_formed_memory mem" "e < m'" "v \<le> n"
  shows "write_edge_pointer mem e v \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>edge_pointer := (edge_pointer (alpha mem))(e := v)\<rparr>) (\<lambda>_. each_operation 15)"
  unfolding write_edge_pointer_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms well_formed_memory_region_set_ptr alpha_write_edge_pointer)?\<close>)
  done

lemmas write_edge_pointer_rule = gwp_SPEC_final[OF write_edge_pointer_spec]

lemma read_sources_via_next_spec:
  assumes "well_formed_memory mem" "x < n" "u < n" "sources_via (alpha mem) x u = ys1 @ y # ys2"
  shows "read_sources_via_next n mem x y \<le> SPEC (\<lambda>r. r = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)) (\<lambda>_. each_operation 10)"
proof -
  have y: "y < n" using C_mem_range[of mem x u ys1 y ys2] assms by simp
  show ?thesis
    unfolding read_sources_via_next_def SPEC_def arith_defs
    apply (spec_vcg rules: mem_rules)
    using assms y n_lt apply (all \<open>(simp; fail)?\<close>)
    apply (all \<open>(spec_post simps: assms C_next[of mem x u ys1 y ys2])?\<close>)
    done
qed

lemmas read_sources_via_next_rule = gwp_SPEC_final[OF read_sources_via_next_spec]

end

text \<open>Fails on goals of the form \<open>Some _ \<le> _\<close>, i.e. cost and postcondition goals, so that
  side conditions can be discharged without touching them.\<close>
method_setup not_cost = \<open>Scan.succeed (fn _ => SIMPLE_METHOD' (fn i => fn st =>
  (case try (HOLogic.dest_Trueprop o Logic.strip_assums_concl o curry Logic.nth_prem i o Thm.prop_of) st of
     SOME (Const (\<^const_name>\<open>less_eq\<close>, _) $ (Const (\<^const_name>\<open>Some\<close>, _) $ _) $ _) => no_tac st
   | SOME _ => all_tac st
   | NONE => no_tac st)))\<close>

end
