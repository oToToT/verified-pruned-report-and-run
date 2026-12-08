section \<open>Implementation of PR\&R in Isabelle/LLVM with Time\<close>
theory PRR_Impl
  imports
    PRR_Math.PRR_State
    "PRR_LLVM_Base.Hnr_Primitives_Experiment"
    "PRR_LLVM_Base.NREST_Automation"
    "PRR_LLVM_Base.Refine_Heuristics"
begin

hide_const (open) Word.slice

section \<open>Cost bundle\<close>

abbreviation Unames :: "string set" where
  "Unames \<equiv> {''load'', ''store'', ''ofs_ptr'', ''add'', ''sub'', ''mul'', ''icmp_eq'', ''icmp_slt'',
     ''if'', ''call'', ''malloc'', ''free'', ''ptrcmp_eq''}"

definition Ucost :: "(string, nat) acost" where
  "Ucost = acostC (\<lambda>x. if x \<in> Unames then 1 else 0)"

definition Uc :: "nat \<Rightarrow> ecost" where "Uc k = lift_acost (k *m Ucost)"

lemma Uc_add: "Uc a + Uc b = Uc (a + b)"
  unfolding Uc_def lift_acost_def costmult_def Ucost_def
  by (simp add: plus_acost_alt distrib_right comp_def)

lemma Uc_mono: "a \<le> b \<Longrightarrow> Uc a \<le> Uc b"
  unfolding Uc_def lift_acost_def costmult_def less_eq_acost_def Ucost_def
  by auto

lemma Uc_0[simp]: "Uc 0 = 0"
  unfolding Uc_def lift_acost_def costmult_def Ucost_def zero_acost_def
  by (simp add: zero_enat_def comp_def)

lemma wfR2_Uc[simp]: "wfR2 (k *m Ucost)"
  unfolding wfR2_def costmult_def Ucost_def
  by (rule finite_subset[of _ Unames]) auto

lemma Uc_atom1: "n \<in> Unames \<Longrightarrow> cost n (1::enat) \<le> Uc 1"
  unfolding Uc_def lift_acost_def costmult_def less_eq_acost_def Ucost_def cost_def zero_acost_def
  by (auto simp: one_enat_def)

lemma Uc_atom: assumes "n \<in> Unames" "r \<le> Uc k" shows "cost n (1::enat) + r \<le> Uc (Suc k)"
proof -
  have "cost n 1 + r \<le> Uc 1 + Uc k" by (rule add_mono[OF Uc_atom1[OF assms(1)] assms(2)])
  also have "\<dots> = Uc (Suc k)" by (simp add: Uc_add)
  finally show ?thesis .
qed

lemma Uc_Uc: assumes "r \<le> Uc k" shows "Uc a + r \<le> Uc (a + k)"
proof -
  have "Uc a + r \<le> Uc a + Uc k" by (rule add_left_mono[OF assms])
  also have "\<dots> = Uc (a + k)" by (rule Uc_add)
  finally show ?thesis .
qed

lemma Uc_refl: "Uc a \<le> Uc a" by simp
lemma Uc_zero: "(0::ecost) \<le> Uc 0" by simp

lemmas uc_intros = Uc_atom Uc_Uc Uc_atom1 Uc_refl Uc_zero

lemma cost_enat_Suc0: "cost n (enat (Suc 0)) = cost n (1::enat)" by (simp add: one_enat_def)

lemmas uc_norm = lift_acost_propagate lift_acost_cost cost_enat_Suc0 add.assoc add_0_left add_0_right

method uc_le = ((simp only: uc_norm)?, (rule uc_intros insertI1 insertI2)+)

text \<open>Turning a bound with a schematic count into an arithmetic side condition.\<close>
lemma Uc_leI: "t \<le> Uc c \<Longrightarrow> c \<le> k \<Longrightarrow> t \<le> Uc k"
  using Uc_mono order_trans by blast

lemma Uc_plus_leI: "t \<le> Uc c \<Longrightarrow> c + a \<le> b \<Longrightarrow> t + Uc a \<le> Uc b"
  using add_right_mono[of t "Uc c" "Uc a"] Uc_add Uc_mono order_trans by metis

lemma lift_Ucost: "lift_acost (k *m Ucost) = Uc k" by (simp add: Uc_def)

lemma loop_body_UcI:
  assumes "I'" "t \<le> Uc c" "c + a \<le> b"
  shows "Some t \<le> loop_body_condition I' (a *m Ucost) (b *m Ucost)"
  apply (rule loop_body_conditionI)
  subgoal using assms Uc_mono[of a b] by (simp add: lift_Ucost)
  subgoal using Uc_plus_leI[OF assms(2,3)] by (simp add: lift_Ucost)
  subgoal by fact
  done

lemma loop_exit_UcI:
  assumes "a \<le> b" "Some (Uc (b - a) + (t' + (t + cost ''call'' 1))) \<le> Qs"
  shows "Some t' \<le> loop_exit_condition Qs t (a *m Ucost) (b *m Ucost)"
  apply (rule loop_exit_conditionI)
  using assms by (simp add: costmult_minus_distrib lift_Ucost)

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

abbreviation "MAXW \<equiv> max_snat 64"

definition addc :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "addc a b = doN { ASSERT (a + b < MAXW); SPECc2 ''add'' (+) a b }"
definition subc :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "subc a b = doN { ASSERT (b \<le> a); SPECc2 ''sub'' (-) a b }"
definition mulc :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "mulc a b = doN { ASSERT (a * b < MAXW); SPECc2 ''mul'' (*) a b }"
definition eqc :: "nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "eqc a b = SPECc2 ''icmp_eq'' (=) a b"
definition ltc :: "nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "ltc a b = SPECc2 ''icmp_slt'' (<) a b"

lemmas arith_defs = addc_def subc_def mulc_def eqc_def ltc_def

section \<open>Memory access\<close>

text \<open>The header of the memory holds the base address of each region, so an
  access to region \<open>k\<close> at offset \<open>i\<close> costs two loads and one addition.\<close>

definition mrd :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "mrd mem k i = doN {
     b \<leftarrow> mop_array_nth mem k;
     j \<leftarrow> addc b i;
     v \<leftarrow> mop_array_nth mem j;
     RETURNT v }"

definition mwr :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "mwr mem k i v = doN {
     b \<leftarrow> mop_array_nth mem k;
     j \<leftarrow> addc b i;
     mem \<leftarrow> mop_array_upd mem j v;
     RETURNT mem }"

definition idx :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "idx n s t = doN { a \<leftarrow> mulc s n; r \<leftarrow> addc a t; RETURNT r }"

text \<open>Rewriting eta-contracts continuations such as \<open>\<lambda>x. RETURNT x\<close>; this arity
  rule makes the monadify phase of sepref eta-expand them again.\<close>
lemma bindT_arity[sepref_monadify_arity]:
  "NREST.bindT \<equiv> \<lambda>\<^sub>2m f. SP NREST.bindT$m$(\<lambda>\<^sub>2x. f$x)"
  by (simp add: APP_def PROTECT2_def)

abbreviation "sa \<equiv> snat_assn' TYPE(64)"
abbreviation "ma \<equiv> array_assn sa"

sepref_register mrd mwr idx

sepref_def mrd_impl is "uncurry2 mrd" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding mrd_def arith_defs PR_CONST_def nres_acost_bind_assoc
  by sepref

sepref_def mwr_impl is "uncurry3 mwr" :: "ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding mwr_def arith_defs PR_CONST_def nres_acost_bind_assoc by sepref

sepref_def idx_impl is "uncurry2 idx" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding idx_def arith_defs PR_CONST_def nres_acost_bind_assoc by sepref

context prr_csr
begin

definition hdr :: "nat list \<Rightarrow> bool" where
  "hdr mem \<longleftrightarrow> length mem = msize n m' \<and> (\<forall>k<NR. mem ! k = rbase n m' k)"

lemma wf_hdr'[simp]: "wf mem \<Longrightarrow> hdr mem"
  by (simp add: hdr_def wf_def)

lemma hdr_Sv[simp]: "hdr mem \<Longrightarrow> hdr (Sv k i v mem)"
  by (simp add: hdr_def Sv_hdr)

lemma hdr_len: "hdr mem \<Longrightarrow> length mem = msize n m'" by (simp add: hdr_def)

lemma msize_lt: "msize n m' < MAXW"
  using size_ok by (simp add: max_snat_def)

lemma NR_le_msize: "NR \<le> msize n m'"
  by (simp add: msize_def rbase_ge_NR)

lemma nn_lt: "n * n < MAXW"
proof -
  have "n * n \<le> msize n m'" by (simp add: rbase_vals)
  then show ?thesis using msize_lt by simp
qed

lemma n_lt: "n < MAXW"
proof -
  have "n \<le> msize n m'" by (simp add: rbase_vals)
  then show ?thesis using msize_lt by simp
qed

lemma pred_lt[simp]: "p \<le> n \<Longrightarrow> p \<noteq> 0 \<Longrightarrow> p - 1 < n"
  by simp

lemma idx_lt_pred[simp]: "s < n \<Longrightarrow> p \<le> n \<Longrightarrow> p \<noteq> 0 \<Longrightarrow> s * n + (p - 1) < n * n"
  by (rule idx_lt) auto

lemma idx_lt_pred2[simp]: "s < n \<Longrightarrow> p \<le> n \<Longrightarrow> Suc 0 \<le> p \<Longrightarrow> s * n + p - Suc 0 < n * n"
  using idx_lt[of s "p - 1"] by simp

lemma mrd_spec:
  assumes "hdr mem" "k < NR" "i < rsize n m' k"
  shows "mrd mem k i \<le> SPEC (\<lambda>v. v = G k i mem) (\<lambda>_. Uc 5)"
proof -
  have k: "k < length mem" using assms NR_le_msize by (simp add: hdr_def)
  have b: "mem ! k + i < MAXW" "mem ! k + i < length mem"
    using assms rbase_lt_msize[OF assms(2,3)] msize_lt by (auto simp: hdr_def)
  show ?thesis
    unfolding mrd_def SPEC_def arith_defs
    apply (rule gwp_specifies_I)
    unfolding SPECc2_def mop_array_nth_def mop_list_get_def
    apply (refine_vcg \<open>-\<close>)
    using k b apply (all \<open>(simp; fail)?\<close>)
    apply (rule SPEC_postI)
    using assms apply (simp add: G_def hdr_def)
    apply (rule Uc_leI, uc_le)
    apply simp
    done
qed

lemma mwr_spec:
  assumes "hdr mem" "k < NR" "i < rsize n m' k"
  shows "mwr mem k i v \<le> SPEC (\<lambda>r. r = Sv k i v mem) (\<lambda>_. Uc 5)"
proof -
  have k: "k < length mem" using assms NR_le_msize by (simp add: hdr_def)
  have b: "mem ! k + i < MAXW" "mem ! k + i < length mem"
    using assms rbase_lt_msize[OF assms(2,3)] msize_lt by (auto simp: hdr_def)
  show ?thesis
    unfolding mwr_def SPEC_def arith_defs
    apply (rule gwp_specifies_I)
    unfolding SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
    apply (refine_vcg \<open>-\<close>)
    using k b apply (all \<open>(simp; fail)?\<close>)
    apply (rule SPEC_postI)
    using assms apply (simp add: Sv_def hdr_def)
    apply (rule Uc_leI, uc_le)
    apply simp
    done
qed

lemma idx_spec:
  assumes "s < n" "t < n"
  shows "idx n s t \<le> SPEC (\<lambda>r. r = s * n + t) (\<lambda>_. Uc 2)"
proof -
  have "s * n \<le> n * n" using assms by simp
  then have a: "s * n < MAXW" using nn_lt by linarith
  have b: "s * n + t < MAXW" using idx_lt[OF assms] nn_lt by linarith
  show ?thesis
    unfolding idx_def SPEC_def arith_defs
    apply (rule gwp_specifies_I)
    unfolding SPECc2_def
    apply (refine_vcg \<open>-\<close>)
    using a b apply (all \<open>(simp; fail)?\<close>)
    apply (rule SPEC_postI)
     apply simp
    apply (rule Uc_leI, uc_le)
    apply simp
    done
qed

lemmas mrd_rule = gwp_SPEC_final[OF mrd_spec]
lemmas mwr_rule = gwp_SPEC_final[OF mwr_spec]
lemmas idx_rule = gwp_SPEC_final[OF idx_spec]

end


section \<open>Constant-time updates of the linked structures\<close>

definition Lpush_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "Lpush_c n mem s x = doN {
     l \<leftarrow> mrd mem 13 s;
     i \<leftarrow> idx n s l;
     mem \<leftarrow> mwr mem 5 i x;
     l1 \<leftarrow> addc l 1;
     mem \<leftarrow> mwr mem 13 s l1;
     RETURNT mem }"

definition Hrem_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "Hrem_c n mem s t = doN {
     i \<leftarrow> idx n s t;
     p \<leftarrow> mrd mem 7 i;
     f \<leftarrow> mrd mem 6 i;
     bp \<leftarrow> eqc p 0;
     mem \<leftarrow> MIf bp (mwr mem 14 s f) (doN { p1 \<leftarrow> subc p 1; j \<leftarrow> idx n s p1; mwr mem 6 j f });
     bf \<leftarrow> eqc f 0;
     mem \<leftarrow> MIf bf (RETURNT mem) (doN { f1 \<leftarrow> subc f 1; j \<leftarrow> idx n s f1; mwr mem 7 j p });
     mem \<leftarrow> mwr mem 8 i 0;
     RETURNT mem }"

definition Hpush_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "Hpush_c n mem s t = doN {
     h \<leftarrow> mrd mem 14 s;
     i \<leftarrow> idx n s t;
     mem \<leftarrow> mwr mem 6 i h;
     mem \<leftarrow> mwr mem 7 i 0;
     bh \<leftarrow> eqc h 0;
     mem \<leftarrow> MIf bh (RETURNT mem) (doN { h1 \<leftarrow> subc h 1; j \<leftarrow> idx n s h1; t1 \<leftarrow> addc t 1; mwr mem 7 j t1 });
     t1 \<leftarrow> addc t 1;
     mem \<leftarrow> mwr mem 14 s t1;
     mem \<leftarrow> mwr mem 8 i 1;
     RETURNT mem }"

definition Cpush_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "Cpush_c n mem x u s = doN {
     i \<leftarrow> idx n x u;
     c \<leftarrow> mrd mem 11 i;
     j \<leftarrow> idx n x s;
     mem \<leftarrow> mwr mem 12 j c;
     s1 \<leftarrow> addc s 1;
     mem \<leftarrow> mwr mem 11 i s1;
     RETURNT mem }"

definition Qpush_c :: "nat list \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "Qpush_c mem s = doN {
     q \<leftarrow> mrd mem 17 0;
     mem \<leftarrow> mwr mem 15 q s;
     q1 \<leftarrow> addc q 1;
     mem \<leftarrow> mwr mem 17 0 q1;
     mem \<leftarrow> mwr mem 16 s 1;
     RETURNT mem }"

definition Qpop_c :: "nat list \<Rightarrow> (nat list \<times> nat, ecost) nrest" where
  "Qpop_c mem = doN {
     q \<leftarrow> mrd mem 17 0;
     q1 \<leftarrow> subc q 1;
     u \<leftarrow> mrd mem 15 q1;
     mem \<leftarrow> mwr mem 17 0 q1;
     mem \<leftarrow> mwr mem 16 u 0;
     RETURNT (mem, u) }"

sepref_register Lpush_c Hrem_c Hpush_c Cpush_c Qpush_c Qpop_c

sepref_def Lpush_impl is "uncurry3 Lpush_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Lpush_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")
  by sepref

sepref_def Hrem_impl is "uncurry3 Hrem_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Hrem_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def Hpush_impl is "uncurry3 Hpush_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Hpush_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def Cpush_impl is "uncurry4 Cpush_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Cpush_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def Qpush_impl is "uncurry Qpush_c" :: "ma\<^sup>d *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Qpush_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def Qpop_impl is "Qpop_c" :: "ma\<^sup>d \<rightarrow>\<^sub>a ma \<times>\<^sub>a sa"
  unfolding Qpop_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)") by sepref

text \<open>The standard proof method for a program whose callees have been specified.\<close>
method spec_vcg uses rules =
  (rule gwp_specifies_I, unfold SPECc2_def,
   refine_vcg \<open>-\<close> rules: rules If_le_rule)

lemma Some_le_SomeI: "t \<le> T \<Longrightarrow> Some t \<le> Some T" by simp

text \<open>Finishing a postcondition goal: either the result is not the specified one,
  which contradicts the hypotheses, or the accumulated cost has to be bounded.\<close>
method spec_post uses simps =
  ((simp add: simps; fail) | (rule Some_le_SomeI, rule Uc_leI, uc_le, simp))

context prr_csr
begin

lemmas mem_rules = mrd_rule mwr_rule idx_rule

lemma Lpush_c_spec:
  assumes "hdr mem" "s < n" "G 13 s mem < n"
  shows "Lpush_c n mem s x \<le> SPEC (\<lambda>r. r = Lpush s x mem) (\<lambda>_. Uc 20)"
  unfolding Lpush_c_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule idx_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: Lpush_def assms)?\<close>)
  done

lemma Hrem_c_spec:
  assumes "hdr mem" "s < n" "t < n" "G 7 (s*n+t) mem \<le> n" "G 6 (s*n+t) mem \<le> n"
  shows "Hrem_c n mem s t \<le> SPEC (\<lambda>r. r = Hrem s t mem) (\<lambda>_. Uc 40)"
  unfolding Hrem_c_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule idx_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: Hrem_def Let_def assms)?\<close>)
  done

lemma Hpush_c_spec:
  assumes "hdr mem" "s < n" "t < n" "G 14 s mem \<le> n"
  shows "Hpush_c n mem s t \<le> SPEC (\<lambda>r. r = Hpush s t mem) (\<lambda>_. Uc 40)"
  unfolding Hpush_c_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule idx_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: Hpush_def Let_def assms)?\<close>)
  done

lemma Cpush_c_spec:
  assumes "hdr mem" "x < n" "u < n" "s < n"
  shows "Cpush_c n mem x u s \<le> SPEC (\<lambda>r. r = Cpush x u s mem) (\<lambda>_. Uc 20)"
  unfolding Cpush_c_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule idx_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: Cpush_def assms)?\<close>)
  done

lemma Qpush_c_spec:
  assumes "hdr mem" "s < n" "G 17 0 mem < n"
  shows "Qpush_c mem s \<le> SPEC (\<lambda>r. r = Qpush s mem) (\<lambda>_. Uc 25)"
  unfolding Qpush_c_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule idx_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: Qpush_def assms)?\<close>)
  done

lemma Qpop_c_spec:
  assumes "hdr mem" "0 < G 17 0 mem" "G 17 0 mem \<le> n" "G 15 (G 17 0 mem - 1) mem < n"
  shows "Qpop_c mem \<le> SPEC (\<lambda>(r,u). r = Qpop mem \<and> u = G 15 (G 17 0 mem - 1) mem) (\<lambda>_. Uc 25)"
  unfolding Qpop_c_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp; fail)?\<close>)
  using assms apply (all \<open>(clarsimp, rule idx_lt, simp, linarith)?\<close>)
  apply (all \<open>(spec_post simps: Qpop_def assms)?\<close>)
  done

end

end
