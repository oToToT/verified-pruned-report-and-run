section \<open>Implementation of PR\&R: infrastructure and memory wrappers\<close>
theory PRR_Impl_Base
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
  apply (annot_snat_const "TYPE(64)")?
  by sepref

sepref_def Hrem_impl is "uncurry3 Hrem_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Hrem_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def Hpush_impl is "uncurry3 Hpush_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Hpush_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def Cpush_impl is "uncurry4 Cpush_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Cpush_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def Qpush_impl is "uncurry Qpush_c" :: "ma\<^sup>d *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding Qpush_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def Qpop_impl is "Qpop_c" :: "ma\<^sup>d \<rightarrow>\<^sub>a ma \<times>\<^sub>a sa"
  unfolding Qpop_c_def arith_defs PR_CONST_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

text \<open>The standard proof method for a program whose callees have been specified.\<close>
method spec_vcg uses rules =
  (rule gwp_specifies_I, (unfold SPECc2_def)?,
   refine_vcg \<open>-\<close> rules: rules If_le_rule)

lemma Some_le_SomeI: "t \<le> T \<Longrightarrow> Some t \<le> Some T" by simp

text \<open>Finishing a postcondition goal: either the result is not the specified one,
  which contradicts the hypotheses, or the accumulated cost has to be bounded.\<close>
method spec_post uses simps splits =
  ((simp add: simps split: splits; fail) | (rule Some_le_SomeI, rule Uc_leI, uc_le, simp))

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


section \<open>From memory to the abstract state\<close>

lemma spec_weaken: "m \<le> SPEC P T \<Longrightarrow> (\<And>r. P r \<Longrightarrow> P' r) \<Longrightarrow> m \<le> SPEC P' T"
  unfolding SPEC_def by (erule order_trans) (auto simp: le_fun_def)

lemma seg_head: "seg f h xs e \<Longrightarrow> h = e \<or> (\<exists>y\<in>set xs. h = Suc y)"
  by (cases xs) auto

lemma seg_ptr: "seg f h xs e \<Longrightarrow> t \<in> set xs \<Longrightarrow> f t = e \<or> (\<exists>y\<in>set xs. f t = Suc y)"
proof (induction xs arbitrary: h)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  then have sx: "seg f (f x) xs e" by simp
  show ?case
  proof (cases "t = x")
    case True then show ?thesis using seg_head[OF sx] by auto
  next
    case False then show ?thesis using Cons.IH[OF sx] Cons.prems(2) by auto
  qed
qed

lemma pvs_ptr: "pvs p a xs \<Longrightarrow> t \<in> set xs \<Longrightarrow> p t = a \<or> (\<exists>y\<in>set xs. p t = Suc y)"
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

lemma seg_next: "seg f h (ys1 @ y # ys2) 0 \<Longrightarrow> f y = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)"
proof -
  assume "seg f h (ys1 @ y # ys2) 0"
  then obtain c where "seg f c (y # ys2) 0" by (auto simp: seg_append)
  then have "seg f (f y) ys2 0" by simp
  then show ?thesis by (rule seg_nil_head)
qed

context prr_csr
begin

lemma wf_L': "wf mem \<Longrightarrow> s < n \<Longrightarrow> G 13 s mem \<le> n"
  by (simp add: wf_def wf_L_def)

lemma aL_len: assumes "wf mem" "s < n" shows "length (aL mem s) = G 13 s mem"
  using wf_L'[OF assms] assms by (simp add: alpha_simps min_def)

lemma aL_nth: assumes "wf mem" "s < n" "p < length (aL mem s)" shows "aL mem s ! p = G 5 (s*n+p) mem"
  using wf_L'[OF assms(1,2)] assms by (simp add: alpha_simps min_def)

lemma aL_range: "wf mem \<Longrightarrow> s < n \<Longrightarrow> p < length (aL mem s) \<Longrightarrow> aL mem s ! p < n"
  using aL_nth[of mem s p] aL_len[of mem s] by (simp add: wf_def wf_L_def)

lemma wfG:
  "wf mem \<Longrightarrow> x \<le> n \<Longrightarrow> G 18 x mem = off ! x"
  "wf mem \<Longrightarrow> j < m' \<Longrightarrow> G 19 j mem = dst ! j"
  "wf mem \<Longrightarrow> j < m' \<Longrightarrow> G 20 j mem = wt ! j"
  by (simp_all add: wf_def wf_G_def)

lemma PS_range: "wf mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> aP mem s t < n \<and> aS mem s t < n"
  by (simp add: wf_def wf_PS_def alpha_simps)

lemma ptr_range: "wf mem \<Longrightarrow> e < m' \<Longrightarrow> aptr mem e \<le> n"
  by (simp add: wf_def wf_PS_def alpha_simps)

lemma C_head: "wf mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow>
    G 11 (x*n+u) mem = (case aC mem x u of [] \<Rightarrow> 0 | y # _ \<Rightarrow> Suc y)"
  using wf_C_alpha[of mem x u] unfolding wf_C_def by (auto intro: seg_nil_head)

lemma C_next:
  assumes "wf mem" "x < n" "u < n" "aC mem x u = ys1 @ y # ys2"
  shows "G 12 (x*n+y) mem = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)"
proof -
  have "seg (row 12 x mem) (G 11 (x*n+u) mem) (ys1 @ y # ys2) 0"
    using wf_C_alpha[OF assms(1-3)] assms(4) unfolding wf_C_def by simp
  then have "row 12 x mem y = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" by (rule seg_next)
  moreover have "y < n" using aC_range[OF assms(1-3)] assms(4) by auto
  ultimately show ?thesis using assms(2) by (simp add: row_def)
qed

lemma C_mem_range: "wf mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> aC mem x u = ys1 @ y # ys2 \<Longrightarrow> y < n"
  using aC_range[of mem x u] by auto

lemma H_ptrs:
  assumes "wf mem" "s < n" "t \<in> set (aH mem s)"
  shows "G 6 (s*n+t) mem \<le> n" "G 7 (s*n+t) mem \<le> n"
proof -
  have H: "dll (row 6 s mem) (row 7 s mem) (G 14 s mem) (aH mem s)" "set (aH mem s) \<subseteq> {..<n}"
    using wf_H_alpha[OF assms(1,2)] unfolding wf_H_def by simp_all
  have t: "t < n" using H(2) assms(3) by auto
  have "row 6 s mem t = 0 \<or> (\<exists>y\<in>set (aH mem s). row 6 s mem t = Suc y)"
    using seg_ptr[of "row 6 s mem" _ "aH mem s" 0 t] H(1) assms(3) unfolding dll_def by blast
  then show "G 6 (s*n+t) mem \<le> n" using H(2) t by (auto simp: row_def)
  have "row 7 s mem t = 0 \<or> (\<exists>y\<in>set (aH mem s). row 7 s mem t = Suc y)"
    using pvs_ptr[of "row 7 s mem" 0 "aH mem s" t] H(1) assms(3) unfolding dll_def by blast
  then show "G 7 (s*n+t) mem \<le> n" using H(2) t by (auto simp: row_def)
qed

lemma Htop_le: assumes "wf mem" "s < n" shows "G 14 s mem \<le> n"
proof (cases "aH mem s")
  case Nil then show ?thesis using Htop_hd[OF assms] by simp
next
  case (Cons x xs)
  then have "x < n" using aH_range[OF assms(1), of x s] by simp
  then show ?thesis using Htop_hd[OF assms] Cons by simp
qed

lemma aQ_distinct: "wf mem \<Longrightarrow> distinct (aQ mem)"
  by (simp add: wf_def wf_Q_def aQ_wf)

lemma Q_room:
  assumes "wf mem" "s < n" "s \<notin> set (aQ mem)"
  shows "G 17 0 mem < n"
proof -
  have "set (aQ mem) \<subseteq> {..<n} - {s}" using aQ_range[OF assms(1)] assms(3) by auto
  then have "card (set (aQ mem)) \<le> card ({..<n} - {s})" by (intro card_mono) auto
  also have "\<dots> = n - 1" using assms(2) by simp
  finally show ?thesis
    using distinct_card[OF aQ_distinct[OF assms(1)]] aQ_len[OF assms(1)] assms(2) by simp
qed

lemma Qpop_pre:
  assumes "wf mem" "aQ mem \<noteq> []"
  shows "0 < G 17 0 mem" "G 17 0 mem \<le> n" "G 15 (G 17 0 mem - 1) mem < n"
proof -
  show "0 < G 17 0 mem" using aQ_len[OF assms(1)] assms(2) by (cases "aQ mem") auto
  show "G 17 0 mem \<le> n" using assms(1) by (simp add: wf_def wf_Q_def)
  have "hd (aQ mem) \<in> set (aQ mem)" using assms(2) by simp
  then show "G 15 (G 17 0 mem - 1) mem < n" using aQ_hd[OF assms] aQ_range[OF assms(1)] by auto
qed

lemma aD_None_iff: "s < n \<Longrightarrow> t < n \<Longrightarrow> (aD mem s t = None) = (G 1 (s*n+t) mem = 0)"
  by (simp add: alpha_simps)

lemma aD_fst: "s < n \<Longrightarrow> t < n \<Longrightarrow> G 1 (s*n+t) mem \<noteq> 0 \<Longrightarrow> fst (the (aD mem s t)) = G 0 (s*n+t) mem"
  by (simp add: alpha_simps)

lemma aD_snd: "s < n \<Longrightarrow> t < n \<Longrightarrow> G 1 (s*n+t) mem \<noteq> 0 \<Longrightarrow> snd (the (aD mem s t)) = G 1 (s*n+t) mem - 1"
  by (simp add: alpha_simps)

lemma one_le_nat_iff: "(1 \<le> (x::nat)) = (x \<noteq> 0)" by auto

lemmas aD_simps = aD_None_iff aD_fst aD_snd one_le_nat_iff

subsection \<open>Effect of writes on the abstract state\<close>


lemma alpha_wr_D:
  "hdr mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (Sv 1 (s*n+t) (Suc b) (Sv 0 (s*n+t) a mem))
    = (alpha mem)\<lparr>sD := upd2 (sD (alpha mem)) s t (Some (a, b))\<rparr>"
  using aD_write[where mem=mem and s=s and t=t and a=a and b="Suc b"] by (simp add: alpha_def hdr_len a_Sv)

lemma alpha_wr_K:
  "hdr mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (Sv 10 (s*n+t) (Suc b) (Sv 9 (s*n+t) a mem))
    = (alpha mem)\<lparr>sK := upd2 (sK (alpha mem)) s t (a, b)\<rparr>"
  using aK_write[where mem=mem and s=s and t=t and a=a and b="Suc b"] by (simp add: alpha_def hdr_len a_Sv)

lemma alpha_wr_P:
  "hdr mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (Sv 2 (s*n+t) v mem)
    = (alpha mem)\<lparr>sP := upd2 (sP (alpha mem)) s t v\<rparr>"
  using aP_write[of mem s t v] by (simp add: alpha_def hdr_len a_Sv)

lemma alpha_wr_S:
  "hdr mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (Sv 3 (s*n+t) v mem)
    = (alpha mem)\<lparr>sS := upd2 (sS (alpha mem)) s t v\<rparr>"
  using aS_write[of mem s t v] by (simp add: alpha_def hdr_len a_Sv)

lemma alpha_wr_set:
  "hdr mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> alpha (Sv 4 (s*n+t) 1 mem)
    = (alpha mem)\<lparr>sset := upd2 (sset (alpha mem)) s t True\<rparr>"
  using aset_write[of mem s t] by (simp add: alpha_def hdr_len a_Sv)

lemma alpha_wr_ptr:
  "hdr mem \<Longrightarrow> e < m' \<Longrightarrow> v \<le> n \<Longrightarrow> alpha (Sv 21 e v mem)
    = (alpha mem)\<lparr>sptr := (sptr (alpha mem))(e := v)\<rparr>"
  using aptr_write[of mem e v] by (simp add: alpha_def hdr_len a_Sv)

lemma wf_wr_D: "wf mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> wf (Sv 1 (s*n+t) h (Sv 0 (s*n+t) a mem))"
  by (intro wf_Sv_plain) auto

lemma wf_wr_K: "wf mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> wf (Sv 10 (s*n+t) h (Sv 9 (s*n+t) a mem))"
  by (intro wf_Sv_plain) auto

lemma wf_wr_set: "wf mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> wf (Sv 4 (s*n+t) v mem)"
  by (intro wf_Sv_plain) auto

lemma alpha_Lpush:
  assumes "wf mem" "s < n" "length (sL (alpha mem) s) < n"
  shows "alpha (Lpush s x mem) = (alpha mem)\<lparr>sL := (sL (alpha mem))(s := sL (alpha mem) s @ [x])\<rparr>"
proof -
  have l: "G 13 s mem < n" using assms aL_len by simp
  show ?thesis using aL_Lpush[OF wf_len[OF assms(1)] assms(2) l] Lpush_other[OF wf_len[OF assms(1)] assms(2) l]
    by (simp add: alpha_def)
qed

lemma wf_Lpush': "wf mem \<Longrightarrow> s < n \<Longrightarrow> length (sL (alpha mem) s) < n \<Longrightarrow> x < n \<Longrightarrow> wf (Lpush s x mem)"
  using wf_Lpush aL_len by simp

lemma alpha_Hrem:
  assumes "wf mem" "s < n" "t \<in> set (sH (alpha mem) s)"
  shows "alpha (Hrem s t mem) = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := removeAll t (sH (alpha mem) s))\<rparr>"
  using Hrem_eff(2)[of mem s t] Hrem_other[of mem s t] assms by (simp add: alpha_def)

lemma alpha_Hpush:
  assumes "wf mem" "s < n" "t < n" "t \<notin> set (sH (alpha mem) s)"
  shows "alpha (Hpush s t mem) = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := t # sH (alpha mem) s)\<rparr>"
  using Hpush_eff(2)[of mem s t] Hpush_other[of mem s t] assms by (simp add: alpha_def)

lemma alpha_Cpush:
  assumes "wf mem" "x < n" "u < n" "s < n" "\<And>u'. u' < n \<Longrightarrow> s \<notin> set (sC (alpha mem) x u')"
  shows "alpha (Cpush x u s mem) = (alpha mem)\<lparr>sC := upd2 (sC (alpha mem)) x u (s # sC (alpha mem) x u)\<rparr>"
  using Cpush_eff[of mem x u s] assms by (simp add: alpha_def)

lemma alpha_Qpush:
  assumes "wf mem" "s < n" "s \<notin> set (sQ (alpha mem))"
  shows "alpha (Qpush s mem) = (alpha mem)\<lparr>sQ := s # sQ (alpha mem)\<rparr>"
  using Qpush_eff[of mem s] assms by (simp add: alpha_def)

lemma alpha_Qpop:
  assumes "wf mem" "sQ (alpha mem) \<noteq> []"
  shows "alpha (Qpop mem) = (alpha mem)\<lparr>sQ := tl (sQ (alpha mem))\<rparr>"
  using Qpop_eff[of mem] assms by (simp add: alpha_def)

subsection \<open>Abstract specifications of the structural updates\<close>

lemma Lpush_a:
  assumes "wf mem" "s < n" "x < n" "length (sL (alpha mem) s) < n"
  shows "Lpush_c n mem s x \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sL := (sL (alpha mem))(s := sL (alpha mem) s @ [x])\<rparr>) (\<lambda>_. Uc 20)"
  apply (rule spec_weaken[OF Lpush_c_spec])
  using assms aL_len apply simp_all
  using alpha_Lpush[OF assms(1,2,4)] wf_Lpush'[OF assms(1,2,4,3)] by simp

lemma Hrem_a:
  assumes "wf mem" "s < n" "t \<in> set (sH (alpha mem) s)"
  shows "Hrem_c n mem s t \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := removeAll t (sH (alpha mem) s))\<rparr>) (\<lambda>_. Uc 40)"
  apply (rule spec_weaken[OF Hrem_c_spec])
  using assms aH_range[of mem t s] H_ptrs[of mem s t] apply simp_all
  using alpha_Hrem[OF assms] Hrem_eff(1)[of mem s t] assms by simp

lemma Hpush_a:
  assumes "wf mem" "s < n" "t < n" "t \<notin> set (sH (alpha mem) s)"
  shows "Hpush_c n mem s t \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := t # sH (alpha mem) s)\<rparr>) (\<lambda>_. Uc 40)"
  apply (rule spec_weaken[OF Hpush_c_spec])
  using assms Htop_le[of mem s] apply simp_all
  using alpha_Hpush[OF assms] Hpush_eff(1)[of mem s t] assms by simp

lemma Cpush_a:
  assumes "wf mem" "x < n" "u < n" "s < n" "\<And>u'. u' < n \<Longrightarrow> s \<notin> set (sC (alpha mem) x u')"
  shows "Cpush_c n mem x u s \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sC := upd2 (sC (alpha mem)) x u (s # sC (alpha mem) x u)\<rparr>) (\<lambda>_. Uc 20)"
  apply (rule spec_weaken[OF Cpush_c_spec])
  using assms apply simp_all
  using alpha_Cpush[OF assms] Cpush_eff(1)[of mem x u s] assms by simp

lemma Qpush_a:
  assumes "wf mem" "s < n" "s \<notin> set (sQ (alpha mem))"
  shows "Qpush_c mem s \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sQ := s # sQ (alpha mem)\<rparr>) (\<lambda>_. Uc 25)"
  apply (rule spec_weaken[OF Qpush_c_spec])
  using assms Q_room[of mem s] apply simp_all
  using alpha_Qpush[OF assms] Qpush_eff(1)[of mem s] assms by simp

lemma Qpop_a:
  assumes "wf mem" "sQ (alpha mem) \<noteq> []"
  shows "Qpop_c mem \<le> SPEC (\<lambda>(r,u). wf r \<and> alpha r = (alpha mem)\<lparr>sQ := tl (sQ (alpha mem))\<rparr> \<and> u = hd (sQ (alpha mem))) (\<lambda>_. Uc 25)"
  apply (rule spec_weaken[OF Qpop_c_spec])
  using assms Qpop_pre[of mem] apply simp_all
  using alpha_Qpop[OF assms] Qpop_eff(1)[of mem] aQ_hd[of mem] assms by auto

end


section \<open>Reading and writing the abstract state\<close>

text \<open>Region numbers are numerals; from here on keep \<open>1\<close> from being rewritten
  to \<open>Suc 0\<close>, which would make the region-1 lemmas inapplicable.\<close>
declare One_nat_def[simp del]

text \<open>Each of the following small programs reads or writes one component of
  the abstract state; their specifications are stated in terms of @{term alpha}.\<close>

definition rd_unset :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "rd_unset n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 4 i; b \<leftarrow> eqc v 0; RETURNT b }"

definition rd_Dnone :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "rd_Dnone n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 1 i; b \<leftarrow> eqc v 0; RETURNT b }"

definition rd_Dd :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Dd n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 0 i; RETURNT v }"

definition rd_Dh :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Dh n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 1 i; r \<leftarrow> subc v 1; RETURNT r }"

definition rd_P :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_P n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 2 i; RETURNT v }"

definition rd_S :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_S n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 3 i; RETURNT v }"

definition rd_Kd :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Kd n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 9 i; RETURNT v }"

definition rd_Kh :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Kh n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 10 i; b \<leftarrow> eqc v 0; r \<leftarrow> MIf b (RETURNT 0) (subc v 1); RETURNT r }"

definition rd_Hempty :: "nat list \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "rd_Hempty mem s = doN { h \<leftarrow> mrd mem 14 s; b \<leftarrow> eqc h 0; RETURNT b }"

definition rd_Htop :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Htop mem s = doN { h \<leftarrow> mrd mem 14 s; r \<leftarrow> subc h 1; RETURNT r }"

definition rd_Hnotin :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "rd_Hnotin n mem s t = doN { i \<leftarrow> idx n s t; v \<leftarrow> mrd mem 8 i; b \<leftarrow> eqc v 0; RETURNT b }"

definition rd_notinQ :: "nat list \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "rd_notinQ mem s = doN { v \<leftarrow> mrd mem 16 s; b \<leftarrow> eqc v 0; RETURNT b }"

definition rd_Qempty :: "nat list \<Rightarrow> (bool, ecost) nrest" where
  "rd_Qempty mem = doN { v \<leftarrow> mrd mem 17 0; b \<leftarrow> eqc v 0; RETURNT b }"

definition rd_Llen :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Llen mem u = doN { v \<leftarrow> mrd mem 13 u; RETURNT v }"

definition rd_L :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_L n mem u p = doN { i \<leftarrow> idx n u p; v \<leftarrow> mrd mem 5 i; RETURNT v }"

definition rd_ptr :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_ptr mem e = doN { v \<leftarrow> mrd mem 21 e; RETURNT v }"

definition rd_Chead :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Chead n mem x u = doN { i \<leftarrow> idx n x u; v \<leftarrow> mrd mem 11 i; RETURNT v }"

definition rd_off :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_off mem x = doN { v \<leftarrow> mrd mem 18 x; RETURNT v }"

definition rd_dst :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_dst mem j = doN { v \<leftarrow> mrd mem 19 j; RETURNT v }"

definition rd_wt :: "nat list \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_wt mem j = doN { v \<leftarrow> mrd mem 20 j; RETURNT v }"

definition wr_D :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "wr_D n mem s t a b = doN { i \<leftarrow> idx n s t; b1 \<leftarrow> addc b 1; mem \<leftarrow> mwr mem 0 i a; mem \<leftarrow> mwr mem 1 i b1; RETURNT mem }"

definition wr_K :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "wr_K n mem s t a b = doN { i \<leftarrow> idx n s t; b1 \<leftarrow> addc b 1; mem \<leftarrow> mwr mem 9 i a; mem \<leftarrow> mwr mem 10 i b1; RETURNT mem }"

definition wr_P :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "wr_P n mem s t v = doN { i \<leftarrow> idx n s t; mem \<leftarrow> mwr mem 2 i v; RETURNT mem }"

definition wr_S :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "wr_S n mem s t v = doN { i \<leftarrow> idx n s t; mem \<leftarrow> mwr mem 3 i v; RETURNT mem }"

definition wr_set :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "wr_set n mem s t = doN { i \<leftarrow> idx n s t; mem \<leftarrow> mwr mem 4 i 1; RETURNT mem }"

definition wr_ptr :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "wr_ptr mem e v = doN { mem \<leftarrow> mwr mem 21 e v; RETURNT mem }"

sepref_register rd_unset rd_Dnone rd_Dd rd_Dh rd_P rd_S rd_Kd rd_Kh rd_Hempty rd_Htop rd_Hnotin rd_notinQ rd_Qempty rd_Llen rd_L rd_ptr rd_Chead rd_off rd_dst rd_wt wr_D wr_K wr_P wr_S wr_set wr_ptr

sepref_def rd_unset_impl is "uncurry3 rd_unset" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding rd_unset_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Dnone_impl is "uncurry3 rd_Dnone" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding rd_Dnone_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Dd_impl is "uncurry3 rd_Dd" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Dd_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Dh_impl is "uncurry3 rd_Dh" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Dh_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_P_impl is "uncurry3 rd_P" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_P_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_S_impl is "uncurry3 rd_S" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_S_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Kd_impl is "uncurry3 rd_Kd" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Kd_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Kh_impl is "uncurry3 rd_Kh" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Kh_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Hempty_impl is "uncurry rd_Hempty" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding rd_Hempty_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Htop_impl is "uncurry rd_Htop" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Htop_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Hnotin_impl is "uncurry3 rd_Hnotin" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding rd_Hnotin_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_notinQ_impl is "uncurry rd_notinQ" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding rd_notinQ_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Qempty_impl is "rd_Qempty" :: "ma\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding rd_Qempty_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Llen_impl is "uncurry rd_Llen" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Llen_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_L_impl is "uncurry3 rd_L" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_L_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_ptr_impl is "uncurry rd_ptr" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_ptr_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_Chead_impl is "uncurry3 rd_Chead" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Chead_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_off_impl is "uncurry rd_off" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_off_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_dst_impl is "uncurry rd_dst" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_dst_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rd_wt_impl is "uncurry rd_wt" :: "ma\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_wt_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def wr_D_impl is "uncurry5 wr_D" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding wr_D_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def wr_K_impl is "uncurry5 wr_K" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding wr_K_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def wr_P_impl is "uncurry4 wr_P" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding wr_P_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def wr_S_impl is "uncurry4 wr_S" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding wr_S_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def wr_set_impl is "uncurry3 wr_set" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding wr_set_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def wr_ptr_impl is "uncurry2 wr_ptr" :: "ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding wr_ptr_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

definition rd_Cnext :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rd_Cnext n mem x y = doN { i \<leftarrow> idx n x y; v \<leftarrow> mrd mem 12 i; RETURNT v }"
sepref_register rd_Cnext
sepref_def rd_Cnext_impl is "uncurry3 rd_Cnext" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rd_Cnext_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

context prr_csr
begin

lemma rd_unset_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "rd_unset n mem s t \<le> SPEC (\<lambda>r. r = (\<not> sset (alpha mem) s t)) (\<lambda>_. Uc 10)"
  unfolding rd_unset_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas rd_unset_rule = gwp_SPEC_final[OF rd_unset_spec]

lemma rd_Dnone_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "rd_Dnone n mem s t \<le> SPEC (\<lambda>r. r = (sD (alpha mem) s t = None)) (\<lambda>_. Uc 10)"
  unfolding rd_Dnone_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: aD_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms aD_simps)?\<close>)
  done

lemmas rd_Dnone_rule = gwp_SPEC_final[OF rd_Dnone_spec]

lemma rd_Dd_spec:
  assumes "wf mem" "s < n" "t < n" "sD (alpha mem) s t \<noteq> None"
  shows "rd_Dd n mem s t \<le> SPEC (\<lambda>r. r = fst (the (sD (alpha mem) s t))) (\<lambda>_. Uc 10)"
  unfolding rd_Dd_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: aD_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms aD_simps)?\<close>)
  done

lemmas rd_Dd_rule = gwp_SPEC_final[OF rd_Dd_spec]

lemma rd_Dh_spec:
  assumes "wf mem" "s < n" "t < n" "sD (alpha mem) s t \<noteq> None"
  shows "rd_Dh n mem s t \<le> SPEC (\<lambda>r. r = snd (the (sD (alpha mem) s t))) (\<lambda>_. Uc 10)"
  unfolding rd_Dh_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: aD_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms aD_simps)?\<close>)
  done

lemmas rd_Dh_rule = gwp_SPEC_final[OF rd_Dh_spec]

lemma rd_P_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "rd_P n mem s t \<le> SPEC (\<lambda>r. r = sP (alpha mem) s t) (\<lambda>_. Uc 10)"
  unfolding rd_P_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas rd_P_rule = gwp_SPEC_final[OF rd_P_spec]

lemma rd_S_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "rd_S n mem s t \<le> SPEC (\<lambda>r. r = sS (alpha mem) s t) (\<lambda>_. Uc 10)"
  unfolding rd_S_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas rd_S_rule = gwp_SPEC_final[OF rd_S_spec]

lemma rd_Kd_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "rd_Kd n mem s t \<le> SPEC (\<lambda>r. r = fst (sK (alpha mem) s t)) (\<lambda>_. Uc 10)"
  unfolding rd_Kd_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas rd_Kd_rule = gwp_SPEC_final[OF rd_Kd_spec]

lemma rd_Kh_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "rd_Kh n mem s t \<le> SPEC (\<lambda>r. r = snd (sK (alpha mem) s t)) (\<lambda>_. Uc 10)"
  unfolding rd_Kh_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas rd_Kh_rule = gwp_SPEC_final[OF rd_Kh_spec]

lemma rd_Hempty_spec:
  assumes "wf mem" "s < n"
  shows "rd_Hempty mem s \<le> SPEC (\<lambda>r. r = (sH (alpha mem) s = [])) (\<lambda>_. Uc 10)"
  unfolding rd_Hempty_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms Htop_hd splits: list.splits)?\<close>)
  done

lemmas rd_Hempty_rule = gwp_SPEC_final[OF rd_Hempty_spec]

lemma rd_Htop_spec:
  assumes "wf mem" "s < n" "sH (alpha mem) s \<noteq> []"
  shows "rd_Htop mem s \<le> SPEC (\<lambda>r. r = hd (sH (alpha mem) s)) (\<lambda>_. Uc 10)"
  unfolding rd_Htop_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms Htop_hd splits: list.splits)?\<close>)
  done

lemmas rd_Htop_rule = gwp_SPEC_final[OF rd_Htop_spec]

lemma rd_Hnotin_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "rd_Hnotin n mem s t \<le> SPEC (\<lambda>r. r = (t \<notin> set (sH (alpha mem) s))) (\<lambda>_. Uc 10)"
  unfolding rd_Hnotin_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms Hin_iff[symmetric])?\<close>)
  done

lemmas rd_Hnotin_rule = gwp_SPEC_final[OF rd_Hnotin_spec]

lemma rd_notinQ_spec:
  assumes "wf mem" "s < n"
  shows "rd_notinQ mem s \<le> SPEC (\<lambda>r. r = (s \<notin> set (sQ (alpha mem)))) (\<lambda>_. Uc 10)"
  unfolding rd_notinQ_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms inQ_iff[symmetric])?\<close>)
  done

lemmas rd_notinQ_rule = gwp_SPEC_final[OF rd_notinQ_spec]

lemma rd_Qempty_spec:
  assumes "wf mem"
  shows "rd_Qempty mem \<le> SPEC (\<lambda>r. r = (sQ (alpha mem) = [])) (\<lambda>_. Uc 10)"
  unfolding rd_Qempty_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms aQ_len[symmetric])?\<close>)
  done

lemmas rd_Qempty_rule = gwp_SPEC_final[OF rd_Qempty_spec]

lemma rd_Llen_spec:
  assumes "wf mem" "u < n"
  shows "rd_Llen mem u \<le> SPEC (\<lambda>r. r = length (sL (alpha mem) u)) (\<lambda>_. Uc 10)"
  unfolding rd_Llen_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms aL_len)?\<close>)
  done

lemmas rd_Llen_rule = gwp_SPEC_final[OF rd_Llen_spec]

lemma rd_L_spec:
  assumes "wf mem" "u < n" "p < length (sL (alpha mem) u)"
  shows "rd_L n mem u p \<le> SPEC (\<lambda>r. r = sL (alpha mem) u ! p) (\<lambda>_. Uc 10)"
  unfolding rd_L_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms aL_nth)?\<close>)
  done

lemmas rd_L_rule = gwp_SPEC_final[OF rd_L_spec]

lemma rd_ptr_spec:
  assumes "wf mem" "e < m'"
  shows "rd_ptr mem e \<le> SPEC (\<lambda>r. r = sptr (alpha mem) e) (\<lambda>_. Uc 10)"
  unfolding rd_ptr_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms alpha_simps)?\<close>)
  done

lemmas rd_ptr_rule = gwp_SPEC_final[OF rd_ptr_spec]

lemma rd_Chead_spec:
  assumes "wf mem" "x < n" "u < n"
  shows "rd_Chead n mem x u \<le> SPEC (\<lambda>r. r = (case sC (alpha mem) x u of [] \<Rightarrow> 0 | y # _ \<Rightarrow> Suc y)) (\<lambda>_. Uc 10)"
  unfolding rd_Chead_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms C_head)?\<close>)
  done

lemmas rd_Chead_rule = gwp_SPEC_final[OF rd_Chead_spec]

lemma rd_off_spec:
  assumes "wf mem" "x \<le> n"
  shows "rd_off mem x \<le> SPEC (\<lambda>r. r = off ! x) (\<lambda>_. Uc 10)"
  unfolding rd_off_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wfG)?\<close>)
  done

lemmas rd_off_rule = gwp_SPEC_final[OF rd_off_spec]

lemma rd_dst_spec:
  assumes "wf mem" "j < m'"
  shows "rd_dst mem j \<le> SPEC (\<lambda>r. r = dst ! j) (\<lambda>_. Uc 10)"
  unfolding rd_dst_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wfG)?\<close>)
  done

lemmas rd_dst_rule = gwp_SPEC_final[OF rd_dst_spec]

lemma rd_wt_spec:
  assumes "wf mem" "j < m'"
  shows "rd_wt mem j \<le> SPEC (\<lambda>r. r = wt ! j) (\<lambda>_. Uc 10)"
  unfolding rd_wt_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wfG)?\<close>)
  done

lemmas rd_wt_rule = gwp_SPEC_final[OF rd_wt_spec]

lemma wr_D_spec:
  assumes "wf mem" "s < n" "t < n" "b + 1 < MAXW"
  shows "wr_D n mem s t a b \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sD := upd2 (sD (alpha mem)) s t (Some (a, b))\<rparr>) (\<lambda>_. Uc 15)"
  unfolding wr_D_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wf_wr_D alpha_wr_D[unfolded Suc_eq_plus1])?\<close>)
  done

lemmas wr_D_rule = gwp_SPEC_final[OF wr_D_spec]

lemma wr_K_spec:
  assumes "wf mem" "s < n" "t < n" "b + 1 < MAXW"
  shows "wr_K n mem s t a b \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sK := upd2 (sK (alpha mem)) s t (a, b)\<rparr>) (\<lambda>_. Uc 15)"
  unfolding wr_K_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wf_wr_K alpha_wr_K[unfolded Suc_eq_plus1])?\<close>)
  done

lemmas wr_K_rule = gwp_SPEC_final[OF wr_K_spec]

lemma wr_P_spec:
  assumes "wf mem" "s < n" "t < n" "v < n"
  shows "wr_P n mem s t v \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sP := upd2 (sP (alpha mem)) s t v\<rparr>) (\<lambda>_. Uc 15)"
  unfolding wr_P_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wf_Sv_P alpha_wr_P)?\<close>)
  done

lemmas wr_P_rule = gwp_SPEC_final[OF wr_P_spec]

lemma wr_S_spec:
  assumes "wf mem" "s < n" "t < n" "v < n"
  shows "wr_S n mem s t v \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sS := upd2 (sS (alpha mem)) s t v\<rparr>) (\<lambda>_. Uc 15)"
  unfolding wr_S_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wf_Sv_P alpha_wr_S)?\<close>)
  done

lemmas wr_S_rule = gwp_SPEC_final[OF wr_S_spec]

lemma wr_set_spec:
  assumes "wf mem" "s < n" "t < n"
  shows "wr_set n mem s t \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sset := upd2 (sset (alpha mem)) s t True\<rparr>) (\<lambda>_. Uc 15)"
  unfolding wr_set_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wf_wr_set alpha_wr_set)?\<close>)
  done

lemmas wr_set_rule = gwp_SPEC_final[OF wr_set_spec]

lemma wr_ptr_spec:
  assumes "wf mem" "e < m'" "v \<le> n"
  shows "wr_ptr mem e v \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sptr := (sptr (alpha mem))(e := v)\<rparr>) (\<lambda>_. Uc 15)"
  unfolding wr_ptr_def SPEC_def arith_defs
  apply (spec_vcg rules: mem_rules)
  using assms n_lt apply (all \<open>(simp add: alpha_simps; fail)?\<close>)
  apply (all \<open>(spec_post simps: assms wf_Sv_ptr alpha_wr_ptr)?\<close>)
  done

lemmas wr_ptr_rule = gwp_SPEC_final[OF wr_ptr_spec]

lemma rd_Cnext_spec:
  assumes "wf mem" "x < n" "u < n" "sC (alpha mem) x u = ys1 @ y # ys2"
  shows "rd_Cnext n mem x y \<le> SPEC (\<lambda>r. r = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)) (\<lambda>_. Uc 10)"
proof -
  have y: "y < n" using C_mem_range[of mem x u ys1 y ys2] assms by simp
  show ?thesis
    unfolding rd_Cnext_def SPEC_def arith_defs
    apply (spec_vcg rules: mem_rules)
    using assms y n_lt apply (all \<open>(simp; fail)?\<close>)
    apply (all \<open>(spec_post simps: assms C_next[of mem x u ys1 y ys2])?\<close>)
    done
qed

lemmas rd_Cnext_rule = gwp_SPEC_final[OF rd_Cnext_spec]

end

text \<open>Fails on goals of the form \<open>Some _ \<le> _\<close>, i.e. cost and postcondition goals, so that
  side conditions can be discharged without touching them.\<close>
method_setup not_cost = \<open>Scan.succeed (fn _ => SIMPLE_METHOD' (fn i => fn st =>
  (case try (HOLogic.dest_Trueprop o Logic.strip_assums_concl o curry Logic.nth_prem i o Thm.prop_of) st of
     SOME (Const (\<^const_name>\<open>less_eq\<close>, _) $ (Const (\<^const_name>\<open>Some\<close>, _) $ _) $ _) => no_tac st
   | SOME _ => all_tac st
   | NONE => no_tac st)))\<close>

end
