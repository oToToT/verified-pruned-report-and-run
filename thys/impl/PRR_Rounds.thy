section \<open>The rounds of PR\&R\<close>
theory PRR_Rounds
  imports PRR_Loops
begin


subsection \<open>Programs\<close>

definition skip_cond :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "skip_cond n mem s u p = doN {
     len \<leftarrow> rd_Llen mem u;
     b \<leftarrow> ltc p len;
     MIf b (doN {
       z \<leftarrow> rd_L n mem u p;
       ns \<leftarrow> rd_unset n mem s z;
       MIf ns (RETURNT False) (RETURNT True) }) (RETURNT False) }"

definition skip_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "skip_c n mem s u p0 = monadic_WHILEIT (\<lambda>_. True) (skip_cond n mem s u) (\<lambda>p. addc p 1) p0"

definition ireport_edge_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "ireport_edge_c n mem x j = doN {
     u \<leftarrow> rd_dst mem j;
     p0 \<leftarrow> rd_ptr mem j;
     p \<leftarrow> skip_c n mem x u p0;
     mem \<leftarrow> wr_ptr mem j p;
     len \<leftarrow> rd_Llen mem u;
     b \<leftarrow> ltc p len;
     MIf b (doN { t \<leftarrow> rd_L n mem u p; offer_c n mem x t })
       (doN {
         he \<leftarrow> rd_Hempty mem u;
         MIf he (RETURNT mem) (doN { t \<leftarrow> rd_Htop mem u; offer_c n mem x t }) }) }"

definition ir_body :: "nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "ir_body n st = (case st of (x, j, mem) \<Rightarrow> doN {
     x1 \<leftarrow> addc x 1;
     hi \<leftarrow> rd_off mem x1;
     b \<leftarrow> ltc j hi;
     MIf b (doN {
       mem \<leftarrow> ireport_edge_c n mem x j;
       j \<leftarrow> addc j 1;
       RETURNT (x, j, mem) })
     (RETURNT (x1, j, mem)) })"

definition ir_c :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "ir_c n m mem = doN {
     (x, j, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, mem). ltc j m) (ir_body n) (0, 0, mem);
     RETURNT mem }"

text \<open>The parameter \<open>u\<close> is not used by the code; it names the list \<open>C[x,u]\<close> being walked.\<close>
definition cw_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "cw_body n x u t st = (case st of (k, c, mem) \<Rightarrow> doN {
     s \<leftarrow> subc c 1;
     mem \<leftarrow> offer_c n mem s t;
     c \<leftarrow> rd_Cnext n mem x s;
     k \<leftarrow> addc k 1;
     RETURNT (k, c, mem) })"

definition pop_step_c :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "pop_step_c n mem = doN {
     (mem, u) \<leftarrow> Qpop_c mem;
     t \<leftarrow> rd_Htop mem u;
     x \<leftarrow> rd_P n mem u t;
     c \<leftarrow> rd_Chead n mem x u;
     (k, c, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, mem). ltc 0 c) (cw_body n x u t) (0, c, mem);
     RETURNT mem }"

definition qne :: "nat list \<Rightarrow> (bool, ecost) nrest" where
  "qne mem = doN { e \<leftarrow> rd_Qempty mem; MIf e (RETURNT False) (RETURNT True) }"

definition pop_all_c :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "pop_all_c n mem = monadic_WHILEIT (\<lambda>_. True) qne (pop_step_c n) mem"

definition run_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "run_body n st = (case st of (i, mem) \<Rightarrow> doN {
     he \<leftarrow> rd_Hempty mem i;
     mem \<leftarrow> MIf he (RETURNT mem) (doN { x \<leftarrow> rd_Htop mem i; settle_c n mem i x });
     i \<leftarrow> addc i 1;
     RETURNT (i, mem) })"

definition run_c :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "run_c n mem = doN {
     (i, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem). ltc i n) (run_body n) (0, mem);
     RETURNT mem }"

definition round_c :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "round_c n mem = doN {
     m \<leftarrow> rd_off mem n;
     mem \<leftarrow> ir_c n m mem;
     mem \<leftarrow> pop_all_c n mem;
     run_c n mem }"

definition rounds_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "rounds_body n st = (case st of (k, mem) \<Rightarrow> doN {
     mem \<leftarrow> round_c n mem;
     k \<leftarrow> addc k 1;
     RETURNT (k, mem) })"

definition rounds_c :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "rounds_c n mem = doN {
     (k, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, mem). ltc k n) (rounds_body n) (1, mem);
     RETURNT mem }"

definition init_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "init_body n st = (case st of (s, mem) \<Rightarrow> doN {
     mem \<leftarrow> wr_D n mem s s 0 0;
     mem \<leftarrow> settle_c n mem s s;
     s \<leftarrow> addc s 1;
     RETURNT (s, mem) })"

definition init_c :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "init_c n mem = doN {
     (s, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem). ltc s n) (init_body n) (0, mem);
     RETURNT mem }"

sepref_register skip_cond skip_c ireport_edge_c ir_body ir_c cw_body pop_step_c qne pop_all_c
  run_body run_c round_c rounds_body rounds_c init_body init_c

sepref_def skip_cond_impl is "uncurry4 skip_cond" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding skip_cond_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def skip_impl is "uncurry4 skip_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding skip_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def ireport_edge_impl is "uncurry3 ireport_edge_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding ireport_edge_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def ir_body_impl is "uncurry ir_body" :: "sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding ir_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def ir_impl is "uncurry2 ir_c" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding ir_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def cw_body_impl is "uncurry4 cw_body" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding cw_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_step_impl is "uncurry pop_step_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding pop_step_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def qne_impl is "qne" :: "ma\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding qne_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_all_impl is "uncurry pop_all_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding pop_all_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_body_impl is "uncurry run_body" :: "sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding run_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_impl is "uncurry run_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding run_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def round_impl is "uncurry round_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding round_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rounds_body_impl is "uncurry rounds_body" :: "sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding rounds_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rounds_impl is "uncurry rounds_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding rounds_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def init_body_impl is "uncurry init_body" :: "sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding init_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def init_impl is "uncurry init_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding init_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

subsection \<open>Specifications\<close>

context prr_csr
begin

lemma L_len_le: "length (sL (alpha mem) u) \<le> n"
  by (simp add: alpha_sel aL_def)

lemma L_range: "wf mem \<Longrightarrow> u < n \<Longrightarrow> p < length (sL (alpha mem) u) \<Longrightarrow> sL (alpha mem) u ! p < n"
  using aL_range by (simp add: alpha_sel)

lemma C_len_le: "wf mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> length (sC (alpha mem) x u) \<le> n"
  using wf_C_alpha by (metis card_lessThan card_mono distinct_card finite_lessThan wf_C_def)

lemma C_range: "wf mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> set (sC (alpha mem) x u) \<subseteq> {..<n}"
  using wf_C_alpha by (simp add: wf_C_def)

lemma rep_D: "inv_rep k j st \<Longrightarrow> v < n \<Longrightarrow> sD st v t \<noteq> None \<Longrightarrow> snd (the (sD st v t)) + 1 < MAXW"
  using D_ok(2)[of k st v t] by (auto simp: inv_rep_def)

lemma rep_ptr: "inv_rep k j st \<Longrightarrow> e < m' \<Longrightarrow> sptr st e \<le> length (sL st (dst ! e))"
  using es'_nth[of e] by (auto simp: inv_rep_def inv_ptr_def)

subsubsection \<open>Initial Report\<close>

lemma skip_cond_spec:
  assumes "wf mem" "s < n" "u < n"
  shows "skip_cond n mem s u p \<le> SPEC (\<lambda>b. b = (p < length (sL (alpha mem) u) \<and> sset (alpha mem) s (sL (alpha mem) u ! p))) (\<lambda>_. Uc 35)"
  unfolding skip_cond_def SPEC_def arith_defs
  apply (spec_vcg rules: rw_rules)
  using assms apply (all \<open>(not_cost, (simp add: L_range; fail))?\<close>)
  apply (all \<open>(post simps: assms)?\<close>)
  done

lemma skip_c_spec:
  assumes "wf mem" "s < n" "u < n" "p0 \<le> length (sL (alpha mem) u)"
  shows "skip_c n mem s u p0 \<le> SPEC (\<lambda>p. p = skip (alpha mem) s u p0) (\<lambda>p. Uc (40 * (p - p0) + 37))"
proof -
  define L where "L = sL (alpha mem) u"
  have Ln: "length L \<le> n" using L_len_le by (simp add: L_def)
  show ?thesis
    unfolding skip_c_def
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>p. p0 \<le> p \<and> p \<le> length L \<and> (\<forall>j. p0 \<le> j \<longrightarrow> j < p \<longrightarrow> sset (alpha mem) s (L ! j))"
          and E = "\<lambda>p. 40 * (length L - p)" and B = "\<lambda>p. p < length L \<and> sset (alpha mem) s (L ! p)"
          and cb = 35 and cf = "\<lambda>_ _. 1"]])
    subgoal using assms by (simp add: L_def)
    subgoal for p using skip_cond_spec[OF assms(1-3), of p] by (simp add: L_def)
    subgoal for p
      apply (rule SPEC_conseq[OF addc_spec])
      subgoal using Ln n2_lt by simp
      subgoal by (auto simp: less_Suc_eq Suc_eq_plus1[symmetric])
      done
    subgoal for p
      using skip_eq[of p0 p "alpha mem" u s] by (auto simp: L_def intro!: Uc_mono)
    done
qed

lemma ireport_edge_c_spec:
  assumes "wf mem" "x < n" "off ! x \<le> j" "j < off ! Suc x"
    "sptr (alpha mem) j \<le> length (sL (alpha mem) (dst ! j))"
    "\<And>t. t < n \<Longrightarrow> sD (alpha mem) x t \<noteq> None \<Longrightarrow> snd (the (sD (alpha mem) x t)) + 1 < MAXW"
  shows "ireport_edge_c n mem x j \<le> SPEC (\<lambda>r. wf r \<and> alpha r = ireport_edge j (alpha mem))
      (\<lambda>r. Uc (40 * (sptr (alpha r) j - sptr (alpha mem) j) + 400))"
proof -
  have jm: "j < m'" using assms(2,4) off_le_m[of "Suc x"] by simp
  have src: "csr_src off j = x" using src_eqI assms(2-4) by blast
  have esj: "es' ! j = (x, dst ! j)" using es'_nth[OF jm] src by simp
  have u: "dst ! j < n" using dst_V[OF jm] .
  have sk: "skip (alpha mem) x (dst ! j) (sptr (alpha mem) j) \<le> length (sL (alpha mem) (dst ! j))"
    using skip_props(2)[OF assms(5)] .
  have skn: "skip (alpha mem) x (dst ! j) (sptr (alpha mem) j) \<le> n" using sk L_len_le order_trans by blast
  show ?thesis
    unfolding ireport_edge_c_def SPEC_def arith_defs
    apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF skip_c_spec] gwp_SPEC_final[OF offer_c_spec])
    using assms jm u sk skn apply (all \<open>(not_cost, (simp add: Htop_lt L_range; fail))?\<close>)
    apply (all \<open>(post' simps: assms ireport_edge_def Let_def esj)?\<close>)
    done
qed

lemma ir_body_spec:
  assumes "wf mem" "x < n" "off ! x \<le> j" "j < m'" "inv_rep k j (alpha mem)"
  shows "ir_body n (x, j, mem) \<le> SPEC (\<lambda>(x', j', r). wf r \<and>
        (if j < off ! Suc x then x' = x \<and> j' = Suc j \<and> alpha r = ireport_edge j (alpha mem)
         else x' = Suc x \<and> j' = j \<and> r = mem))
     (\<lambda>(x', j', r). Uc (if j < off ! Suc x then 40 * (sptr (alpha r) j - sptr (alpha mem) j) + 420 else 15))"
  unfolding ir_body_def SPEC_def arith_defs
  apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF ireport_edge_c_spec])
  using assms n2_lt m_lt rep_ptr[OF assms(5) assms(4)] rep_D[OF assms(5) assms(2)]
  apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
  apply (all \<open>(post' simps: assms nth_plus1)?\<close>)
  done

lemma ir_loop_spec:
  assumes "wf mem" "inv_rep k 0 (alpha mem)" "k \<ge> 1" "mm = m'"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, mem). ltc j mm) (ir_body n) (0, 0, mem)
    \<le> SPEC (\<lambda>(x, j, r). wf r \<and> inv_rep k m' (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 600 * m' + 30 * n)
       (\<lambda>(x, j, r). Uc (600 * m' + 30 * n + psi (alpha mem) - psi (alpha r) + 3))"
proof -
  have m0: "0 < m' \<Longrightarrow> 0 < n" using off_n off_0 by (cases n) auto
  show ?thesis
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(x, j, r). wf r \<and> x \<le> n \<and> (j < m' \<longrightarrow> x < n) \<and> off ! x \<le> j \<and> j \<le> m' \<and> inv_rep k j (alpha r)"
          and E = "\<lambda>(x, j, r). 600 * (m' - j) + 30 * (n - x) + psi (alpha r)"
          and B = "\<lambda>(x, j, r). j < m'" and cb = 1
          and cf = "\<lambda>(x, j, r) (x', j', r'). if j < off ! Suc x then 40 * (sptr (alpha r') j - sptr (alpha r) j) + 420 else 15"]])
    subgoal using assms m0 off_0 by simp
    subgoal for st using assms(4) by (cases st) (simp add: ltc_spec)
    subgoal premises p for st
    proof -
      obtain x j r where st: "st = (x, j, r)" by (cases st)
      have I: "wf r" "x < n" "off ! x \<le> j" "j < m'" "inv_rep k j (alpha r)"
        using p st by auto
      have adv: "off ! Suc x \<le> j \<Longrightarrow> Suc x < n" using I(2,4) off_n by (cases "Suc x = n") auto
      have inv: "inv_rep k (Suc j) (ireport_edge j (alpha r))" using ireport_edge_inv[OF I(5) _ assms(3)] I(4) by simp
      have ps: "psi (ireport_edge j (alpha r)) + 50 * (sptr (ireport_edge j (alpha r)) j - sptr (alpha r) j) \<le> psi (alpha r) + 100"
        by (rule psi_ireport[OF I(5) I(4)])
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF ir_body_spec[OF I]])
        using I adv inv ps by (auto split: prod.splits if_splits)
    qed
    subgoal by (auto split: prod.splits intro!: Uc_mono)
    done
qed

lemma ir_c_spec:
  assumes "wf mem" "inv_round k (alpha mem)" "k \<ge> 1" "mm = m'"
  shows "ir_c n mm mem \<le> SPEC (\<lambda>r. wf r \<and> inv_rep k m' (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 600 * m' + 30 * n)
     (\<lambda>r. Uc (600 * m' + 30 * n + psi (alpha mem) - psi (alpha r) + 5))"
  unfolding ir_c_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF ir_loop_spec[where k = k]] gwp_case_prod)
  using assms inv_round_rep[OF assms(2)] apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

subsubsection \<open>Additional Report\<close>

lemma cw_body_spec:
  assumes "wf mem" "x < n" "u < n" "t < n" "sC (alpha mem) x u = ys1 @ s # ys2" "c = Suc s" "k < n"
    "sD (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (sD (alpha mem) s t)) + 1 < MAXW"
  shows "cw_body n x u t (k, c, mem) \<le> SPEC (\<lambda>(k', c', r). k' = Suc k \<and> c' = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)
      \<and> wf r \<and> alpha r = offer s t (alpha mem)) (\<lambda>_. Uc 265)"
proof -
  have s: "s < n" using C_range[OF assms(1-3)] assms(5) by auto
  show ?thesis
    unfolding cw_body_def SPEC_def arith_defs
    apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF offer_c_spec]
        gwp_SPEC_final[OF rd_Cnext_spec[where u = u and ?ys1.0 = ys1 and ?ys2.0 = ys2]])
    using assms s n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: assms)?\<close>)
    done
qed

lemma cw_loop_spec:
  assumes "wf mem" "x < n" "u < n" "t < n" "c = (case sC (alpha mem) x u of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)"
    "\<And>s. s < n \<Longrightarrow> sD (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (sD (alpha mem) s t)) + 1 < MAXW"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, mem). ltc 0 c) (cw_body n x u t) (0, c, mem)
    \<le> SPEC (\<lambda>(k, c, r). wf r \<and> alpha r = fold (\<lambda>s. offer s t) (sC (alpha mem) x u) (alpha mem))
        (\<lambda>_. Uc (270 * length (sC (alpha mem) x u) + 3))"
proof -
  define C where "C = sC (alpha mem) x u"
  have Cn: "length C \<le> n" using C_len_le[OF assms(1-3)] by (simp add: C_def)
  have Cr: "set C \<subseteq> {..<n}" using C_range[OF assms(1-3)] by (simp add: C_def)
  define enc :: "nat list \<Rightarrow> nat" where "enc xs = (case xs of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" for xs
  show ?thesis
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(k, c, r). wf r \<and> k \<le> length C \<and> c = enc (drop k C) \<and> alpha r = fold (\<lambda>s. offer s t) (take k C) (alpha mem)"
          and E = "\<lambda>(k, c, r). 270 * (length C - k)" and B = "\<lambda>(k, c, r). 0 < c" and cb = 1 and cf = "\<lambda>_ _. 265"]])
    subgoal using assms by (simp add: C_def enc_def)
    subgoal for st by (cases st) (simp add: ltc_spec)
    subgoal premises p for st
    proof -
      obtain k c r where st: "st = (k, c, r)" by (cases st)
      have I: "wf r" "k \<le> length C" "c = enc (drop k C)" "alpha r = fold (\<lambda>s. offer s t) (take k C) (alpha mem)" "0 < c"
        using p st by auto
      have kC: "k < length C"
      proof (rule ccontr)
        assume "\<not> k < length C"
        then have "drop k C = []" by simp
        then show False using I(3,5) by (simp add: enc_def)
      qed
      have dr: "drop k C = C ! k # drop (Suc k) C" using kC by (simp add: Cons_nth_drop_Suc)
      have spl: "sC (alpha r) x u = take k C @ C ! k # drop (Suc k) C"
        using I(4) dr by (simp add: C_def) (metis append_take_drop_id)
      have ck: "c = Suc (C ! k)" using I(3) dr by (simp add: enc_def)
      have sn: "C ! k < n" using Cr kC nth_mem by blast
      have kn: "k < n" using kC Cn by simp
      have D: "sD (alpha r) = sD (alpha mem)" using I(4) by simp
      have tk: "take (Suc k) C = take k C @ [C ! k]" using kC by (simp add: take_Suc_conv_app_nth)
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF cw_body_spec[OF I(1) assms(2-4) spl ck kn]])
        subgoal using D assms(6) sn by simp
        subgoal using I kC tk by (auto simp: enc_def)
        done
    qed
    subgoal by (auto simp: enc_def C_def split: prod.splits list.splits intro!: Uc_mono)
    done
qed

lemma pop_step_c_spec:
  assumes "wf mem" "inv_rep k m' (alpha mem)" "sQ (alpha mem) \<noteq> []"
  shows "pop_step_c n mem \<le> SPEC (\<lambda>r. wf r \<and> alpha r = pop_step (alpha mem))
     (\<lambda>_. Uc (270 * length (sC (alpha mem) (sP (alpha mem) (hd (sQ (alpha mem))) (hd (sH (alpha mem) (hd (sQ (alpha mem)))))) (hd (sQ (alpha mem)))) + 80))"
proof -
  define u where "u = hd (sQ (alpha mem))"
  have Q: "inv_Q (alpha mem)" using assms(2) by (simp add: inv_rep_def)
  have u: "u < n" "sH (alpha mem) u \<noteq> []" using Q assms(3) by (auto simp: inv_Q_def u_def)
  have t: "hd (sH (alpha mem) u) < n" using Htop_lt[OF assms(1) u(2)] .
  have x: "sP (alpha mem) u (hd (sH (alpha mem) u)) < n" using aP_lt[OF assms(1) u(1) t] .
  show ?thesis
    unfolding pop_step_c_def SPEC_def
    apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF Qpop_a] gwp_SPEC_final[OF cw_loop_spec] gwp_case_prod)
    using assms u t x rep_D[OF assms(2)] apply (all \<open>(not_cost, (simp add: u_def[symmetric]; fail))?\<close>)
    apply (all \<open>(post' simps: assms u_def[symmetric] pop_step_def Let_def)?\<close>)
    done
qed

lemma qne_spec: "wf mem \<Longrightarrow> qne mem \<le> SPEC (\<lambda>b. b = (sQ (alpha mem) \<noteq> [])) (\<lambda>_. Uc 12)"
  unfolding qne_def SPEC_def
  apply (spec_vcg rules: rw_rules)
  apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: )?\<close>)
  done

lemma pop_all_c_spec:
  assumes "wf mem" "inv_rep k m' (alpha mem)" "k \<ge> 1"
  shows "pop_all_c n mem \<le> SPEC (\<lambda>r. wf r \<and> inv_rep k m' (alpha r) \<and> sQ (alpha r) = [] \<and> psi (alpha r) \<le> psi (alpha mem))
     (\<lambda>r. Uc (psi (alpha mem) - psi (alpha r) + 14))"
  unfolding pop_all_c_def
  apply (rule SPEC_conseq[OF while_Uc[where I = "\<lambda>r. wf r \<and> inv_rep k m' (alpha r)" and E = "\<lambda>r. psi (alpha r)"
        and B = "\<lambda>r. sQ (alpha r) \<noteq> []" and cb = 12
        and cf = "\<lambda>r _. 270 * length (sC (alpha r) (sP (alpha r) (hd (sQ (alpha r))) (hd (sH (alpha r) (hd (sQ (alpha r)))))) (hd (sQ (alpha r)))) + 80"]])
  subgoal using assms by simp
  subgoal for r by (simp add: qne_spec)
  subgoal premises p for r
    apply (rule SPEC_conseq[OF pop_step_c_spec])
    using p pop_step_inv[of k "alpha r"] psi_pop[of k "alpha r"] assms(3) by auto
  subgoal by (auto intro!: Uc_mono)
  done

subsubsection \<open>Run\<close>

lemma run_body_spec:
  assumes "wf mem" "i < n" "inv_run k i (alpha mem)"
  shows "run_body n (i, mem) \<le> SPEC (\<lambda>(i', r). i' = Suc i \<and> wf r \<and> alpha r = run_src i (alpha mem))
     (\<lambda>(i', r). Uc (if sH (alpha mem) i = [] then 25 else
        180 * deg (hd (sH (alpha mem) i)) + 100 * (length (sH (alpha mem) i) - length (sH (alpha r) i)) + 190))"
proof -
  note R = run_pre[OF assms(3) assms(2)]
  show ?thesis
    unfolding run_body_def SPEC_def
    apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF settle_c_spec] gwp_SPEC_final[OF addc_spec])
    using assms R n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: assms run_src_def)?\<close>)
    done
qed

lemma run_loop_spec:
  assumes "wf mem" "inv_run k 0 (alpha mem)" "k \<ge> 1"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem). ltc i n) (run_body n) (0, mem)
    \<le> SPEC (\<lambda>(i, r). wf r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 300 * n)
       (\<lambda>(i, r). Uc (300 * n + psi (alpha mem) - psi (alpha r) + 3))"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(i, r). wf r \<and> i \<le> n \<and> inv_run k i (alpha r)"
        and E = "\<lambda>(i, r). 300 * (n - i) + psi (alpha r)" and B = "\<lambda>(i, r). i < n" and cb = 1
        and cf = "\<lambda>(i, r) (i', r'). if sH (alpha r) i = [] then 25 else
            180 * deg (hd (sH (alpha r) i)) + 100 * (length (sH (alpha r) i) - length (sH (alpha r') i)) + 190"]])
  subgoal using assms by simp
  subgoal for st by (cases st) (simp add: ltc_spec)
  subgoal premises p for st
  proof -
    obtain i r where st: "st = (i, r)" by (cases st)
    have I: "wf r" "i < n" "inv_run k i (alpha r)" using p st by auto
    note R = run_pre[OF I(3) I(2)]
    have inv: "inv_run k (Suc i) (run_src i (alpha r))" by (rule run_src_inv[OF I(3) I(2) assms(3)])
    have Q: "sQ (alpha r) = []" using I(3) by (simp add: inv_run_def)
    have ps: "psi (settle i (hd (sH (alpha r) i)) (alpha r)) + 300 * deg (hd (sH (alpha r) i))
        + 100 * (length (sH (alpha r) i) - length (sH (settle i (hd (sH (alpha r) i)) (alpha r)) i)) + 700 \<le> psi (alpha r)"
      if "sH (alpha r) i \<noteq> []"
      using psi_settle[OF I(2) R(1)[OF that] R(2)[OF that] Q] .
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF run_body_spec[OF I(1,2,3)]])
      using inv ps I(2) mult_diff_Suc[OF I(2), of 300] by (auto simp: run_src_def split: if_splits)
  qed
  subgoal using inv_run_round by (auto intro!: Uc_mono)
  done

lemma run_c_spec:
  assumes "wf mem" "inv_run k 0 (alpha mem)" "k \<ge> 1"
  shows "run_c n mem \<le> SPEC (\<lambda>r. wf r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 300 * n)
     (\<lambda>r. Uc (300 * n + psi (alpha mem) - psi (alpha r) + 5))"
  unfolding run_c_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF run_loop_spec[where k = k]] gwp_case_prod)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

subsubsection \<open>Rounds\<close>

definition RC :: nat where "RC = 600 * m' + 400 * n + 100"

lemma round_c_spec:
  assumes "wf mem" "inv_round k (alpha mem)" "k \<ge> 1"
  shows "round_c n mem \<le> SPEC (\<lambda>r. wf r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + RC)
     (\<lambda>r. Uc (RC + psi (alpha mem) - psi (alpha r)))"
  unfolding round_c_def SPEC_def
  apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF ir_c_spec[where k = k]] gwp_SPEC_final[OF pop_all_c_spec[where k = k]]
     gwp_SPEC_final[OF run_c_spec[where k = k]])
  using assms off_n apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(not_cost, (simp add: report_end_run assms; fail))?\<close>)
  apply (all \<open>(post' simps: assms RC_def)?\<close>)
  apply (all \<open>(rule Some_le_SomeI, rule Uc_leI, uc_le, simp add: RC_def, linarith)?\<close>)
  done

lemma rounds_body_spec:
  assumes "wf mem" "inv_round k (alpha mem)" "k \<ge> 1" "k < n"
  shows "rounds_body n (k, mem) \<le> SPEC (\<lambda>(k', r). k' = Suc k \<and> wf r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + RC)
     (\<lambda>(k', r). Uc (RC + psi (alpha mem) - psi (alpha r) + 1))"
  unfolding rounds_body_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF round_c_spec[where k = k]] gwp_SPEC_final[OF addc_spec])
  using assms n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

lemma rounds_loop_spec:
  assumes "wf mem" "inv_round 1 (alpha mem)"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, mem). ltc k n) (rounds_body n) (1, mem)
    \<le> SPEC (\<lambda>(k, r). wf r \<and> (\<exists>k'\<ge>n. inv_round k' (alpha r)) \<and> psi (alpha r) \<le> psi (alpha mem) + (RC + 10) * (n - 1))
       (\<lambda>(k, r). Uc ((RC + 10) * (n - 1) + psi (alpha mem) - psi (alpha r) + 3))"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(k, r). wf r \<and> 1 \<le> k \<and> inv_round k (alpha r)"
        and E = "\<lambda>(k, r). (RC + 10) * (n - k) + psi (alpha r)" and B = "\<lambda>(k, r). k < n" and cb = 1
        and cf = "\<lambda>(k, r) (k', r'). RC + psi (alpha r) - psi (alpha r') + 1"]])
  subgoal using assms by simp
  subgoal for st by (cases st) (simp add: ltc_spec)
  subgoal premises p for st
  proof -
    obtain k r where st: "st = (k, r)" by (cases st)
    have I: "wf r" "inv_round k (alpha r)" "k \<ge> 1" "k < n" using p st by auto
    have md: "(RC + 10) * (n - k) = (RC + 10) * (n - Suc k) + (RC + 10)" using mult_diff_Suc[OF I(4)] .
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF rounds_body_spec[OF I]])
      using md by auto
  qed
  subgoal for st by (cases st) (auto intro!: Uc_mono simp: not_less)
  done

lemma rounds_c_spec:
  assumes "wf mem" "inv_round 1 (alpha mem)"
  shows "rounds_c n mem \<le> SPEC (\<lambda>r. wf r \<and> (\<exists>k\<ge>n. inv_round k (alpha r)) \<and> psi (alpha r) \<le> psi (alpha mem) + (RC + 10) * (n - 1))
     (\<lambda>r. Uc ((RC + 10) * (n - 1) + psi (alpha mem) - psi (alpha r) + 5))"
  unfolding rounds_c_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF rounds_loop_spec] gwp_case_prod)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

subsubsection \<open>Initialization\<close>

lemma psi_init_src:
  assumes "inv_init s st" "s < n"
  shows "psi (init_src s st) + 300 * deg s + 100 * (length (sH st s) - length (sH (init_src s st) s)) + 700 \<le> psi st"
proof -
  define st1 where "st1 = st\<lparr>sD := upd2 (sD st) s s (Some (0, 0))\<rparr>"
  have "\<not> sset st1 s s" "sQ st1 = []" using assms by (auto simp: inv_init_def st1_def)
  then have "psi (settle s s st1) + 300 * deg s + 100 * (length (sH st1 s) - length (sH (settle s s st1) s)) + 700 \<le> psi st1"
    using psi_settle[OF assms(2) assms(2)] by blast
  moreover have "psi st1 = psi st" by (simp add: st1_def psi_upd_D)
  moreover have "sH st1 = sH st" by (simp add: st1_def)
  ultimately show ?thesis by (simp add: init_src_def st1_def)
qed

lemma init_body_spec:
  assumes "wf mem" "s < n" "inv_init s (alpha mem)"
  shows "init_body n (s, mem) \<le> SPEC (\<lambda>(s', r). s' = Suc s \<and> wf r \<and> alpha r = init_src s (alpha mem))
     (\<lambda>(s', r). Uc (180 * deg s + 100 * (length (sH (alpha mem) s) - length (sH (alpha r) s)) + 170))"
proof -
  have L: "sL (alpha mem) s = []" using assms(2,3) by (auto simp: inv_init_def)
  have W: "wmax wt < MAXW" using weight_ok by (simp add: max_snat_def)
  show ?thesis
    unfolding init_body_def SPEC_def
    apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF settle_c_spec] gwp_SPEC_final[OF addc_spec])
    using assms L W n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: assms init_src_def)?\<close>)
    done
qed

lemma init_loop_spec:
  assumes "wf mem" "alpha mem = init_st"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem). ltc s n) (init_body n) (0, mem)
    \<le> SPEC (\<lambda>(s, r). wf r \<and> inv_round 1 (alpha r) \<and> psi (alpha r) \<le> psi init_st + 200 * n)
       (\<lambda>(s, r). Uc (200 * n + psi init_st - psi (alpha r) + 3))"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(s, r). wf r \<and> s \<le> n \<and> inv_init s (alpha r)"
        and E = "\<lambda>(s, r). 200 * (n - s) + psi (alpha r)" and B = "\<lambda>(s, r). s < n" and cb = 1
        and cf = "\<lambda>(s, r) (s', r'). 180 * deg s + 100 * (length (sH (alpha r) s) - length (sH (alpha r') s)) + 170"]])
  subgoal using assms inv_init_0 by simp
  subgoal for st by (cases st) (simp add: ltc_spec)
  subgoal premises p for st
  proof -
    obtain s r where st: "st = (s, r)" by (cases st)
    have I: "wf r" "s < n" "inv_init s (alpha r)" using p st by auto
    have inv: "inv_init (Suc s) (init_src s (alpha r))" by (rule init_src_inv[OF I(3) I(2)])
    note ps = psi_init_src[OF I(3) I(2)]
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF init_body_spec[OF I]])
      using inv ps I(2) mult_diff_Suc[OF I(2), of 200] by auto
  qed
  subgoal using inv_init_round assms by (auto intro!: Uc_mono)
  done

lemma init_c_spec:
  assumes "wf mem" "alpha mem = init_st"
  shows "init_c n mem \<le> SPEC (\<lambda>r. wf r \<and> inv_round 1 (alpha r) \<and> psi (alpha r) \<le> psi init_st + 200 * n)
     (\<lambda>r. Uc (200 * n + psi init_st - psi (alpha r) + 5))"
  unfolding init_c_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF init_loop_spec] gwp_case_prod)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

end

end
