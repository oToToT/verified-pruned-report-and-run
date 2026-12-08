section \<open>Loops of PR\&R\<close>
theory PRR_Loops
  imports PRR_Impl
begin


subsection \<open>Abstract facts for the loops\<close>

context prr_csr
begin

lemma n2_lt: "n + 2 < MAXW"
proof -
  have "n \<le> msize n m'" by (simp add: rbase_vals)
  then have "n < 2^62" using size_ok by linarith
  then show ?thesis by (simp add: max_snat_def)
qed

lemma D_bound:
  assumes L: "inv_L k st v" and DS: "inv_DS st v" and v: "v < n" and D: "sD st v z = Some (a, b)"
  shows "a \<le> n * wmax wt \<and> b \<le> n"
proof (cases "z \<in> set (sL st v)")
  case True
  then have "\<delta> v z = Some (a, b)" using DS D by (simp add: inv_DS_def)
  then have "a \<le> (n - 1) * wmax wt" "b \<le> n - 1" using delta_bound[OF v] by auto
  moreover have "(n - 1) * wmax wt \<le> n * wmax wt" by simp
  ultimately show ?thesis by linarith
next
  case False
  then have Dz: "sD st v z = map_option fst (rmin (sL st v) v z)" using DS unfolding inv_DS_def by blast
  then obtain y where R: "rmin (sL st v) v z = Some ((a, b), y)" using D by (cases "rmin (sL st v) v z") auto
  have yL: "y \<in> set (sL st v)" and e: "(y, z) \<in> set es'" and dd: "(a, b) = the (\<delta> v y) \<oplus> edp y z"
    using rmin_SomeD[OF R] by auto
  have "reachable v y" using yL L by (auto simp: inv_L_def)
  then obtain a' b' where dy: "\<delta> v y = Some (a', b')" by (cases "\<delta> v y") (auto simp: reachable_iff)
  have a': "a' \<le> (n - 1) * wmax wt" and b': "b' \<le> n - 1" using delta_bound[OF v dy] by auto
  have we: "w' y z \<le> wmax wt" using w'_le_wmax[OF e] .
  have ab: "a = a' + w' y z" "b = b' + 1" using dd dy by (simp_all add: edp_def dpadd_def)
  have nn: "(n - 1) * wmax wt + wmax wt = n * wmax wt" using v by (cases n) auto
  show ?thesis using a' b' we ab v nn by linarith
qed

lemma D_ok:
  assumes "inv_L k st v" "inv_DS st v" "v < n" "sD st v z \<noteq> None"
  shows "fst (the (sD st v z)) + wmax wt < MAXW" "snd (the (sD st v z)) + 2 < MAXW"
proof -
  obtain a b where D: "sD st v z = Some (a, b)" using assms(4) by auto
  have ab: "a \<le> n * wmax wt" "b \<le> n" using D_bound[OF assms(1-3) D] by auto
  have "Suc n * wmax wt < MAXW" using weight_ok by (simp add: max_snat_def)
  then show "fst (the (sD st v z)) + wmax wt < MAXW" using D ab by simp
  show "snd (the (sD st v z)) + 2 < MAXW" using D ab n2_lt by simp
qed

definition psi :: "nat prr_st \<Rightarrow> nat" where
  "psi st = 700 * Phi_settle st + 400 * Phi_scan st + 100 * Phi_H st + 50 * Phi_ptr st"

lemma sptr_ireport_edge:
  "sptr (ireport_edge j st) j = skip st (fst (es' ! j)) (snd (es' ! j)) (sptr st j)"
  by (simp add: ireport_edge_def Let_def)

lemma psi_ireport:
  assumes "inv_rep k j st" "j < m'"
  shows "psi (ireport_edge j st) + 50 * (sptr (ireport_edge j st) j - sptr st j) \<le> psi st + 100"
  using ireport_edge_Phi[of k j st] assms unfolding psi_def sptr_ireport_edge by simp

lemma psi_pop:
  assumes "inv_rep k m' st" "sQ st \<noteq> []"
  shows "psi (pop_step st) + 300 * length (sC st (sP st (hd (sQ st)) (hd (sH st (hd (sQ st))))) (hd (sQ st))) + 400
    \<le> psi st"
  using pop_step_Phi[of k st] assms unfolding psi_def by simp

lemma psi_settle:
  assumes "v < n" "x < n" "\<not> sset st v x" "sQ st = []"
  shows "psi (settle v x st) + 300 * deg x + 100 * (length (sH st v) - length (sH (settle v x st) v)) + 700
    \<le> psi st"
  using Phi_settle_settle[OF assms(1-3)] Phi_H_settle[OF assms(1), of x st] Phi_scan_settle[OF assms(4), of v x]
    Phi_ptr_settle[of v x st]
  unfolding psi_def by linarith

lemma psi_upd_D: "psi (st\<lparr>sD := D\<rparr>) = psi st"
  by (simp add: psi_def Phi_settle_def Phi_scan_def Phi_H_def Phi_ptr_def avail_def cong: if_cong)

lemma psi_init: "psi init_st \<le> 700 * (n * (n + m')) + 450 * (n * m')"
proof -
  have "Phi_scan init_st \<le> n * m" by (rule Phi_scan_le_empty) (simp add: init_st_def)
  moreover have "Phi_H init_st = 0" by (simp add: Phi_H_def init_st_def)
  moreover have "Phi_ptr init_st \<le> n * m'" using Phi_ptr_le[of init_st] by (simp add: mult.commute)
  ultimately show ?thesis using Phi_settle_le[of init_st] unfolding psi_def by simp
qed

lemma m_lt: "m' + 1 < MAXW"
proof -
  have "m' + 1 \<le> msize n m'" by (simp add: rbase_vals)
  then show ?thesis using msize_lt by linarith
qed

lemma run_pre:
  assumes I: "inv_run k i st" and i: "i < n" and H: "sH st i \<noteq> []"
  defines "x \<equiv> hd (sH st i)"
  shows "x < n" "\<not> sset st i x" "length (sL st i) < n" "\<And>u. i \<noteq> x \<Longrightarrow> u < n \<Longrightarrow> i \<notin> set (sC st x u)"
    "sD st i x \<noteq> None" "fst (the (sD st i x)) + wmax wt < MAXW" "snd (the (sD st i x)) + 2 < MAXW"
proof -
  have R: "inv_L k st i" "inv_DS st i" "inv_H st i"
    "unset st i \<noteq> {} \<longrightarrow> sH st i \<noteq> [] \<and> hd (sH st i) = tgt st i" "unset st i = {} \<longrightarrow> sH st i = []"
    "inv_C st"
    using I i by (auto simp: inv_run_def)
  have un: "unset st i \<noteq> {}" using R(5) H by blast
  have xt: "x = tgt st i" using R(4) un by (simp add: x_def)
  have xu: "x \<in> unset st i" using tgt_props(1)[OF un] xt by simp
  then have rx: "reachable i x" and nx: "\<not> sset st i x" by (auto simp: unset'_def)
  show "x < n" using reachable_V[OF rx] i by auto
  show "\<not> sset st i x" by (rule nx)
  have xL: "x \<notin> set (sL st i)" using nx R(1) inv_L_sset by blast
  have sub: "set (sL st i) \<subset> reachset i" using R(1) xL rx by (auto simp: inv_L_def)
  have "length (sL st i) = card (set (sL st i))" using inv_L_card[OF R(1)] by simp
  also have "\<dots> < card (reachset i)" by (rule psubset_card_mono[OF finite_reachset sub])
  also have "\<dots> \<le> n" by (rule card_reachset_le[OF i])
  finally show "length (sL st i) < n" .
  show "\<And>u. i \<noteq> x \<Longrightarrow> u < n \<Longrightarrow> i \<notin> set (sC st x u)" using R(6) xL by (auto simp: inv_C_def)
  have xH: "x \<in> set (sH st i)" using H by (simp add: x_def)
  show D: "sD st i x \<noteq> None" using R(3) xH nx by (auto simp: inv_H_def)
  show "fst (the (sD st i x)) + wmax wt < MAXW" "snd (the (sD st i x)) + 2 < MAXW"
    using D_ok[OF R(1,2) i D] by auto
qed

lemma inv_run_round: "inv_run k n st \<Longrightarrow> inv_round (Suc k) st"
  by (auto simp: inv_run_def inv_round_def)

lemma inv_init_round: "inv_init n st \<Longrightarrow> inv_round 1 st"
proof -
  assume I: "inv_init n st"
  have L1: "x = v" if "v < n" "x \<in> set (sL st v)" for v x
  proof -
    have "inv_L (Suc 0) st v" using I that by (simp add: inv_init_def One_nat_def)
    then show ?thesis using inv_L_one that(2) by blast
  qed
  show ?thesis using I L1
    by (auto simp: inv_init_def inv_round_def inv_C_def inv_ptr_def dest: inv_L_sset)
qed

end

subsection \<open>Settling a vertex\<close>

definition relax_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "relax_body n s x st = (case st of (j, mem) \<Rightarrow> doN {
     t \<leftarrow> rd_dst mem j;
     w \<leftarrow> rd_wt mem j;
     mem \<leftarrow> relax_c n mem s x t w;
     j \<leftarrow> addc j 1;
     RETURNT (j, mem) })"

definition relax_all_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "relax_all_c n mem s x = doN {
     lo \<leftarrow> rd_off mem x;
     x1 \<leftarrow> addc x 1;
     hi \<leftarrow> rd_off mem x1;
     (j, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). ltc j hi) (relax_body n s x) (lo, mem);
     RETURNT mem }"

definition popc_cond :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (bool, ecost) nrest" where
  "popc_cond n s mem = doN {
     e \<leftarrow> rd_Hempty mem s;
     MIf e (RETURNT False) (doN {
       v \<leftarrow> rd_Htop mem s;
       ns \<leftarrow> rd_unset n mem s v;
       MIf ns (RETURNT False) (RETURNT True) }) }"

definition popc_body :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "popc_body n s mem = doN { v \<leftarrow> rd_Htop mem s; Hrem_c n mem s v }"

definition pop_settled_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "pop_settled_c n mem s = monadic_WHILEIT (\<lambda>_. True) (popc_cond n s) (popc_body n s) mem"

definition settle_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "settle_c n mem s x = doN {
     mem \<leftarrow> settle_mark_c n mem s x;
     mem \<leftarrow> relax_all_c n mem s x;
     pop_settled_c n mem s }"

sepref_register relax_body relax_all_c popc_cond popc_body pop_settled_c settle_c

sepref_def relax_body_impl is "uncurry3 relax_body" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding relax_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def relax_all_impl is "uncurry3 relax_all_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding relax_all_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def popc_cond_impl is "uncurry2 popc_cond" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding popc_cond_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def popc_body_impl is "uncurry2 popc_body" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>d \<rightarrow>\<^sub>a ma"
  unfolding popc_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_settled_impl is "uncurry2 pop_settled_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding pop_settled_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def settle_impl is "uncurry3 settle_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding settle_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

context prr_csr
begin

lemma off_le_m: "x \<le> n \<Longrightarrow> off ! x \<le> m'"
  using off_mono'[of x n] off_n by simp

lemma aH_distinct: "wf mem \<Longrightarrow> distinct (sH (alpha mem) s)"
proof (cases "s < n")
  case True
  assume "wf mem"
  then show ?thesis using wf_H_alpha[OF _ True] by (simp add: wf_H_def dll_def)
qed (simp add: aH_def alpha_sel)

lemma fold_relax_settled_D:
  "sset st s x \<Longrightarrow> sD (fold (relax s x) ts st) s x = sD st s x"
proof (induction ts arbitrary: st)
  case (Cons t ts)
  have "sD (relax s x t st) s x = sD st s x"
    using Cons.prems by (cases "t = x") (auto simp: relax_noop_settled relax_def Let_def)
  then show ?case using Cons by simp
qed simp

lemma relax_body_spec:
  assumes "wf mem" "s < n" "x < n" "off ! x \<le> j" "j < off ! Suc x"
    "sD (alpha mem) s x \<noteq> None" "fst (the (sD (alpha mem) s x)) + wmax wt < MAXW"
    "snd (the (sD (alpha mem) s x)) + 2 < MAXW"
  shows "relax_body n s x (j, mem)
    \<le> SPEC (\<lambda>(j', r). j' = Suc j \<and> wf r \<and> alpha r = relax s x (dst ! j) (alpha mem)) (\<lambda>_. Uc 175)"
proof -
  have jm: "j < m'" using assms(3,5) off_le_m[of "Suc x"] by simp
  have src: "csr_src off j = x" using src_eqI assms(3-5) by blast
  have w: "w' x (dst ! j) = wt ! j" using csr_w_nth[OF jm] src by simp
  have W: "fst (the (sD (alpha mem) s x)) + wt ! j < MAXW" using wt_le_wmax[OF jm] assms(7) by simp
  have t: "dst ! j < n" using dst_V[OF jm] .
  have jM: "j + 1 < MAXW" using jm m_lt by linarith
  show ?thesis
    unfolding relax_body_def SPEC_def arith_defs
    apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF relax_c_spec])
    using assms jm w W t jM apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: )?\<close>)
    done
qed

lemma relax_loop_spec:
  assumes "wf mem" "s < n" "x < n" "sset (alpha mem) s x" "sD (alpha mem) s x \<noteq> None"
    "fst (the (sD (alpha mem) s x)) + wmax wt < MAXW" "snd (the (sD (alpha mem) s x)) + 2 < MAXW"
    "lo = off ! x" "hi = off ! Suc x"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). ltc j hi) (relax_body n s x) (lo, mem)
    \<le> SPEC (\<lambda>(j, r). wf r \<and> alpha r = relax_all s x (alpha mem)) (\<lambda>_. Uc (180 * deg x + 3))"
proof -
  have lohi: "lo \<le> hi" using assms(3,8,9) off_mono by simp
  show ?thesis
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(j, r). wf r \<and> lo \<le> j \<and> j \<le> hi \<and> alpha r = fold (relax s x) (map ((!) dst) [lo..<j]) (alpha mem)"
          and E = "\<lambda>(j, r). 180 * (hi - j)" and B = "\<lambda>(j, r). j < hi" and cb = 1 and cf = "\<lambda>_ _. 175"]])
    subgoal using assms lohi by simp
    subgoal for st by (cases st) (simp add: ltc_spec)
    subgoal premises p for st
    proof -
      obtain j r where st: "st = (j, r)" by (cases st)
      have r: "wf r" "lo \<le> j" "j < hi" "alpha r = fold (relax s x) (map ((!) dst) [lo..<j]) (alpha mem)"
        using p st by auto
      have D: "sD (alpha r) s x = sD (alpha mem) s x" using r(4) fold_relax_settled_D assms(4) by simp
      have upt: "[lo..<Suc j] = [lo..<j] @ [j]" using r(2) by simp
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF relax_body_spec])
        using r D assms upt by (auto split: prod.splits)
    qed
    subgoal using assms by (auto split: prod.splits simp: relax_all_def out_csr deg_csr intro!: Uc_mono)
    done
qed

lemma relax_all_c_spec:
  assumes "wf mem" "s < n" "x < n" "sset (alpha mem) s x" "sD (alpha mem) s x \<noteq> None"
    "fst (the (sD (alpha mem) s x)) + wmax wt < MAXW" "snd (the (sD (alpha mem) s x)) + 2 < MAXW"
  shows "relax_all_c n mem s x \<le> SPEC (\<lambda>r. wf r \<and> alpha r = relax_all s x (alpha mem)) (\<lambda>_. Uc (180 * deg x + 30))"
  unfolding relax_all_c_def SPEC_def
  apply (spec_vcg rules: rw_rules gwp_SPEC_final[OF addc_spec] gwp_SPEC_final[OF relax_loop_spec] gwp_case_prod)
  using assms n_lt n2_lt apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

lemma popc_cond_spec:
  assumes "wf mem" "s < n"
  shows "popc_cond n s mem \<le> SPEC (\<lambda>b. b = (sH (alpha mem) s \<noteq> [] \<and> sset (alpha mem) s (hd (sH (alpha mem) s)))) (\<lambda>_. Uc 35)"
  unfolding popc_cond_def SPEC_def arith_defs
  apply (spec_vcg rules: rw_rules)
  using assms apply (all \<open>(not_cost, (simp add: Htop_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms)?\<close>)
  done

lemma popc_body_spec:
  assumes "wf mem" "s < n" "sH (alpha mem) s \<noteq> []"
  shows "popc_body n s mem \<le> SPEC (\<lambda>r. wf r \<and> alpha r = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := tl (sH (alpha mem) s))\<rparr>) (\<lambda>_. Uc 55)"
  unfolding popc_body_def SPEC_def arith_defs
  apply (spec_vcg rules: rw_rules)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: assms removeAll_hd aH_distinct)?\<close>)
  done

lemma pop_settled_c_spec:
  assumes "wf mem" "s < n"
  shows "pop_settled_c n mem s \<le> SPEC (\<lambda>r. wf r \<and> alpha r = pop_settled s (alpha mem))
     (\<lambda>r. Uc (100 * (length (sH (alpha mem) s) - length (sH (alpha r) s)) + 37))"
proof -
  define H0 where "H0 = sH (alpha mem) s"
  define I where "I r \<longleftrightarrow> wf r \<and> (\<exists>i\<le>length H0. alpha r = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := drop i H0)\<rparr>
      \<and> (\<forall>k<i. sset (alpha mem) s (H0 ! k)))" for r
  show ?thesis
    unfolding pop_settled_c_def
    apply (rule SPEC_conseq[OF while_Uc[where I = I and E = "\<lambda>r. 100 * length (sH (alpha r) s)"
          and B = "\<lambda>r. sH (alpha r) s \<noteq> [] \<and> sset (alpha r) s (hd (sH (alpha r) s))"
          and cb = 35 and cf = "\<lambda>_ _. 55"]])
    subgoal unfolding I_def using assms(1) by (intro conjI exI[of _ 0]) (auto simp: H0_def)
    subgoal for r using assms(2) popc_cond_spec[of r] by (simp add: I_def)
    subgoal premises p for r
    proof -
      obtain i where i: "wf r" "i \<le> length H0" "alpha r = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := drop i H0)\<rparr>"
        "\<forall>k<i. sset (alpha mem) s (H0 ! k)"
        using p(1) by (auto simp: I_def)
      have Hr: "sH (alpha r) s = drop i H0" "sset (alpha r) = sset (alpha mem)" using i(3) by simp_all
      have ne: "drop i H0 \<noteq> []" and top: "sset (alpha mem) s (hd (drop i H0))" using p(2) Hr by auto
      have il: "i < length H0" using ne by simp
      have hdi: "hd (drop i H0) = H0 ! i" using il by (simp add: hd_drop_conv_nth)
      have tl: "tl (drop i H0) = drop (Suc i) H0" by (simp add: drop_Suc tl_drop)
      show ?thesis
        apply (rule SPEC_conseq[OF popc_body_spec])
        using i Hr ne top il hdi tl assms(2) apply (simp_all add: I_def)
        apply (intro conjI exI[of _ "Suc i"])
        apply (auto simp: less_Suc_eq)
        done
    qed
    subgoal premises p for r
    proof -
      obtain i where i: "wf r" "i \<le> length H0" "alpha r = (alpha mem)\<lparr>sH := (sH (alpha mem))(s := drop i H0)\<rparr>"
        "\<forall>k<i. sset (alpha mem) s (H0 ! k)"
        using p by (auto simp: I_def)
      have "dropWhile (sset (alpha mem) s) H0 = drop i H0"
        by (rule dropWhile_drop) (use i p in auto)
      then show ?thesis using i p by (auto simp: pop_settled_def H0_def intro!: Uc_mono)
    qed
    done
qed

lemma settle_c_spec:
  assumes "wf mem" "s < n" "x < n" "length (sL (alpha mem) s) < n"
    "\<And>u'. s \<noteq> x \<Longrightarrow> u' < n \<Longrightarrow> s \<notin> set (sC (alpha mem) x u')"
    "sD (alpha mem) s x \<noteq> None" "fst (the (sD (alpha mem) s x)) + wmax wt < MAXW"
    "snd (the (sD (alpha mem) s x)) + 2 < MAXW"
  shows "settle_c n mem s x \<le> SPEC (\<lambda>r. wf r \<and> alpha r = settle s x (alpha mem))
     (\<lambda>r. Uc (180 * deg x + 100 * (length (sH (alpha mem) s) - length (sH (alpha r) s)) + 150))"
  unfolding settle_c_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF settle_mark_c_spec] gwp_SPEC_final[OF relax_all_c_spec]
      gwp_SPEC_final[OF pop_settled_c_spec])
  using assms apply (all \<open>(not_cost, (simp add: settle_mark_def; fail))?\<close>)
  apply (all \<open>(post simps: assms settle_def)?\<close>)
  done

end

end
