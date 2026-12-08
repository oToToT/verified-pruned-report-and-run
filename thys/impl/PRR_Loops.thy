section \<open>Loops of PR\&R\<close>
theory PRR_Loops
  imports PRR_Impl
begin


subsection \<open>Abstract facts for the loops\<close>

context prr_csr
begin

lemma n2_lt: "n + 2 < word_bound"
proof -
  have "n \<le> memory_size n m'" by (simp add: region_base_vals)
  then have "n < 2^62" using size_ok by linarith
  then show ?thesis by (simp add: max_snat_def)
qed

lemma D_bound:
  assumes L: "inv_settled_order k st v" and DS: "inv_distance st v" and v: "v < n" and D: "distance st v z = Some (a, b)"
  shows "a \<le> n * max_weight wt \<and> b \<le> n"
proof (cases "z \<in> set (settled_order st v)")
  case True
  then have "\<delta> v z = Some (a, b)" using DS D by (simp add: inv_distance_def)
  then have "a \<le> (n - 1) * max_weight wt" "b \<le> n - 1" using delta_bound[OF v] by auto
  moreover have "(n - 1) * max_weight wt \<le> n * max_weight wt" by simp
  ultimately show ?thesis by linarith
next
  case False
  then have Dz: "distance st v z = map_option fst (relax_min (settled_order st v) v z)" using DS unfolding inv_distance_def by blast
  then obtain y where R: "relax_min (settled_order st v) v z = Some ((a, b), y)" using D by (cases "relax_min (settled_order st v) v z") auto
  have yL: "y \<in> set (settled_order st v)" and e: "(y, z) \<in> set es'" and dd: "(a, b) = the (\<delta> v y) \<oplus> edge_dist_pair y z"
    using relax_min_SomeD[OF R] by auto
  have "reachable v y" using yL L by (auto simp: inv_settled_order_def)
  then obtain a' b' where dy: "\<delta> v y = Some (a', b')" by (cases "\<delta> v y") (auto simp: reachable_iff)
  have a': "a' \<le> (n - 1) * max_weight wt" and b': "b' \<le> n - 1" using delta_bound[OF v dy] by auto
  have we: "w' y z \<le> max_weight wt" using w'_le_max_weight[OF e] .
  have ab: "a = a' + w' y z" "b = b' + 1" using dd dy by (simp_all add: edge_dist_pair_def dist_pair_add_def)
  have nn: "(n - 1) * max_weight wt + max_weight wt = n * max_weight wt" using v by (cases n) auto
  show ?thesis using a' b' we ab v nn by linarith
qed

lemma D_ok:
  assumes "inv_settled_order k st v" "inv_distance st v" "v < n" "distance st v z \<noteq> None"
  shows "fst (the (distance st v z)) + max_weight wt < word_bound" "snd (the (distance st v z)) + 2 < word_bound"
proof -
  obtain a b where D: "distance st v z = Some (a, b)" using assms(4) by auto
  have ab: "a \<le> n * max_weight wt" "b \<le> n" using D_bound[OF assms(1-3) D] by auto
  have "Suc n * max_weight wt < word_bound" using weight_ok by (simp add: max_snat_def)
  then show "fst (the (distance st v z)) + max_weight wt < word_bound" using D ab by simp
  show "snd (the (distance st v z)) + 2 < word_bound" using D ab n2_lt by simp
qed

definition psi :: "nat prr_state \<Rightarrow> nat" where
  "psi st = 700 * Phi_settle st + 400 * Phi_scan st + 100 * Phi_stack st + 50 * Phi_pointer st"

lemma edge_pointer_initial_report_edge:
  "edge_pointer (initial_report_edge j st) j = skip_settled st (fst (es' ! j)) (snd (es' ! j)) (edge_pointer st j)"
  by (simp add: initial_report_edge_def Let_def)

lemma psi_ireport:
  assumes "inv_report k j st" "j < m'"
  shows "psi (initial_report_edge j st) + 50 * (edge_pointer (initial_report_edge j st) j - edge_pointer st j) \<le> psi st + 100"
  using initial_report_edge_Phi[of k j st] assms unfolding psi_def edge_pointer_initial_report_edge by simp

lemma psi_pop:
  assumes "inv_report k m' st" "queue st \<noteq> []"
  shows "psi (additional_report_step st) + 300 * length (sources_via st (parent st (hd (queue st)) (hd (stack st (hd (queue st))))) (hd (queue st))) + 400
    \<le> psi st"
  using additional_report_step_Phi[of k st] assms unfolding psi_def by simp

lemma psi_settle:
  assumes "v < n" "x < n" "\<not> settled st v x" "queue st = []"
  shows "psi (settle v x st) + 300 * out_degree x + 100 * (length (stack st v) - length (stack (settle v x st) v)) + 700
    \<le> psi st"
  using Phi_settle_settle[OF assms(1-3)] Phi_stack_settle[OF assms(1), of x st] Phi_scan_settle[OF assms(4), of v x]
    Phi_pointer_settle[of v x st]
  unfolding psi_def by linarith

lemma psi_upd_D: "psi (st\<lparr>distance := D\<rparr>) = psi st"
  by (simp add: psi_def Phi_settle_def Phi_scan_def Phi_stack_def Phi_pointer_def available_def cong: if_cong)

lemma psi_init: "psi initial_state \<le> 700 * (n * (n + m')) + 450 * (n * m')"
proof -
  have "Phi_scan initial_state \<le> n * m" by (rule Phi_scan_le_empty) (simp add: initial_state_def)
  moreover have "Phi_stack initial_state = 0" by (simp add: Phi_stack_def initial_state_def)
  moreover have "Phi_pointer initial_state \<le> n * m'" using Phi_pointer_le[of initial_state] by (simp add: mult.commute)
  ultimately show ?thesis using Phi_settle_le[of initial_state] unfolding psi_def by simp
qed

lemma m_lt: "m' + 1 < word_bound"
proof -
  have "m' + 1 \<le> memory_size n m'" by (simp add: region_base_vals)
  then show ?thesis using memory_size_lt by linarith
qed

lemma run_pre:
  assumes I: "inv_run k i st" and i: "i < n" and H: "stack st i \<noteq> []"
  defines "x \<equiv> hd (stack st i)"
  shows "x < n" "\<not> settled st i x" "length (settled_order st i) < n" "\<And>u. i \<noteq> x \<Longrightarrow> u < n \<Longrightarrow> i \<notin> set (sources_via st x u)"
    "distance st i x \<noteq> None" "fst (the (distance st i x)) + max_weight wt < word_bound" "snd (the (distance st i x)) + 2 < word_bound"
proof -
  have R: "inv_settled_order k st i" "inv_distance st i" "inv_stack st i"
    "unsettled st i \<noteq> {} \<longrightarrow> stack st i \<noteq> [] \<and> hd (stack st i) = next_target st i" "unsettled st i = {} \<longrightarrow> stack st i = []"
    "inv_sources_via st"
    using I i by (auto simp: inv_run_def)
  have un: "unsettled st i \<noteq> {}" using R(5) H by blast
  have xt: "x = next_target st i" using R(4) un by (simp add: x_def)
  have xu: "x \<in> unsettled st i" using next_target_props(1)[OF un] xt by simp
  then have rx: "reachable i x" and nx: "\<not> settled st i x" by (auto simp: unsettled'_def)
  show "x < n" using reachable_V[OF rx] i by auto
  show "\<not> settled st i x" by (rule nx)
  have xL: "x \<notin> set (settled_order st i)" using nx R(1) inv_settled_order_settled by blast
  have sub: "set (settled_order st i) \<subset> reachable_set i" using R(1) xL rx by (auto simp: inv_settled_order_def)
  have "length (settled_order st i) = card (set (settled_order st i))" using inv_settled_order_card[OF R(1)] by simp
  also have "\<dots> < card (reachable_set i)" by (rule psubset_card_mono[OF finite_reachable_set sub])
  also have "\<dots> \<le> n" by (rule card_reachable_set_le[OF i])
  finally show "length (settled_order st i) < n" .
  show "\<And>u. i \<noteq> x \<Longrightarrow> u < n \<Longrightarrow> i \<notin> set (sources_via st x u)" using R(6) xL by (auto simp: inv_sources_via_def)
  have xH: "x \<in> set (stack st i)" using H by (simp add: x_def)
  show D: "distance st i x \<noteq> None" using R(3) xH nx by (auto simp: inv_stack_def)
  show "fst (the (distance st i x)) + max_weight wt < word_bound" "snd (the (distance st i x)) + 2 < word_bound"
    using D_ok[OF R(1,2) i D] by auto
qed

lemma inv_run_round: "inv_run k n st \<Longrightarrow> inv_round (Suc k) st"
  by (auto simp: inv_run_def inv_round_def)

lemma inv_init_round: "inv_init n st \<Longrightarrow> inv_round 1 st"
proof -
  assume I: "inv_init n st"
  have L1: "x = v" if "v < n" "x \<in> set (settled_order st v)" for v x
  proof -
    have "inv_settled_order (Suc 0) st v" using I that by (simp add: inv_init_def One_nat_def)
    then show ?thesis using inv_settled_order_one that(2) by blast
  qed
  show ?thesis using I L1
    by (auto simp: inv_init_def inv_round_def inv_sources_via_def inv_edge_pointer_def dest: inv_settled_order_settled)
qed

end

subsection \<open>Settling a vertex\<close>

definition relax_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "relax_body n s x st = (case st of (j, mem) \<Rightarrow> doN {
     t \<leftarrow> read_target mem j;
     w \<leftarrow> read_weight mem j;
     mem \<leftarrow> relax_prog n mem s x t w;
     j \<leftarrow> add_op j 1;
     RETURNT (j, mem) })"

definition relax_all_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "relax_all_prog n mem s x = doN {
     lo \<leftarrow> read_offset mem x;
     x1 \<leftarrow> add_op x 1;
     hi \<leftarrow> read_offset mem x1;
     (j, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). less_op j hi) (relax_body n s x) (lo, mem);
     RETURNT mem }"

definition pop_settled_cond :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (bool, ecost) nrest" where
  "pop_settled_cond n s mem = doN {
     e \<leftarrow> read_stack_empty mem s;
     MIf e (RETURNT False) (doN {
       v \<leftarrow> read_stack_top mem s;
       ns \<leftarrow> read_unsettled n mem s v;
       MIf ns (RETURNT False) (RETURNT True) }) }"

definition pop_settled_body :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "pop_settled_body n s mem = doN { v \<leftarrow> read_stack_top mem s; stack_remove_prog n mem s v }"

definition pop_settled_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "pop_settled_prog n mem s = monadic_WHILEIT (\<lambda>_. True) (pop_settled_cond n s) (pop_settled_body n s) mem"

definition settle_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "settle_prog n mem s x = doN {
     mem \<leftarrow> settle_mark_prog n mem s x;
     mem \<leftarrow> relax_all_prog n mem s x;
     pop_settled_prog n mem s }"

sepref_register relax_body relax_all_prog pop_settled_cond pop_settled_body pop_settled_prog settle_prog

sepref_def relax_body_impl is "uncurry3 relax_body" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding relax_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def relax_all_impl is "uncurry3 relax_all_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding relax_all_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_settled_cond_impl is "uncurry2 pop_settled_cond" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding pop_settled_cond_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_settled_body_impl is "uncurry2 pop_settled_body" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding pop_settled_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_settled_impl is "uncurry2 pop_settled_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding pop_settled_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def settle_impl is "uncurry3 settle_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding settle_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

context prr_csr
begin

lemma off_le_m: "x \<le> n \<Longrightarrow> off ! x \<le> m'"
  using off_mono'[of x n] off_n by simp

lemma alpha_stack_distinct: "well_formed_memory mem \<Longrightarrow> distinct (stack (alpha mem) s)"
proof (cases "s < n")
  case True
  assume "well_formed_memory mem"
  then show ?thesis using well_formed_stack_alpha[OF _ True] by (simp add: well_formed_stack_def doubly_linked_def)
qed (simp add: alpha_stack_def alpha_sel)

lemma fold_relax_settled_D:
  "settled st s x \<Longrightarrow> distance (fold (relax s x) ts st) s x = distance st s x"
proof (induction ts arbitrary: st)
  case (Cons t ts)
  have "distance (relax s x t st) s x = distance st s x"
    using Cons.prems by (cases "t = x") (auto simp: relax_noop_settled relax_def Let_def)
  then show ?case using Cons by simp
qed simp

lemma relax_body_spec:
  assumes "well_formed_memory mem" "s < n" "x < n" "off ! x \<le> j" "j < off ! Suc x"
    "distance (alpha mem) s x \<noteq> None" "fst (the (distance (alpha mem) s x)) + max_weight wt < word_bound"
    "snd (the (distance (alpha mem) s x)) + 2 < word_bound"
  shows "relax_body n s x (j, mem)
    \<le> SPEC (\<lambda>(j', r). j' = Suc j \<and> well_formed_memory r \<and> alpha r = relax s x (dst ! j) (alpha mem)) (\<lambda>_. each_operation 175)"
proof -
  have jm: "j < m'" using assms(3,5) off_le_m[of "Suc x"] by simp
  have src: "csr_source off j = x" using source_eqI assms(3-5) by blast
  have w: "w' x (dst ! j) = wt ! j" using csr_weight_nth[OF jm] src by simp
  have W: "fst (the (distance (alpha mem) s x)) + wt ! j < word_bound" using wt_le_max_weight[OF jm] assms(7) by simp
  have t: "dst ! j < n" using dst_V[OF jm] .
  have jM: "j + 1 < word_bound" using jm m_lt by linarith
  show ?thesis
    unfolding relax_body_def SPEC_def arith_defs
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF relax_prog_spec])
    using assms jm w W t jM apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: )?\<close>)
    done
qed

lemma relax_loop_spec:
  assumes "well_formed_memory mem" "s < n" "x < n" "settled (alpha mem) s x" "distance (alpha mem) s x \<noteq> None"
    "fst (the (distance (alpha mem) s x)) + max_weight wt < word_bound" "snd (the (distance (alpha mem) s x)) + 2 < word_bound"
    "lo = off ! x" "hi = off ! Suc x"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). less_op j hi) (relax_body n s x) (lo, mem)
    \<le> SPEC (\<lambda>(j, r). well_formed_memory r \<and> alpha r = relax_all s x (alpha mem)) (\<lambda>_. each_operation (180 * out_degree x + 3))"
proof -
  have lohi: "lo \<le> hi" using assms(3,8,9) off_mono by simp
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(j, r). well_formed_memory r \<and> lo \<le> j \<and> j \<le> hi \<and> alpha r = fold (relax s x) (map ((!) dst) [lo..<j]) (alpha mem)"
          and E = "\<lambda>(j, r). 180 * (hi - j)" and B = "\<lambda>(j, r). j < hi" and cb = 1 and cf = "\<lambda>_ _. 175"]])
    subgoal using assms lohi by simp
    subgoal for st by (cases st) (simp add: less_op_spec)
    subgoal premises p for st
    proof -
      obtain j r where st: "st = (j, r)" by (cases st)
      have r: "well_formed_memory r" "lo \<le> j" "j < hi" "alpha r = fold (relax s x) (map ((!) dst) [lo..<j]) (alpha mem)"
        using p st by auto
      have D: "distance (alpha r) s x = distance (alpha mem) s x" using r(4) fold_relax_settled_D assms(4) by simp
      have upt: "[lo..<Suc j] = [lo..<j] @ [j]" using r(2) by simp
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF relax_body_spec])
        using r D assms upt by (auto split: prod.splits)
    qed
    subgoal using assms by (auto split: prod.splits simp: relax_all_def out_neighbors_csr out_degree_csr intro!: each_operation_mono)
    done
qed

lemma relax_all_prog_spec:
  assumes "well_formed_memory mem" "s < n" "x < n" "settled (alpha mem) s x" "distance (alpha mem) s x \<noteq> None"
    "fst (the (distance (alpha mem) s x)) + max_weight wt < word_bound" "snd (the (distance (alpha mem) s x)) + 2 < word_bound"
  shows "relax_all_prog n mem s x \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = relax_all s x (alpha mem)) (\<lambda>_. each_operation (180 * out_degree x + 30))"
  unfolding relax_all_prog_def SPEC_def
  apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF relax_loop_spec] gwp_case_prod)
  using assms n_lt n2_lt apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

lemma pop_settled_cond_spec:
  assumes "well_formed_memory mem" "s < n"
  shows "pop_settled_cond n s mem \<le> SPEC (\<lambda>b. b = (stack (alpha mem) s \<noteq> [] \<and> settled (alpha mem) s (hd (stack (alpha mem) s)))) (\<lambda>_. each_operation 35)"
  unfolding pop_settled_cond_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules)
  using assms apply (all \<open>(not_cost, (simp add: Htop_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms)?\<close>)
  done

lemma pop_settled_body_spec:
  assumes "well_formed_memory mem" "s < n" "stack (alpha mem) s \<noteq> []"
  shows "pop_settled_body n s mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := tl (stack (alpha mem) s))\<rparr>) (\<lambda>_. each_operation 55)"
  unfolding pop_settled_body_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: assms removeAll_hd alpha_stack_distinct)?\<close>)
  done

lemma pop_settled_prog_spec:
  assumes "well_formed_memory mem" "s < n"
  shows "pop_settled_prog n mem s \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = pop_settled s (alpha mem))
     (\<lambda>r. each_operation (100 * (length (stack (alpha mem) s) - length (stack (alpha r) s)) + 37))"
proof -
  define H0 where "H0 = stack (alpha mem) s"
  define I where "I r \<longleftrightarrow> well_formed_memory r \<and> (\<exists>i\<le>length H0. alpha r = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := drop i H0)\<rparr>
      \<and> (\<forall>k<i. settled (alpha mem) s (H0 ! k)))" for r
  show ?thesis
    unfolding pop_settled_prog_def
    apply (rule SPEC_conseq[OF while_each_operation[where I = I and E = "\<lambda>r. 100 * length (stack (alpha r) s)"
          and B = "\<lambda>r. stack (alpha r) s \<noteq> [] \<and> settled (alpha r) s (hd (stack (alpha r) s))"
          and cb = 35 and cf = "\<lambda>_ _. 55"]])
    subgoal unfolding I_def using assms(1) by (intro conjI exI[of _ 0]) (auto simp: H0_def)
    subgoal for r using assms(2) pop_settled_cond_spec[of r] by (simp add: I_def)
    subgoal premises p for r
    proof -
      obtain i where i: "well_formed_memory r" "i \<le> length H0" "alpha r = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := drop i H0)\<rparr>"
        "\<forall>k<i. settled (alpha mem) s (H0 ! k)"
        using p(1) by (auto simp: I_def)
      have Hr: "stack (alpha r) s = drop i H0" "settled (alpha r) = settled (alpha mem)" using i(3) by simp_all
      have ne: "drop i H0 \<noteq> []" and top: "settled (alpha mem) s (hd (drop i H0))" using p(2) Hr by auto
      have il: "i < length H0" using ne by simp
      have hdi: "hd (drop i H0) = H0 ! i" using il by (simp add: hd_drop_conv_nth)
      have tl: "tl (drop i H0) = drop (Suc i) H0" by (simp add: drop_Suc tl_drop)
      show ?thesis
        apply (rule SPEC_conseq[OF pop_settled_body_spec])
        using i Hr ne top il hdi tl assms(2) apply (simp_all add: I_def)
        apply (intro conjI exI[of _ "Suc i"])
        apply (auto simp: less_Suc_eq)
        done
    qed
    subgoal premises p for r
    proof -
      obtain i where i: "well_formed_memory r" "i \<le> length H0" "alpha r = (alpha mem)\<lparr>stack := (stack (alpha mem))(s := drop i H0)\<rparr>"
        "\<forall>k<i. settled (alpha mem) s (H0 ! k)"
        using p by (auto simp: I_def)
      have "dropWhile (settled (alpha mem) s) H0 = drop i H0"
        by (rule dropWhile_drop) (use i p in auto)
      then show ?thesis using i p by (auto simp: pop_settled_def H0_def intro!: each_operation_mono)
    qed
    done
qed

lemma settle_prog_spec:
  assumes "well_formed_memory mem" "s < n" "x < n" "length (settled_order (alpha mem) s) < n"
    "\<And>u'. s \<noteq> x \<Longrightarrow> u' < n \<Longrightarrow> s \<notin> set (sources_via (alpha mem) x u')"
    "distance (alpha mem) s x \<noteq> None" "fst (the (distance (alpha mem) s x)) + max_weight wt < word_bound"
    "snd (the (distance (alpha mem) s x)) + 2 < word_bound"
  shows "settle_prog n mem s x \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = settle s x (alpha mem))
     (\<lambda>r. each_operation (180 * out_degree x + 100 * (length (stack (alpha mem) s) - length (stack (alpha r) s)) + 150))"
  unfolding settle_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF settle_mark_prog_spec] gwp_SPEC_final[OF relax_all_prog_spec]
      gwp_SPEC_final[OF pop_settled_prog_spec])
  using assms apply (all \<open>(not_cost, (simp add: settle_mark_def; fail))?\<close>)
  apply (all \<open>(post simps: assms settle_def)?\<close>)
  done

end

end
