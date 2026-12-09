section \<open>All-pairs shortest paths with signed weights, in LLVM\<close>
theory PRR_APSP
  imports PRR.PRR_Main "PRR_Generic.PRR_Johnson"
begin

text \<open>
  The verified program \<open>prr_apsp\<close> takes a graph in CSR form with signed 64 bit
  weights. It computes a potential with Bellman-Ford, checks it, and either reports a
  negative cycle or reweights the edges to natural numbers (Johnson's reweighting),
  runs the verified PR\&R program on them and shifts the distances back.

  Bellman-Ford starts from the zero potential and stops early in two cases:
  \<^item> after a pass that changes nothing: the potential is then a fixpoint, so it equals
    the potential after \<open>n\<close> passes. With non-negative weights this happens after the
    first pass, so such graphs cost only \<open>O(m)\<close> on top of PR\&R;
  \<^item> when a value would drop below \<open>-2^62\<close>: without a negative cycle every value is
    the length of a walk with at most \<open>n\<close> edges, which the precondition keeps above
    \<open>-2^62\<close>, so the graph has a negative cycle.
  So the values never leave \<open>[-2^62, 0]\<close>, and the precondition on the weights only
  has to cover the reweighted graph: \<open>(n + 1) (P + n N) < 2^62\<close>, where \<open>P\<close> is the
  largest positive weight and \<open>N\<close> the magnitude of the most negative one. Without
  negative weights it is PR\&R's own precondition \<open>(n + 1) P < 2^62\<close>.
\<close>

subsection \<open>Signed 64 bit integers\<close>

abbreviation "int64_assn \<equiv> sint_assn' TYPE(64)"
abbreviation "int64_array_assn \<equiv> array_assn int64_assn"

text \<open>Conversions between the two views of a 64 bit word. Both are the identity on
  the machine word; \<open>int_to_nat_op\<close> needs a non-negative argument.\<close>
definition int_to_nat_op :: "int \<Rightarrow> (nat, ecost) nrest" where "int_to_nat_op i = RETURNT (nat i)"
definition nat_to_int_op :: "nat \<Rightarrow> (int, ecost) nrest" where "nat_to_int_op x = RETURNT (int x)"

lemma int_to_nat_op_hnr[sepref_fr_rules]: "(\<lambda>x. return x, int_to_nat_op) \<in> [\<lambda>i. 0 \<le> i]\<^sub>a int64_assn\<^sup>k \<rightarrow> nat64_assn"
  unfolding int_to_nat_op_def
  apply sepref_to_hoare
  apply (simp add: sint_rel_def sint.rel_def snat_rel_def snat.rel_def in_br_conv)
  apply vcg'
  apply (auto simp: snat_def snat_invar_def word_msb_sint)
  done

lemma nat_to_int_op_hnr[sepref_fr_rules]: "(\<lambda>x. return x, nat_to_int_op) \<in> nat64_assn\<^sup>k \<rightarrow>\<^sub>a int64_assn"
  unfolding nat_to_int_op_def
  apply sepref_to_hoare
  apply (simp add: sint_rel_def sint.rel_def snat_rel_def snat.rel_def in_br_conv)
  apply vcg'
  apply (auto simp: snat_def snat_invar_def word_msb_sint)
  done

sepref_register int_to_nat_op nat_to_int_op

definition int_add_op :: "int \<Rightarrow> int \<Rightarrow> (int, ecost) nrest" where
  "int_add_op a b = doN { ASSERT (a + b \<in> sints 64); SPECc2 ''add'' (+) a b }"
definition int_sub_op :: "int \<Rightarrow> int \<Rightarrow> (int, ecost) nrest" where
  "int_sub_op a b = doN { ASSERT (a - b \<in> sints 64); SPECc2 ''sub'' (-) a b }"
definition int_less_op :: "int \<Rightarrow> int \<Rightarrow> (bool, ecost) nrest" where
  "int_less_op a b = SPECc2 ''icmp_slt'' (<) a b"

lemmas int_defs = int_add_op_def int_sub_op_def int_less_op_def int_to_nat_op_def nat_to_int_op_def

lemma sints64I: "-(2^62) \<le> (x::int) \<Longrightarrow> x \<le> 2^62 \<Longrightarrow> x \<in> sints 64"
  by (simp add: sints_num)

lemma sints64_wideI: "-9223372036854775808 \<le> (x::int) \<Longrightarrow> x < 9223372036854775808 \<Longrightarrow> x \<in> sints 64"
  by (simp add: sints_num)

text \<open>The floor below which Bellman-Ford reports a negative cycle.\<close>
abbreviation bellman_ford_floor :: int where "bellman_ford_floor \<equiv> -4611686018427387904"


subsection \<open>Abstract bounds\<close>

text \<open>The largest positive weight, and the magnitude of the most negative weight
  (0 if there is none).\<close>
definition max_positive_weight :: "int list \<Rightarrow> nat" where
  "max_positive_weight ws = Max (insert 0 ((\<lambda>x. nat x) ` set ws))"

definition max_negative_weight :: "int list \<Rightarrow> nat" where
  "max_negative_weight ws = Max (insert 0 ((\<lambda>x. nat (- x)) ` set ws))"

text \<open>Distances with natural-number weights, read as integers.\<close>
lemma delta_of_nat:
  fixes w1 :: "nat \<Rightarrow> nat \<Rightarrow> nat" and w2 :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes region_get: "prr_graph n E w1" and W: "\<And>x t. (x,t) \<in> E \<Longrightarrow> w2 x t = int (w1 x t)"
  shows "weighted_graph.delta n E w2 s v = map_option (\<lambda>d. (int (fst d), snd d)) (weighted_graph.delta n E w1 s v)"
proof -
  interpret G1: prr_graph n E w1 by (rule region_get)
  interpret G2: weighted_graph n E w2 .
  let ?f = "\<lambda>d::nat dist_pair. (int (fst d), snd d)"
  have fwd: "G2.has_walk s v (?f d)" if "G1.has_walk s v d" for v d
    using that
  proof (induction rule: G1.has_walk.induct)
    case refl then show ?case using G2.has_walk.refl[of s] by simp
  next
    case (step x d t)
    have "G2.has_walk s t (?f d \<oplus> G2.edge_dist_pair x t)" by (rule G2.has_walk.step[OF step.IH step.hyps(2)])
    moreover have "?f d \<oplus> G2.edge_dist_pair x t = ?f (d \<oplus> G1.edge_dist_pair x t)"
      using W[OF step.hyps(2)] by (simp add: G1.edge_dist_pair_def G2.edge_dist_pair_def dist_pair_add_def)
    ultimately show ?case by simp
  qed
  have bwd: "\<exists>d1. G1.has_walk s v d1 \<and> d = ?f d1" if "G2.has_walk s v d" for v d
    using that
  proof (induction rule: G2.has_walk.induct)
    case refl then show ?case using G1.has_walk.refl[of s] by (intro exI[of _ "(0,0)"]) simp
  next
    case (step x d t)
    then obtain d1 where d1: "G1.has_walk s x d1" "d = ?f d1" by blast
    have "G1.has_walk s t (d1 \<oplus> G1.edge_dist_pair x t)" by (rule G1.has_walk.step[OF d1(1) step.hyps(2)])
    moreover have "d \<oplus> G2.edge_dist_pair x t = ?f (d1 \<oplus> G1.edge_dist_pair x t)"
      using W[OF step.hyps(2)] d1(2) by (simp add: G1.edge_dist_pair_def G2.edge_dist_pair_def dist_pair_add_def)
    ultimately show ?case by blast
  qed
  have mono: "mono ?f" by (auto intro!: monoI simp: less_eq_prod_def less_prod_def)
  have ex: "(\<exists>d. G2.has_walk s v d) \<longleftrightarrow> (\<exists>d. G1.has_walk s v d)" using fwd bwd by blast
  let ?S1 = "{d. G1.has_walk s v d \<and> snd d \<le> n}" and ?S2 = "{d. G2.has_walk s v d \<and> snd d \<le> n}"
  have S: "?S2 = ?f ` ?S1"
  proof (intro equalityI subsetI)
    fix d assume "d \<in> ?S2"
    then obtain d1 where "G1.has_walk s v d1" "d = ?f d1" "snd d \<le> n" using bwd by blast
    then show "d \<in> ?f ` ?S1" by force
  next
    fix d assume "d \<in> ?f ` ?S1"
    then show "d \<in> ?S2" using fwd by force
  qed
  show ?thesis
  proof (cases "\<exists>d. G1.has_walk s v d")
    case False then show ?thesis using ex by (simp add: G1.delta_def G2.delta_def)
  next
    case True
    then obtain d where "G1.has_walk s v d" by blast
    then obtain d' where "G1.has_walk s v d'" "snd d' \<le> n" using G1.has_walk_short by blast
    then have ne: "?S1 \<noteq> {}" by blast
    have "Min ?S2 = ?f (Min ?S1)"
      unfolding S using mono_Min_commute[OF mono G1.finite_has_walk_short ne] by simp
    then show ?thesis using True ex by (simp add: G1.delta_def G2.delta_def)
  qed
qed


subsection \<open>The locale\<close>

locale apsp_csr =
  fixes n :: nat and off dst :: "nat list" and wt :: "int list"
  assumes off_len: "length off = Suc n"
    and off_0: "off ! 0 = 0"
    and off_mono: "\<And>x. x < n \<Longrightarrow> off ! x \<le> off ! Suc x"
    and off_n: "off ! n = length dst"
    and wt_len: "length wt = length dst"
    and dst_V: "\<And>j. j < length dst \<Longrightarrow> dst ! j < n"
    and csr_distinct: "distinct (csr_edges off dst)"
    and size_ok: "memory_size n (length dst) < 2^62"
    and weight_ok: "(n + 1) * (max_positive_weight wt + n * max_negative_weight wt) < 2^62"
begin

abbreviation "mm \<equiv> length dst"
abbreviation "ees \<equiv> csr_edges off dst"
abbreviation "ww \<equiv> csr_weight off dst wt"
abbreviation "WP \<equiv> max_positive_weight wt"
abbreviation "WN \<equiv> max_negative_weight wt"

text \<open>Every reweighted weight is at most \<open>WP + n WN\<close>.\<close>
abbreviation "WR \<equiv> WP + n * WN"

text \<open>The structural facts about the CSR form, from the PR\&R locale with zero weights.\<close>
sublocale Z: prr_csr n off dst "replicate (length dst) 0"
  by unfold_locales
    (use size_ok in \<open>simp_all add: off_len off_0 off_mono off_n dst_V csr_distinct max_weight_def set_replicate_conv_if\<close>)

sublocale J: johnson_algorithm n ees ww
  by unfold_locales (auto simp: csr_distinct dest: Z.es'_V)

lemma csr_weight_nth_gen:
  fixes ws :: "'a::zero list"
  assumes "j < mm" shows "csr_weight off dst ws (csr_source off j) (dst ! j) = ws ! j"
proof -
  have inset: "(csr_source off j, dst ! j) \<in> set ees" using assms by (auto simp: csr_edges_def)
  have "(LEAST i. i < mm \<and> ees ! i = (csr_source off j, dst ! j)) = j"
  proof (rule Least_equality)
    show "j < mm \<and> ees ! j = (csr_source off j, dst ! j)" using assms Z.es'_nth by simp
  next
    fix y assume "y < mm \<and> ees ! y = (csr_source off j, dst ! j)"
    then have "ees ! y = ees ! j" "y < mm" using Z.es'_nth assms by auto
    then show "j \<le> y" using nth_eq_iff_index_eq[OF csr_distinct] assms by simp
  qed
  then show ?thesis using inset by (simp add: csr_weight_def)
qed

lemma ww_nth: "j < mm \<Longrightarrow> ww (csr_source off j) (dst ! j) = wt ! j"
  by (rule csr_weight_nth_gen)

lemma ees_nth: "j < mm \<Longrightarrow> ees ! j = (csr_source off j, dst ! j)"
  by (rule Z.es'_nth)

lemma source_lt: "j < mm \<Longrightarrow> csr_source off j < n"
  using Z.source_props(1) by simp

lemma in_ees: "(x,t) \<in> set ees \<longleftrightarrow> (\<exists>j<mm. x = csr_source off j \<and> t = dst ! j)"
  by (auto simp: in_set_conv_nth ees_nth)

lemma WP_wt: "j < mm \<Longrightarrow> wt ! j \<le> int WP"
proof -
  assume j: "j < mm"
  have "nat (wt ! j) \<le> WP" unfolding max_positive_weight_def using j wt_len by (intro Max_ge) auto
  then show ?thesis by linarith
qed

lemma WN_wt: "j < mm \<Longrightarrow> - int WN \<le> wt ! j"
proof -
  assume j: "j < mm"
  have "nat (- (wt ! j)) \<le> WN" unfolding max_negative_weight_def using j wt_len by (intro Max_ge) auto
  then show ?thesis by linarith
qed

lemma WN_ww: "(x,t) \<in> set ees \<Longrightarrow> - int WN \<le> ww x t"
  using WN_wt ww_nth by (auto simp: in_ees)

text \<open>A walk with \<open>k\<close> edges has length at least \<open>-k WN\<close>.\<close>
lemma has_walk_lb: "J.has_walk u v d \<Longrightarrow> - (int (snd d) * int WN) \<le> fst d"
proof (induction rule: J.has_walk.induct)
  case refl then show ?case by simp
next
  case (step x d t)
  have "- int WN \<le> ww x t" using WN_ww[OF step.hyps(2)] .
  then show ?case using step.IH by (simp add: J.edge_dist_pair_def dist_pair_add_def algebra_simps)
qed

text \<open>Without a negative cycle, every walk is at least as long as one with at most
  \<open>n\<close> edges, so its length is at least \<open>-n WN\<close>.\<close>
lemma walk_lb:
  assumes N: "\<not> J.negative_cycle" and R: "J.has_walk u v d"
  shows "- (int n * int WN) \<le> fst d"
proof -
  obtain d' where d': "J.has_walk u v d'" "fst d' \<le> fst d" "snd d' \<le> n" using J.has_walk_short'[OF N R] by blast
  have "int (snd d') * int WN \<le> int n * int WN" using d'(3) by (intro mult_right_mono) auto
  then show ?thesis using has_walk_lb[OF d'(1)] d'(2) by linarith
qed

lemma bellman_ford_lb: assumes N: "\<not> J.negative_cycle" shows "- (int n * int WN) \<le> J.bellman_ford v"
proof -
  obtain u d where d: "J.has_walk u v d" "snd d \<le> n" "fst d \<le> J.bellman_ford v" using J.bellman_ford_lower[OF N] by blast
  then show ?thesis using walk_lb[OF N d(1)] by linarith
qed

lemma bellman_ford_ub: "J.bellman_ford v \<le> 0" by (rule J.bellman_ford_nonpos)

subsubsection \<open>Ranges of the machine values\<close>

lemma WR_lt: "WR < 2^62"
proof -
  have "(n + 1) * WR = WR + n * WR" by (simp add: algebra_simps)
  then show ?thesis using weight_ok by linarith
qed

lemma WR_int: "int WP + int n * int WN < 4611686018427387904"
proof -
  have "int WR < int (2^62)" using WR_lt by (simp only: of_nat_less_iff)
  then show ?thesis by simp
qed

lemma WN_le: "0 < n \<Longrightarrow> int WN \<le> int n * int WN"
proof -
  assume "0 < n"
  then have "1 * int WN \<le> int n * int WN" by (intro mult_right_mono) auto
  then show ?thesis by simp
qed

lemma WR_bound: "(n + 1) * WR < 2^62" using weight_ok .

subsubsection \<open>Bellman-Ford with early exits\<close>

definition bellman_ford_partial :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "bellman_ford_partial r j = fold J.bellman_ford_relax (take j ees) ((J.bellman_ford_round ^^ r) (\<lambda>_. 0))"

lemma bellman_ford_partial_0: "bellman_ford_partial r 0 = (J.bellman_ford_round ^^ r) (\<lambda>_. 0)"
  by (simp add: bellman_ford_partial_def)

lemma bellman_ford_partial_m: "bellman_ford_partial r mm = (J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0)"
  using J.bellman_ford_round_def[of "(J.bellman_ford_round ^^ r) (\<lambda>_. 0)"] by (simp add: bellman_ford_partial_def)

lemma bellman_ford_partial_Suc: "j < mm \<Longrightarrow> bellman_ford_partial r (Suc j) = J.bellman_ford_relax (csr_source off j, dst ! j) (bellman_ford_partial r j)"
  by (simp add: bellman_ford_partial_def take_Suc_conv_app_nth ees_nth)

lemma bellman_ford_rounds: "J.bellman_ford = (J.bellman_ford_round ^^ n) (\<lambda>_. 0)"
  by (simp add: J.bellman_ford_def)

text \<open>Every value during Bellman-Ford is the length of a walk.\<close>
lemma bellman_ford_partial_walk: "\<exists>u k. J.has_walk u v (bellman_ford_partial r j v, k)"
proof -
  have "J.bellman_ford_sound (bellman_ford_partial r j)"
    unfolding bellman_ford_partial_def
    by (rule J.bellman_ford_sound_fold[OF _ J.bellman_ford_sound_rounds]) (rule set_take_subset)
  then show ?thesis unfolding J.bellman_ford_sound_def by blast
qed

text \<open>A relaxation below the floor proves a negative cycle.\<close>
lemma floor_negative_cycle:
  assumes j: "j < mm" and lt: "bellman_ford_partial r j (csr_source off j) + wt ! j < bellman_ford_floor"
  shows "J.negative_cycle"
proof (rule ccontr)
  assume N: "\<not> J.negative_cycle"
  let ?x = "csr_source off j" and ?t = "dst ! j"
  obtain u k where w: "J.has_walk u ?x (bellman_ford_partial r j ?x, k)" using bellman_ford_partial_walk by blast
  have e: "(?x, ?t) \<in> set ees" using in_ees j by blast
  have "J.has_walk u ?t ((bellman_ford_partial r j ?x, k) \<oplus> J.edge_dist_pair ?x ?t)" by (rule J.has_walk.step[OF w e])
  then have "- (int n * int WN) \<le> fst ((bellman_ford_partial r j ?x, k) \<oplus> J.edge_dist_pair ?x ?t)" by (rule walk_lb[OF N])
  then have "- (int n * int WN) \<le> bellman_ford_partial r j ?x + wt ! j"
    using ww_nth[OF j] by (simp add: J.edge_dist_pair_def dist_pair_add_def)
  moreover have "0 \<le> int WP" by simp
  ultimately show False using lt WR_int by linarith
qed

text \<open>A pass that changes nothing reaches a fixpoint.\<close>
lemma rounds_fixpoint:
  assumes F: "(J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0) = (J.bellman_ford_round ^^ r) (\<lambda>_. 0)" and k: "r \<le> k"
  shows "(J.bellman_ford_round ^^ k) (\<lambda>_. 0) = (J.bellman_ford_round ^^ r) (\<lambda>_. 0)"
  using k
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "r = Suc k")
    case False
    then have "r \<le> k" using Suc.prems by simp
    then have "(J.bellman_ford_round ^^ Suc k) (\<lambda>_. 0) = J.bellman_ford_round ((J.bellman_ford_round ^^ r) (\<lambda>_. 0))"
      using Suc.IH by simp
    also have "\<dots> = (J.bellman_ford_round ^^ r) (\<lambda>_. 0)" using F by simp
    finally show ?thesis .
  qed simp
qed

text \<open>A potential stored in a list: \<open>n\<close> values in \<open>[-2^62, 0]\<close>.\<close>
definition bounded_potential :: "int list \<Rightarrow> bool" where
  "bounded_potential h \<longleftrightarrow> length h = n \<and> (\<forall>v<n. bellman_ford_floor \<le> h ! v \<and> h ! v \<le> 0)"

lemma candidate_ovf:
  assumes B: "bounded_potential h" and x: "x < n" and j: "j < mm"
  shows "h ! x + wt ! j \<in> sints 64"
proof -
  have b: "bellman_ford_floor \<le> h ! x" "h ! x \<le> 0" using B x by (auto simp: bounded_potential_def)
  have "int WN \<le> int n * int WN" using WN_le x by simp
  then show ?thesis using b WP_wt[OF j] WN_wt[OF j] WR_int by (intro sints64_wideI) linarith+
qed

subsubsection \<open>Lists representing potentials\<close>

definition list_represents :: "int list \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> bool" where
  "list_represents h f \<longleftrightarrow> length h = n \<and> (\<forall>v<n. h ! v = f v)"

lemma list_represents_nth: "list_represents h f \<Longrightarrow> v < n \<Longrightarrow> h ! v = f v"
  and list_represents_len: "list_represents h f \<Longrightarrow> length h = n"
  by (simp_all add: list_represents_def)

lemma relax_T:
  assumes "list_represents h f" "j < mm" "f (csr_source off j) + wt ! j < f (dst ! j)"
  shows "list_represents (h[dst ! j := f (csr_source off j) + wt ! j]) (J.bellman_ford_relax (csr_source off j, dst ! j) f)"
  using assms dst_V[OF assms(2)] ww_nth[OF assms(2)]
  by (auto simp: list_represents_def J.bellman_ford_relax_def nth_list_update)

lemma bellman_ford_ok_matrix_index: "J.bellman_ford_ok g \<longleftrightarrow> (\<forall>i<mm. g (dst ! i) \<le> g (csr_source off i) + wt ! i)"
proof
  assume A: "J.bellman_ford_ok g"
  show "\<forall>i<mm. g (dst ! i) \<le> g (csr_source off i) + wt ! i"
  proof (intro allI impI)
    fix i assume i: "i < mm"
    have "ees ! i \<in> set ees" using i by simp
    then show "g (dst ! i) \<le> g (csr_source off i) + wt ! i"
      using A ees_nth[OF i] ww_nth[OF i] unfolding J.bellman_ford_ok_def by fastforce
  qed
qed (auto simp: J.bellman_ford_ok_def in_set_conv_nth ees_nth ww_nth)

end


subsection \<open>Programs\<close>

text \<open>The source vertex of every edge, from the CSR offsets.\<close>
definition source_in :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "source_in x st = (case st of (j, sA) \<Rightarrow> doN {
     sA \<leftarrow> mop_array_upd sA j x;
     j \<leftarrow> add_op j 1;
     RETURNT (j, sA) })"

definition source_out :: "nat list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "source_out offA st = (case st of (x, sA) \<Rightarrow> doN {
     b \<leftarrow> mop_array_nth offA x;
     x1 \<leftarrow> add_op x 1;
     e \<leftarrow> mop_array_nth offA x1;
     (j, sA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, sA). less_op j e) (source_in x) (b, sA);
     RETURNT (x1, sA) })"

definition source_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "source_prog n m offA = doN {
     sA \<leftarrow> mop_array_new nat64_assn 0 m;
     (x, sA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, sA). less_op x n) (source_out offA) (0, sA);
     RETURNT sA }"

text \<open>Bellman-Ford: up to \<open>n\<close> passes, each relaxing all edges in CSR order. The state of
  a pass is the edge index, the potential, whether the pass changed it, and whether a
  value fell below the floor (then the potential is left alone and the graph has a
  negative cycle).\<close>
definition bellman_ford_body :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> int list \<times> bool \<times> bool
    \<Rightarrow> (nat \<times> int list \<times> bool \<times> bool, ecost) nrest" where
  "bellman_ford_body sA dA wA st = (case st of (j, h, changed, below) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth sA j;
     t \<leftarrow> mop_array_nth dA j;
     wv \<leftarrow> mop_array_nth wA j;
     hx \<leftarrow> mop_array_nth h x;
     ht \<leftarrow> mop_array_nth h t;
     nv \<leftarrow> int_add_op hx wv;
     b \<leftarrow> int_less_op nv ht;
     j \<leftarrow> add_op j 1;
     MIf b (doN {
       c \<leftarrow> int_less_op nv (-4611686018427387904);
       MIf c (RETURNT (j, h, changed, True)) (doN {
         h \<leftarrow> mop_array_upd h t nv;
         RETURNT (j, h, True, below) }) })
     (RETURNT (j, h, changed, below)) })"

text \<open>The next pass: \<open>r + 1\<close> after a pass that changed something, otherwise \<open>n\<close> (stop).\<close>
definition next_round :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat" where
  "next_round n r changed below = (if changed \<and> \<not> below then Suc r else n)"

definition next_round_op :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> (nat, ecost) nrest" where
  "next_round_op n r changed below = doN {
     r1 \<leftarrow> add_op r 1;
     MIf below (RETURNT n) (MIf changed (RETURNT r1) (RETURNT n)) }"

definition bellman_ford_pass :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> int list \<times> bool
    \<Rightarrow> (nat \<times> int list \<times> bool, ecost) nrest" where
  "bellman_ford_pass n m sA dA wA st = (case st of (r, h, below) \<Rightarrow> doN {
     (j, h, changed, below) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, h, changed, below). less_op j m)
        (bellman_ford_body sA dA wA) (0, h, False, below);
     r \<leftarrow> next_round_op n r changed below;
     RETURNT (r, h, below) })"

definition bellman_ford_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list \<times> bool, ecost) nrest" where
  "bellman_ford_prog n m sA dA wA = doN {
     h \<leftarrow> mop_array_new int64_assn 0 n;
     (r, h, below) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(r, h, below). less_op r n) (bellman_ford_pass n m sA dA wA) (0, h, False);
     RETURNT (h, below) }"

text \<open>Checking the potential: \<open>True\<close> iff no edge can be relaxed any more.\<close>
definition check_body :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<times> bool \<Rightarrow> (nat \<times> bool, ecost) nrest" where
  "check_body sA dA wA h st = (case st of (j, ok) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth sA j;
     t \<leftarrow> mop_array_nth dA j;
     wv \<leftarrow> mop_array_nth wA j;
     hx \<leftarrow> mop_array_nth h x;
     ht \<leftarrow> mop_array_nth h t;
     nv \<leftarrow> int_add_op hx wv;
     b \<leftarrow> int_less_op nv ht;
     ok \<leftarrow> MIf b (RETURNT False) (RETURNT ok);
     j \<leftarrow> add_op j 1;
     RETURNT (j, ok) })"

definition check_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (bool, ecost) nrest" where
  "check_prog m sA dA wA h = doN {
     (j, ok) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, ok). less_op j m) (check_body sA dA wA h) (0, True);
     RETURNT ok }"

text \<open>Whether the potential is feasible: never after a value fell below the floor.\<close>
definition potential_check :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> (bool, ecost) nrest" where
  "potential_check m sA dA wA h below = MIf below (RETURNT False) (check_prog m sA dA wA h)"

text \<open>Reweighting: \<open>w x t + h x - h t\<close>, a natural number for a feasible potential.\<close>
definition reweight_body :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "reweight_body sA dA wA h st = (case st of (j, wl) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth sA j;
     t \<leftarrow> mop_array_nth dA j;
     wv \<leftarrow> mop_array_nth wA j;
     hx \<leftarrow> mop_array_nth h x;
     ht \<leftarrow> mop_array_nth h t;
     a \<leftarrow> int_add_op wv hx;
     c \<leftarrow> int_sub_op a ht;
     ASSERT (0 \<le> c);
     c \<leftarrow> int_to_nat_op c;
     wl \<leftarrow> mop_array_upd wl j c;
     j \<leftarrow> add_op j 1;
     RETURNT (j, wl) })"

definition reweight_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (nat list, ecost) nrest" where
  "reweight_prog m sA dA wA h = doN {
     wl \<leftarrow> mop_array_new nat64_assn 0 m;
     (j, wl) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, wl). less_op j m) (reweight_body sA dA wA h) (0, wl);
     RETURNT wl }"

sepref_register source_in source_out source_prog bellman_ford_body next_round_op bellman_ford_pass bellman_ford_prog check_body check_prog potential_check reweight_body reweight_prog

sepref_def source_in_impl is "uncurry source_in" :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding source_in_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def source_out_impl is "uncurry source_out" :: "nat64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding source_out_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def source_impl is "uncurry2 source_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding source_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bellman_ford_body_impl is "uncurry3 bellman_ford_body"
  :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a int64_array_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding bellman_ford_body_def arith_defs int_add_op_def int_less_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

sepref_def next_round_impl is "uncurry3 next_round_op" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding next_round_op_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bellman_ford_pass_impl is "uncurry5 bellman_ford_pass"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a int64_array_assn \<times>\<^sub>a bool1_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn \<times>\<^sub>a bool1_assn"
  unfolding bellman_ford_pass_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bellman_ford_impl is "uncurry4 bellman_ford_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a int64_array_assn \<times>\<^sub>a bool1_assn"
  unfolding bellman_ford_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

sepref_def check_body_impl is "uncurry4 check_body" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a bool1_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a bool1_assn"
  unfolding check_body_def arith_defs int_add_op_def int_less_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def check_impl is "uncurry4 check_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding check_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def potential_check_impl is "uncurry5 potential_check"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding potential_check_def by sepref

sepref_def reweight_body_impl is "uncurry4 reweight_body" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding reweight_body_def arith_defs int_add_op_def int_sub_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

sepref_def reweight_impl is "uncurry4 reweight_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding reweight_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref


subsection \<open>Specifications of the phases\<close>

context apsp_csr
begin

lemma less_op_spec': "less_op a b \<le> SPEC (\<lambda>r. r = (a < b)) (\<lambda>_. each_operation (Suc 0))"
  using less_op_spec by simp

lemma mm_le_memory_size: "mm < memory_size n mm" using Z.memory_size_eq by simp
lemma mm_lt: "mm < word_bound" using mm_le_memory_size Z.memory_size_lt by linarith
lemma n_lt': "n + 1 < word_bound" using Z.memory_size_eq Z.memory_size_lt by linarith
lemma nn_lt': "1 + 2 * (n * n) < word_bound" using Z.memory_size_eq Z.memory_size_lt by linarith

subsubsection \<open>Source vertices\<close>

definition sources_invariant :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "sources_invariant k sA \<longleftrightarrow> length sA = mm \<and> (\<forall>i<k. sA ! i = csr_source off i)"

lemma source_in_spec:
  assumes "j < length sA" "j + 1 < word_bound"
  shows "source_in x (j, sA) \<le> SPEC (\<lambda>(j', sA'). j' = Suc j \<and> sA' = sA[j := x]) (\<lambda>_. each_operation 5)"
  unfolding source_in_def SPEC_def arith_defs
  apply (spec_vcg rules: upd_rule)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: )?\<close>)
  done

lemma source_in_loop:
  assumes x: "x < n" and b: "b = off ! x" and e: "e = off ! Suc x" and S: "sources_invariant b sA"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, sA). less_op j e) (source_in x) (b, sA)
    \<le> SPEC (\<lambda>(j, sA'). sources_invariant (off ! Suc x) sA') (\<lambda>_. each_operation (8 * (off ! Suc x - off ! x) + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(j, sA). off ! x \<le> j \<and> j \<le> off ! Suc x \<and> sources_invariant j sA"
        and E = "\<lambda>(j, sA). 8 * (off ! Suc x - j)" and B = "\<lambda>(j, sA). j < off ! Suc x" and cb = 1
        and cf = "\<lambda>_ _. 5"]])
  subgoal using x b S off_mono by auto
  subgoal for st using e by (cases st) (simp add: less_op_spec less_op_spec')
  subgoal premises P for st
  proof -
    obtain j s where st: "st = (j, s)" by (cases st)
    have I: "off ! x \<le> j" "sources_invariant j s" "j < off ! Suc x" using P st by auto
    have jm: "j < mm" using I(3) Z.off_le_m[of "Suc x"] x by simp
    have c: "csr_source off j = x" using Z.source_eqI[OF x I(1,3)] .
    have up: "sources_invariant (Suc j) (s[j := x])"
      using I(2) jm c by (auto simp: sources_invariant_def nth_list_update less_Suc_eq)
    have l: "j < length s" using I(2) jm by (simp add: sources_invariant_def)
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF source_in_spec[OF l]])
      using jm mm_lt up I by auto
  qed
  subgoal for st using b by (cases st) (auto intro!: each_operation_mono)
  done

lemma source_out_spec:
  assumes "x < n" "sources_invariant (off ! x) sA"
  shows "source_out off (x, sA) \<le> SPEC (\<lambda>(x', sA'). x' = Suc x \<and> sources_invariant (off ! Suc x) sA')
    (\<lambda>_. each_operation (8 * (off ! Suc x - off ! x) + 10))"
proof -
  have a: "x + 1 < length off" "x < length off" using assms off_len by simp_all
  have b: "x + 1 < word_bound" using assms n_lt' by simp
  show ?thesis
    unfolding source_out_def SPEC_def
    apply (spec_vcg rules: nth_rule gwp_SPEC_final[OF source_in_loop] gwp_SPEC_final[OF add_op_spec] gwp_case_prod)
    using assms a b apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma source_prog_spec: "source_prog n mm off \<le> SPEC (\<lambda>sA. sources_invariant mm sA) (\<lambda>_. each_operation (13 * n + 9 * mm + 8))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, sA). less_op x n) (source_out off) (0, sA0)
    \<le> SPEC (\<lambda>(x, sA). sources_invariant mm sA) (\<lambda>_. each_operation (13 * n + 8 * mm + 3))"
    if "sA0 = replicate mm 0" for sA0
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(x, sA). x \<le> n \<and> sources_invariant (off ! x) sA"
          and E = "\<lambda>(x, sA). 13 * (n - x) + 8 * (mm - off ! x)" and B = "\<lambda>(x, sA). x < n" and cb = 1
          and cf = "\<lambda>s _. 8 * (off ! Suc (fst s) - off ! fst s) + 10"]])
    subgoal using that off_0 by (simp add: sources_invariant_def)
    subgoal for st by (cases st) (simp add: less_op_spec less_op_spec')
    subgoal premises P for st
    proof -
      obtain x s where st: "st = (x, s)" by (cases st)
      have I: "x < n" "sources_invariant (off ! x) s" using P st by auto
      have o: "off ! x \<le> off ! Suc x" "off ! Suc x \<le> mm" using off_mono[OF I(1)] Z.off_le_m[of "Suc x"] I(1)
        by simp_all
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF source_out_spec[OF I]])
        using I o by auto
    qed
    subgoal for st using off_n by (cases st) (auto intro!: each_operation_mono)
    done
  show ?thesis
    unfolding source_prog_def SPEC_def
    apply (spec_vcg rules: new_rule gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

subsubsection \<open>Bellman-Ford\<close>

definition bellman_ford_step :: "nat list \<Rightarrow> int list \<times> bool \<times> bool \<Rightarrow> nat \<Rightarrow> int list \<times> bool \<times> bool" where
  "bellman_ford_step sA st j = (case st of (h, changed, below) \<Rightarrow>
     if h ! (sA ! j) + wt ! j < h ! (dst ! j) then
       (if h ! (sA ! j) + wt ! j < bellman_ford_floor then (h, changed, True)
        else (h[dst ! j := h ! (sA ! j) + wt ! j], True, below))
     else (h, changed, below))"

lemma bellman_ford_body_spec:
  assumes "j < mm" "sA ! j < length h" "dst ! j < length h" "j < length sA"
    "h ! (sA ! j) + wt ! j \<in> sints 64"
  shows "bellman_ford_body sA dst wt (j, h, changed, below) \<le> SPEC (\<lambda>(j', h', changed', below'). j' = Suc j \<and>
      (h', changed', below') = bellman_ford_step sA (h, changed, below) j) (\<lambda>_. each_operation 24)"
proof -
  have b: "j + 1 < word_bound" using assms mm_lt by simp
  show ?thesis
    unfolding bellman_ford_body_def SPEC_def arith_defs int_add_op_def int_less_op_def
    apply (spec_vcg rules: nth_rule upd_rule)
    using assms b wt_len apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: bellman_ford_step_def)?\<close>)
    done
qed

text \<open>The invariant of a pass after \<open>j\<close> edges: the potential stays bounded; a value below
  the floor proves a negative cycle; otherwise the potential is that of Bellman-Ford,
  and it has not changed in this pass unless \<open>changed\<close> is set.\<close>
definition pass_invariant :: "nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "pass_invariant r j h changed below \<longleftrightarrow> bounded_potential h \<and> (below \<longrightarrow> J.negative_cycle) \<and>
     (\<not> below \<longrightarrow> list_represents h (bellman_ford_partial r j) \<and>
        (\<not> changed \<longrightarrow> bellman_ford_partial r j = bellman_ford_partial r 0))"

lemma bellman_ford_step_invariant:
  assumes I: "pass_invariant r j h changed below" and j: "j < mm" and sj: "sA ! j = csr_source off j"
    and R: "(h', changed', below') = bellman_ford_step sA (h, changed, below) j"
  shows "pass_invariant r (Suc j) h' changed' below'"
proof -
  let ?x = "csr_source off j" and ?t = "dst ! j"
  let ?f = "bellman_ford_partial r j"
  let ?v = "h ! ?x + wt ! j"
  have x: "?x < n" "?t < n" using source_lt dst_V j by auto
  have B: "bounded_potential h" "below \<longrightarrow> J.negative_cycle" using I by (simp_all add: pass_invariant_def)
  have hl: "length h = n" using B(1) by (simp add: bounded_potential_def)
  have Rep: "\<not> below \<Longrightarrow> list_represents h ?f" "\<not> below \<Longrightarrow> \<not> changed \<Longrightarrow> ?f = bellman_ford_partial r 0"
    using I by (simp_all add: pass_invariant_def)
  have fx: "\<not> below \<Longrightarrow> h ! ?x = ?f ?x" "\<not> below \<Longrightarrow> h ! ?t = ?f ?t" using list_represents_nth[OF Rep(1)] x by auto
  have suc: "bellman_ford_partial r (Suc j) = J.bellman_ford_relax (?x, ?t) ?f" by (rule bellman_ford_partial_Suc[OF j])
  consider (keep) "\<not> ?v < h ! ?t" | (below) "?v < h ! ?t" "?v < bellman_ford_floor"
    | (update) "?v < h ! ?t" "\<not> ?v < bellman_ford_floor" by blast
  then show ?thesis
  proof cases
    case keep
    then have e: "h' = h" "changed' = changed" "below' = below" using R sj by (auto simp: bellman_ford_step_def)
    have "\<not> below \<Longrightarrow> bellman_ford_partial r (Suc j) = ?f"
      using keep fx ww_nth[OF j] unfolding suc by (auto simp: J.bellman_ford_relax_def)
    then show ?thesis using I unfolding e pass_invariant_def by auto
  next
    case below
    then have e: "h' = h" "changed' = changed" "below' = True" using R sj by (auto simp: bellman_ford_step_def)
    have "J.negative_cycle"
    proof (cases below)
      case False
      then show ?thesis using floor_negative_cycle[OF j, of r] below(2) fx(1) by simp
    qed (use B in simp)
    then show ?thesis using B(1) unfolding e pass_invariant_def by simp
  next
    case update
    then have e: "h' = h[?t := ?v]" "changed' = True" "below' = below" using R sj by (auto simp: bellman_ford_step_def)
    have bt: "h ! ?t \<le> 0" using B(1) x by (simp add: bounded_potential_def)
    have bp: "bounded_potential (h[?t := ?v])"
      using B(1) update bt x by (auto simp: bounded_potential_def nth_list_update)
    have "list_represents (h[?t := ?v]) (bellman_ford_partial r (Suc j))" if nb: "\<not> below"
    proof -
      have "?f ?x + wt ! j < ?f ?t" using update(1) fx[OF nb] by simp
      from relax_T[OF Rep(1)[OF nb] j this] show ?thesis unfolding suc using fx[OF nb] by simp
    qed
    then show ?thesis using B bp unfolding e pass_invariant_def by simp
  qed
qed

lemma bellman_ford_pass_loop:
  assumes S: "sources_invariant mm sA" and I0: "pass_invariant r 0 h0 False below0" and z: "z = 0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, h, changed, below). less_op j mm) (bellman_ford_body sA dst wt) (z, h0, False, below0)
    \<le> SPEC (\<lambda>(j, h, changed, below). pass_invariant r mm h changed below) (\<lambda>_. each_operation (27 * mm + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(j, h, changed, below). j \<le> mm \<and> pass_invariant r j h changed below"
        and E = "\<lambda>(j, h, changed, below). 27 * (mm - j)" and B = "\<lambda>(j, h, changed, below). j < mm" and cb = 1
        and cf = "\<lambda>_ _. 24"]])
  subgoal using I0 z by simp
  subgoal for st by (cases st) (simp add: less_op_spec less_op_spec')
  subgoal premises P for st
  proof -
    obtain j h changed below where st: "st = (j, h, changed, below)" by (cases st)
    have I: "j < mm" "pass_invariant r j h changed below" using P st by auto
    have sj: "sA ! j = csr_source off j" "j < length sA" using S I(1) by (auto simp: sources_invariant_def)
    have x: "csr_source off j < n" "dst ! j < n" using source_lt dst_V I(1) by auto
    have B: "bounded_potential h" using I(2) by (simp add: pass_invariant_def)
    have len: "length h = n" using B by (simp add: bounded_potential_def)
    have ov: "h ! (sA ! j) + wt ! j \<in> sints 64" using candidate_ovf[OF B x(1) I(1)] sj by simp
    note step = bellman_ford_step_invariant[OF I(2,1) sj(1)]
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF bellman_ford_body_spec[OF I(1) _ _ sj(2) ov]])
      using x len sj apply simp_all
      using step I(1) by auto
  qed
  subgoal for st using z by (cases st) (auto intro!: each_operation_mono)
  done

lemma next_round_op_spec:
  assumes "r + 1 < word_bound"
  shows "next_round_op n r changed below \<le> SPEC (\<lambda>r'. r' = next_round n r changed below) (\<lambda>_. each_operation 5)"
  unfolding next_round_op_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF add_op_spec])
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: next_round_def)?\<close>)
  done

text \<open>The invariant between passes.\<close>
definition rounds_invariant :: "nat \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> bool" where
  "rounds_invariant r h below \<longleftrightarrow> r \<le> n \<and> bounded_potential h \<and> (below \<longrightarrow> J.negative_cycle) \<and>
     (\<not> below \<longrightarrow> list_represents h ((J.bellman_ford_round ^^ r) (\<lambda>_. 0)))"

lemma pass_result_lt: "r < n \<Longrightarrow> r < next_round n r changed below"
  by (simp add: next_round_def)

lemma pass_result:
  assumes r: "r < n" and P: "pass_invariant r mm h changed below"
  shows "rounds_invariant (next_round n r changed below) h below"
proof -
  have B: "bounded_potential h" "below \<longrightarrow> J.negative_cycle" using P by (simp_all add: pass_invariant_def)
  have R: "\<not> below \<Longrightarrow> list_represents h ((J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0))"
    using P by (simp add: pass_invariant_def bellman_ford_partial_m)
  have F: "\<not> below \<Longrightarrow> \<not> changed \<Longrightarrow> list_represents h ((J.bellman_ford_round ^^ n) (\<lambda>_. 0))"
  proof -
    assume nb: "\<not> below" and nc: "\<not> changed"
    have "(J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0) = (J.bellman_ford_round ^^ r) (\<lambda>_. 0)"
      using P nb nc by (simp add: pass_invariant_def bellman_ford_partial_m bellman_ford_partial_0)
    from rounds_fixpoint[OF this, of n] r have "(J.bellman_ford_round ^^ n) (\<lambda>_. 0) = (J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0)"
      using \<open>(J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0) = (J.bellman_ford_round ^^ r) (\<lambda>_. 0)\<close> by simp
    then show ?thesis using R[OF nb] by simp
  qed
  show ?thesis using r B R F by (auto simp: next_round_def rounds_invariant_def)
qed

lemma bellman_ford_pass_spec:
  assumes r: "r < n" and S: "sources_invariant mm sA" and I: "rounds_invariant r h below"
  shows "bellman_ford_pass n mm sA dst wt (r, h, below) \<le> SPEC (\<lambda>(r', h', below'). rounds_invariant r' h' below' \<and> r < r')
    (\<lambda>_. each_operation (27 * mm + 8))"
proof -
  have I0: "pass_invariant r 0 h False below"
    using I by (auto simp: rounds_invariant_def pass_invariant_def bellman_ford_partial_0)
  have b: "r + 1 < word_bound" using r n_lt' by simp
  show ?thesis
    unfolding bellman_ford_pass_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF bellman_ford_pass_loop[OF S]] gwp_SPEC_final[OF next_round_op_spec] gwp_case_prod)
    using b I0 apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: pass_result[OF r] pass_result_lt[OF r])?\<close>)
    done
qed

lemma bellman_ford_prog_spec:
  assumes "sources_invariant mm sA"
  shows "bellman_ford_prog n mm sA dst wt \<le> SPEC (\<lambda>(h, below). bounded_potential h \<and> (below \<longrightarrow> J.negative_cycle) \<and>
      (\<not> below \<longrightarrow> list_represents h J.bellman_ford)) (\<lambda>_. each_operation ((27 * mm + 12) * n + 8))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(r, h, below). less_op r n) (bellman_ford_pass n mm sA dst wt) (0, h0, False)
    \<le> SPEC (\<lambda>(r, h, below). bounded_potential h \<and> (below \<longrightarrow> J.negative_cycle) \<and> (\<not> below \<longrightarrow> list_represents h J.bellman_ford))
       (\<lambda>_. each_operation ((27 * mm + 11) * n + 3))"
    if "h0 = replicate n 0" for h0
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(r, h, below). rounds_invariant r h below"
          and E = "\<lambda>(r, h, below). (27 * mm + 11) * (n - r)" and B = "\<lambda>(r, h, below). r < n" and cb = 1
          and cf = "\<lambda>_ _. 27 * mm + 8"]])
    subgoal using that by (simp add: rounds_invariant_def bounded_potential_def list_represents_def)
    subgoal for st by (cases st) (simp add: less_op_spec less_op_spec')
    subgoal premises P for st
    proof -
      obtain r h below where st: "st = (r, h, below)" by (cases st)
      have I: "r < n" "rounds_invariant r h below" using P st by auto
      have post: "rounds_invariant r' h' below' \<and> 27 * mm + 8 + 1 + 2 + (27 * mm + 11) * (n - r') \<le> (27 * mm + 11) * (n - r)"
        if "rounds_invariant r' h' below'" "r < r'" for r' h' below'
      proof -
        have "r' \<le> n" using that(1) by (simp add: rounds_invariant_def)
        then have "n - r' + 1 \<le> n - r" using that(2) by linarith
        then have "(27 * mm + 11) * (n - r' + 1) \<le> (27 * mm + 11) * (n - r)" by (rule mult_le_mono2)
        then show ?thesis using that(1) by (simp add: algebra_simps)
      qed
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF bellman_ford_pass_spec[OF I(1) assms I(2)]])
        subgoal premises Q for x
        proof -
          obtain r' h' below' where x: "x = (r', h', below')" by (cases x)
          have "rounds_invariant r' h' below'" "r < r'" using Q x by auto
          from post[OF this] show ?thesis using x by simp
        qed
        done
    qed
    subgoal for st by (cases st) (auto simp: rounds_invariant_def bellman_ford_rounds intro!: each_operation_mono)
    done
  show ?thesis
    unfolding bellman_ford_prog_def SPEC_def
    apply (spec_vcg rules: new_rule gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: algebra_simps)?\<close>)
    done
qed

subsubsection \<open>The check\<close>

lemma check_body_spec:
  assumes "j < mm" "sA ! j < length h" "dst ! j < length h" "j < length sA"
    "h ! (sA ! j) + wt ! j \<in> sints 64"
  shows "check_body sA dst wt h (j, ok) \<le> SPEC (\<lambda>(j', ok'). j' = Suc j \<and>
      ok' = (ok \<and> \<not> h ! (sA ! j) + wt ! j < h ! (dst ! j))) (\<lambda>_. each_operation 16)"
proof -
  have b: "j + 1 < word_bound" using assms mm_lt by simp
  show ?thesis
    unfolding check_body_def SPEC_def arith_defs int_add_op_def int_less_op_def
    apply (spec_vcg rules: nth_rule)
    using assms b wt_len apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma check_prog_spec:
  assumes S: "sources_invariant mm sA" and h: "list_represents h J.bellman_ford" and B: "bounded_potential h"
  shows "check_prog mm sA dst wt h \<le> SPEC (\<lambda>ok. ok \<longleftrightarrow> \<not> J.negative_cycle) (\<lambda>_. each_operation (19 * mm + 3))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, ok). less_op j mm) (check_body sA dst wt h) (0, True)
    \<le> SPEC (\<lambda>(j, ok). ok \<longleftrightarrow> \<not> J.negative_cycle) (\<lambda>_. each_operation (19 * mm + 3))"
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(j, ok). j \<le> mm \<and> (ok \<longleftrightarrow> (\<forall>i<j. J.bellman_ford (dst ! i) \<le> J.bellman_ford (csr_source off i) + wt ! i))"
          and E = "\<lambda>(j, ok). 19 * (mm - j)" and B = "\<lambda>(j, ok). j < mm" and cb = 1
          and cf = "\<lambda>_ _. 16"]])
    subgoal by simp
    subgoal for st by (cases st) (simp add: less_op_spec less_op_spec')
    subgoal premises P for st
    proof -
      obtain j ok where st: "st = (j, ok)" by (cases st)
      have I: "j < mm" "ok \<longleftrightarrow> (\<forall>i<j. J.bellman_ford (dst ! i) \<le> J.bellman_ford (csr_source off i) + wt ! i)"
        using P st by auto
      have sj: "sA ! j = csr_source off j" "j < length sA" using S I(1) by (auto simp: sources_invariant_def)
      have x: "csr_source off j < n" "dst ! j < n" using source_lt dst_V I(1) by auto
      have len: "length h = n" using h by (simp add: list_represents_def)
      have hv: "h ! (sA ! j) = J.bellman_ford (csr_source off j)" "h ! (dst ! j) = J.bellman_ford (dst ! j)"
        using list_represents_nth[OF h] x sj by auto
      have ov: "h ! (sA ! j) + wt ! j \<in> sints 64" using candidate_ovf[OF B x(1) I(1)] sj by simp
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF check_body_spec[OF I(1) _ _ sj(2) ov]])
        using x len sj apply simp_all
        using I hv by (auto simp: less_Suc_eq not_less)
    qed
    subgoal premises P for st
    proof -
      obtain j ok where st: "st = (j, ok)" by (cases st)
      have K: "(\<forall>i<mm. J.bellman_ford (dst ! i) \<le> J.bellman_ford (csr_source off i) + wt ! i) \<longleftrightarrow> \<not> J.negative_cycle"
        using bellman_ford_ok_matrix_index J.bellman_ford_ok_iff by blast
      have "j = mm" "ok \<longleftrightarrow> (\<forall>i<mm. J.bellman_ford (dst ! i) \<le> J.bellman_ford (csr_source off i) + wt ! i)"
        using P st by auto
      then show ?thesis using K st by (auto intro!: each_operation_mono)
    qed
    done
  show ?thesis
    unfolding check_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma potential_check_spec:
  assumes S: "sources_invariant mm sA" and B: "bounded_potential h" and NB: "below \<longrightarrow> J.negative_cycle"
    and R: "\<not> below \<longrightarrow> list_represents h J.bellman_ford"
  shows "potential_check mm sA dst wt h below \<le> SPEC (\<lambda>ok. ok \<longleftrightarrow> \<not> J.negative_cycle) (\<lambda>_. each_operation (19 * mm + 4))"
  unfolding potential_check_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF check_prog_spec[OF S _ B]])
  using R apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: NB)?\<close>)
  done

subsubsection \<open>Reweighting\<close>

definition reweighted_weights :: "nat list" where
  "reweighted_weights = map (\<lambda>i. nat (wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i))) [0..<mm]"

lemma reweighted_weights_len[simp]: "length reweighted_weights = mm" by (simp add: reweighted_weights_def)

lemma reweighted_weights_nth: "i < mm \<Longrightarrow> reweighted_weights ! i = nat (wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i))"
  by (simp add: reweighted_weights_def)

lemma reweight_vals:
  assumes N: "\<not> J.negative_cycle" and i: "i < mm"
  shows "wt ! i + J.bellman_ford (csr_source off i) \<in> sints 64"
    "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<in> sints 64"
    "0 \<le> wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i)"
    "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<le> int WR"
proof -
  have ok: "J.bellman_ford (dst ! i) \<le> J.bellman_ford (csr_source off i) + wt ! i"
    using J.bellman_ford_ok_iff N bellman_ford_ok_matrix_index i by blast
  have nW: "int WN \<le> int n * int WN" using WN_le source_lt[OF i] by simp
  have e: "int WR = int WP + int n * int WN" by simp
  note l = bellman_ford_lb[OF N, of "csr_source off i"] bellman_ford_lb[OF N, of "dst ! i"] bellman_ford_ub[of "csr_source off i"]
    bellman_ford_ub[of "dst ! i"] WP_wt[OF i] WN_wt[OF i]
  show "wt ! i + J.bellman_ford (csr_source off i) \<in> sints 64"
    using l nW WR_int by (intro sints64_wideI) linarith+
  show "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<in> sints 64"
    using l nW WR_int ok by (intro sints64_wideI) linarith+
  show "0 \<le> wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i)" using ok by simp
  show "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<le> int WR" using l e by linarith
qed

lemma reweight_body_spec:
  assumes "j < mm" "sA ! j < length h" "dst ! j < length h" "j < length sA" "j < length wl"
    "wt ! j + h ! (sA ! j) \<in> sints 64" "wt ! j + h ! (sA ! j) - h ! (dst ! j) \<in> sints 64"
    "0 \<le> wt ! j + h ! (sA ! j) - h ! (dst ! j)"
  shows "reweight_body sA dst wt h (j, wl) \<le> SPEC (\<lambda>(j', wl'). j' = Suc j \<and>
      wl' = wl[j := nat (wt ! j + h ! (sA ! j) - h ! (dst ! j))]) (\<lambda>_. each_operation 16)"
proof -
  have b: "j + 1 < word_bound" using assms mm_lt by simp
  show ?thesis
    unfolding reweight_body_def SPEC_def arith_defs int_add_op_def int_sub_op_def int_to_nat_op_def
    apply (spec_vcg rules: nth_rule upd_rule)
    using assms b wt_len apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma reweight_prog_spec:
  assumes S: "sources_invariant mm sA" and h: "list_represents h J.bellman_ford" and N: "\<not> J.negative_cycle"
  shows "reweight_prog mm sA dst wt h \<le> SPEC (\<lambda>wl. wl = reweighted_weights) (\<lambda>_. each_operation (20 * mm + 8))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, wl). less_op j mm) (reweight_body sA dst wt h) (0, wl0)
    \<le> SPEC (\<lambda>(j, wl). wl = reweighted_weights) (\<lambda>_. each_operation (19 * mm + 3))"
    if "wl0 = replicate mm 0" for wl0
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(j, wl). j \<le> mm \<and> length wl = mm \<and> (\<forall>i<j. wl ! i = reweighted_weights ! i)"
          and E = "\<lambda>(j, wl). 19 * (mm - j)" and B = "\<lambda>(j, wl). j < mm" and cb = 1
          and cf = "\<lambda>_ _. 16"]])
    subgoal using that by simp
    subgoal for st by (cases st) (simp add: less_op_spec less_op_spec')
    subgoal premises P for st
    proof -
      obtain j wl where st: "st = (j, wl)" by (cases st)
      have I: "j < mm" "length wl = mm" "\<forall>i<j. wl ! i = reweighted_weights ! i" using P st by auto
      have sj: "sA ! j = csr_source off j" "j < length sA" using S I(1) by (auto simp: sources_invariant_def)
      have x: "csr_source off j < n" "dst ! j < n" using source_lt dst_V I(1) by auto
      have len: "length h = n" using h by (simp add: list_represents_def)
      have hv: "h ! (sA ! j) = J.bellman_ford (csr_source off j)" "h ! (dst ! j) = J.bellman_ford (dst ! j)"
        using list_represents_nth[OF h] x sj by auto
      note V = reweight_vals[OF N I(1)]
      have up: "\<forall>i<Suc j. wl[j := nat (wt ! j + h ! (sA ! j) - h ! (dst ! j))] ! i = reweighted_weights ! i"
        using I hv by (auto simp: nth_list_update less_Suc_eq reweighted_weights_nth)
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF reweight_body_spec[OF I(1) _ _ sj(2)]])
        using x len sj I(2) hv V apply simp_all
        using I up by auto
    qed
    subgoal for st by (cases st) (auto intro!: each_operation_mono nth_equalityI)
    done
  show ?thesis
    unfolding reweight_prog_def SPEC_def
    apply (spec_vcg rules: new_rule gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

end


subsection \<open>Output\<close>

text \<open>The result array has \<open>1 + 2 n\<^sup>2\<close> signed entries. Entry 0 is 1 for a negative
  cycle and 0 otherwise; then \<open>1 + s*n + t\<close> holds the distance and
  \<open>1 + n*n + s*n + t\<close> the number of edges plus one (0 for unreachable).\<close>
definition apsp_entry :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (int \<times> nat) option" where
  "apsp_entry n out s t = (if out ! (1 + n * n + s * n + t) = 0 then None
     else Some (out ! (1 + s * n + t), nat (out ! (1 + n * n + s * n + t)) - 1))"

definition output_body :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> nat \<times> nat \<times> int list
    \<Rightarrow> (nat \<times> nat \<times> nat \<times> int list, ecost) nrest" where
  "output_body n nn mem h st = (case st of (i, s, t, out) \<Rightarrow> doN {
     p \<leftarrow> add_op 22 i;
     dv \<leftarrow> mop_array_nth mem p;
     q \<leftarrow> add_op p nn;
     hv \<leftarrow> mop_array_nth mem q;
     i1 \<leftarrow> add_op i 1;
     oi \<leftarrow> add_op i1 nn;
     hvi \<leftarrow> nat_to_int_op hv;
     out \<leftarrow> mop_array_upd out oi hvi;
     z \<leftarrow> eq_op hv 0;
     out \<leftarrow> MIf z (RETURNT out) (doN {
       hs \<leftarrow> mop_array_nth h s;
       ht \<leftarrow> mop_array_nth h t;
       dvi \<leftarrow> nat_to_int_op dv;
       a \<leftarrow> int_sub_op dvi hs;
       c \<leftarrow> int_add_op a ht;
       mop_array_upd out i1 c });
     t1 \<leftarrow> add_op t 1;
     e \<leftarrow> eq_op t1 n;
     (s, t) \<leftarrow> MIf e (doN { s1 \<leftarrow> add_op s 1; RETURNT (s1, 0) }) (RETURNT (s, t1));
     RETURNT (i1, s, t, out) })"

definition output_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "output_prog n nn mem h out = doN {
     (i, s, t, out) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s, t, out). less_op i nn) (output_body n nn mem h) (0, 0, 0, out);
     RETURNT out }"

text \<open>An update with a constant index goes through a function call.\<close>
definition int_update :: "int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (int list, ecost) nrest" where
  "int_update out i v = mop_array_upd out i v"

text \<open>The wrapper takes the shortest-path core as a parameter, so that the variations of
  Section 6 reuse it.\<close>
type_synonym core_prog = "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest"

definition apsp_with :: "core_prog \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "apsp_with core n m offA dA wA = doN {
     sA \<leftarrow> source_prog n m offA;
     (h, below) \<leftarrow> bellman_ford_prog n m sA dA wA;
     ok \<leftarrow> potential_check m sA dA wA h below;
     nn \<leftarrow> mul_op n n;
     a \<leftarrow> mul_op 2 nn;
     sz \<leftarrow> add_op a 1;
     out \<leftarrow> mop_array_new int64_assn 0 sz;
     MIf ok (doN {
       wl \<leftarrow> reweight_prog m sA dA wA h;
       mem \<leftarrow> core n m offA dA wl;
       output_prog n nn mem h out })
     (int_update out 0 1) }"

definition apsp_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "apsp_prog = apsp_with prr_prog"

sepref_register output_body output_prog int_update apsp_prog

sepref_def int_update_impl is "uncurry2 int_update" :: "int64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a int64_assn\<^sup>k \<rightarrow>\<^sub>a int64_array_assn"
  unfolding int_update_def by sepref

sepref_def output_body_impl is "uncurry4 output_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn"
  unfolding output_body_def arith_defs int_add_op_def int_sub_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def out_impl is "uncurry4 output_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>d \<rightarrow>\<^sub>a int64_array_assn"
  unfolding output_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def apsp_impl is "uncurry4 apsp_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a int64_array_assn"
  unfolding apsp_prog_def apsp_with_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref


subsection \<open>Correctness of the output and of the whole program\<close>

definition output_cell :: "nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list" where
  "output_cell n mem h i s t out = (let o1 = out[i + 1 + n * n := int (mem ! (22 + i + n * n))] in
     if mem ! (22 + i + n * n) = 0 then o1 else o1[i + 1 := int (mem ! (22 + i)) - h ! s + h ! t])"

context apsp_csr
begin

subsubsection \<open>PR\&R on the reweighted graph\<close>

lemma reweighted_weights_le: assumes "\<not> J.negative_cycle" "i < mm" shows "reweighted_weights ! i \<le> WR"
  using reweight_vals[OF assms] by (simp add: reweighted_weights_nth[OF assms(2)] nat_le_iff)

lemma max_weight_reweighted_weights: assumes "\<not> J.negative_cycle" shows "max_weight reweighted_weights \<le> WR"
  unfolding max_weight_def using reweighted_weights_le[OF assms] by (intro Max.boundedI) (auto simp: in_set_conv_nth)

lemma prr_reweighted_weights: assumes N: "\<not> J.negative_cycle" shows "prr_csr n off dst reweighted_weights"
proof -
  have "(n + 1) * max_weight reweighted_weights \<le> (n + 1) * WR" by (rule mult_le_mono2[OF max_weight_reweighted_weights[OF N]])
  then have "(n + 1) * max_weight reweighted_weights < 2^62" using WR_bound by (rule le_less_trans)
  then have "Suc n * max_weight reweighted_weights < 2^62" by simp
  then show ?thesis
    by unfold_locales (use size_ok in \<open>simp_all add: off_len off_0 off_mono off_n dst_V csr_distinct\<close>)
qed

abbreviation "DW \<equiv> weighted_graph.delta n (set ees) (csr_weight off dst reweighted_weights)"

lemma reweight_int:
  assumes N: "\<not> J.negative_cycle" and e: "(x,t) \<in> set ees"
  shows "J.reweight J.bellman_ford x t = int (csr_weight off dst reweighted_weights x t)"
proof -
  obtain j where j: "j < mm" "x = csr_source off j" "t = dst ! j" using e by (auto simp: in_ees)
  have "csr_weight off dst reweighted_weights x t = reweighted_weights ! j" using csr_weight_nth_gen[OF j(1), of reweighted_weights] j by simp
  then show ?thesis using reweight_vals(3)[OF N j(1)] j ww_nth[OF j(1)] by (simp add: J.reweight_def reweighted_weights_nth)
qed

lemma delta_DW:
  assumes N: "\<not> J.negative_cycle"
  shows "weighted_graph.delta n (set ees) ww s t = map_option (\<lambda>d. (int (fst d) - J.bellman_ford s + J.bellman_ford t, snd d)) (DW s t)"
proof -
  have F: "J.feasible J.bellman_ford" using J.bellman_ford_ok_iff J.bellman_ford_ok_feasible N by blast
  have region_get: "prr_graph n (set ees) (csr_weight off dst reweighted_weights)"
    by unfold_locales (auto dest: Z.es'_V)
  have "weighted_graph.delta n (set ees) ww s t = map_option (J.shift J.bellman_ford s t) (weighted_graph.delta n (set ees) (J.reweight J.bellman_ford) s t)"
    by (rule J.delta_reweight[OF F])
  also have "weighted_graph.delta n (set ees) (J.reweight J.bellman_ford) s t = map_option (\<lambda>d. (int (fst d), snd d)) (DW s t)"
    by (rule delta_of_nat[OF region_get reweight_int[OF N]])
  finally show ?thesis by (simp add: option.map_comp comp_def J.shift_def)
qed

lemma prr_prog_reweighted_weights:
  assumes N: "\<not> J.negative_cycle" and wl: "wl = reweighted_weights"
  shows "prr_prog n mm off dst wl \<le> SPEC (\<lambda>mem. (\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t) \<and> length mem = memory_size n mm)
    (\<lambda>_. each_operation (3000 * ((n + 1) * (n + mm + 1))))"
  using prr_csr.prr_prog_spec[OF prr_reweighted_weights[OF N]] wl by simp

lemma DW_bound:
  assumes N: "\<not> J.negative_cycle" and s: "s < n" and D: "DW s t = Some (a, b)"
  shows "a \<le> (n - 1) * WR"
proof -
  interpret P: prr_csr n off dst reweighted_weights by (rule prr_reweighted_weights[OF N])
  have "a \<le> (n - 1) * max_weight reweighted_weights" using P.delta_bound(1)[OF s] D by simp
  also have "\<dots> \<le> (n - 1) * WR" using max_weight_reweighted_weights[OF N] by (rule mult_le_mono2)
  finally show ?thesis .
qed

subsubsection \<open>The output loop\<close>

lemma output_body_spec:
  assumes "22 + i + n * n < length mem" "i + 1 + n * n < length out" "s < length h" "t < length h"
    "22 + i + n * n < word_bound" "i + 1 + n * n < word_bound" "t + 1 < word_bound" "s + 1 < word_bound"
    and V: "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s \<in> sints 64"
      "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s + h ! t \<in> sints 64"
  shows "output_body n (n * n) mem h (i, s, t, out) \<le> SPEC (\<lambda>(i', s', t', out'). i' = Suc i \<and>
      s' = (if Suc t = n then Suc s else s) \<and> t' = (if Suc t = n then 0 else Suc t) \<and>
      out' = output_cell n mem h i s t out) (\<lambda>_. each_operation 30)"
proof -
  show ?thesis
    unfolding output_body_def SPEC_def arith_defs int_add_op_def int_sub_op_def nat_to_int_op_def
    apply (spec_vcg rules: nth_rule upd_rule gwp_case_prod)
    using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: output_cell_def Let_def)?\<close>)
    done
qed

definition output_invariant :: "nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> bool" where
  "output_invariant mem i out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and> out ! 0 = 0 \<and>
     (\<forall>k<i. out ! (k + 1 + n * n) = int (mem ! (22 + k + n * n)) \<and>
       (mem ! (22 + k + n * n) \<noteq> 0 \<longrightarrow> out ! (k + 1) = int (mem ! (22 + k)) - J.bellman_ford (k div n) + J.bellman_ford (k mod n)))"

lemma matrix_index_div_mod: "t < n \<Longrightarrow> (s * n + t) div n = s \<and> (s * n + t) mod n = t"
  by simp

lemma s_lt_n: "s * n + t < n * n \<Longrightarrow> s < n"
  by (metis add_lessD1 mult_less_cancel2)

lemma output_invariant_step:
  assumes OI: "output_invariant mem i out" and i: "i < n * n" "i = s * n + t" "t < n" and h: "list_represents h J.bellman_ford"
  shows "output_invariant mem (Suc i) (output_cell n mem h i s t out)"
proof -
  have sn: "s < n" using i s_lt_n by blast
  have hv: "h ! s = J.bellman_ford s" "h ! t = J.bellman_ford t" using list_represents_nth[OF h] sn i(3) by auto
  have dm: "i div n = s" "i mod n = t" using matrix_index_div_mod[OF i(3)] i(2) by auto
  have L: "length out = 1 + 2 * (n * n)" "out ! 0 = 0" using OI by (auto simp: output_invariant_def)
  have K: "\<forall>k<i. out ! (k + 1 + n * n) = int (mem ! (22 + k + n * n)) \<and>
       (mem ! (22 + k + n * n) \<noteq> 0 \<longrightarrow> out ! (k + 1) = int (mem ! (22 + k)) - J.bellman_ford (k div n) + J.bellman_ford (k mod n))"
    using OI by (simp add: output_invariant_def)
  let ?o1 = "out[i + 1 + n * n := int (mem ! (22 + i + n * n))]"
  have l1: "length ?o1 = 1 + 2 * (n * n)" "?o1 ! 0 = 0" using L by auto
  have k1: "?o1 ! (k + 1 + n * n) = out ! (k + 1 + n * n)" "?o1 ! (k + 1) = out ! (k + 1)" if "k < i" for k
    using that i(1) L by (auto simp: nth_list_update)
  have n1: "?o1 ! (i + 1 + n * n) = int (mem ! (22 + i + n * n))" using L i(1) by simp
  show ?thesis
  proof (cases "mem ! (22 + i + n * n) = 0")
    case True
    then have "output_cell n mem h i s t out = ?o1" by (simp add: output_cell_def)
    then show ?thesis using l1 k1 n1 K True by (auto simp: output_invariant_def less_Suc_eq)
  next
    case False
    let ?o2 = "?o1[i + 1 := int (mem ! (22 + i)) - h ! s + h ! t]"
    have o: "output_cell n mem h i s t out = ?o2" using False by (simp add: output_cell_def)
    have l2: "length ?o2 = 1 + 2 * (n * n)" "?o2 ! 0 = 0" using l1 by auto
    have k2: "?o2 ! (k + 1 + n * n) = out ! (k + 1 + n * n)" "?o2 ! (k + 1) = out ! (k + 1)" if "k < i" for k
      using that i(1) L k1[OF that] by (auto simp: nth_list_update)
    have n2: "?o2 ! (i + 1 + n * n) = int (mem ! (22 + i + n * n))"
      "?o2 ! (i + 1) = int (mem ! (22 + i)) - J.bellman_ford (i div n) + J.bellman_ford (i mod n)"
      using L i(1) n1 hv dm by (auto simp: nth_list_update)
    show ?thesis unfolding o output_invariant_def
    proof (intro conjI allI impI)
      fix k assume "k < Suc i"
      then consider "k < i" | "k = i" by linarith
      then show "?o2 ! (k + 1 + n * n) = int (mem ! (22 + k + n * n))"
        using k2 n2 K by cases auto
    next
      fix k assume "k < Suc i" "mem ! (22 + k + n * n) \<noteq> 0"
      then consider "k < i" "mem ! (22 + k + n * n) \<noteq> 0" | "k = i" by linarith
      then show "?o2 ! (k + 1) = int (mem ! (22 + k)) - J.bellman_ford (k div n) + J.bellman_ford (k mod n)"
        using k2 n2 K by cases auto
    qed (use l2 in auto)
  qed
qed

lemma apsp_out_matrix_index:
  "apsp_out n mem s t = (if mem ! (22 + (s * n + t) + n * n) = 0 then None
     else Some (mem ! (22 + (s * n + t)), mem ! (22 + (s * n + t) + n * n) - 1))"
  by (simp add: apsp_out_def ac_simps)

lemma out_vals:
  assumes N: "\<not> J.negative_cycle" and A: "\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t"
    and st: "s < n" "t < n" and nz: "mem ! (22 + (s * n + t) + n * n) \<noteq> 0"
  shows "int (mem ! (22 + (s * n + t))) - J.bellman_ford s \<in> sints 64"
    "int (mem ! (22 + (s * n + t))) - J.bellman_ford s + J.bellman_ford t \<in> sints 64"
proof -
  let ?a = "mem ! (22 + (s * n + t))"
  have D: "DW s t = apsp_out n mem s t" using A st by simp
  have "\<exists>b. DW s t = Some (?a, b)" unfolding D apsp_out_matrix_index using nz by simp
  then obtain b where "DW s t = Some (?a, b)" by blast
  then have a: "?a \<le> (n - 1) * WR" by (rule DW_bound[OF N st(1)])
  have m: "(n - 1) * WR \<le> n * WR" by (intro mult_le_mono1) simp
  have e: "(n + 1) * WR = n * WR + WR" by (simp add: algebra_simps)
  have "?a + n * WN < 2^62" using a m e WR_bound by linarith
  then have b: "int ?a + int n * int WN < 2^62" by (simp flip: of_nat_mult of_nat_add)
  have nw: "0 \<le> int n * int WN" by simp
  note l = bellman_ford_lb[OF N, of s] bellman_ford_lb[OF N, of t] bellman_ford_ub[of s] bellman_ford_ub[of t]
  have "- (2^62) \<le> int ?a - J.bellman_ford s" "int ?a - J.bellman_ford s \<le> 2^62"
    "- (2^62) \<le> int ?a - J.bellman_ford s + J.bellman_ford t" "int ?a - J.bellman_ford s + J.bellman_ford t \<le> 2^62"
    using l b nw by linarith+
  then show "int ?a - J.bellman_ford s \<in> sints 64" "int ?a - J.bellman_ford s + J.bellman_ford t \<in> sints 64"
    by (simp_all only: sints64I)
qed

lemma output_prog_spec:
  assumes N: "\<not> J.negative_cycle" and h: "list_represents h J.bellman_ford" and M: "length mem = memory_size n mm"
    and A: "\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t" and nn: "nn = n * n"
    and OI: "length out0 = 1 + 2 * (n * n)" "out0 ! 0 = 0"
  shows "output_prog n nn mem h out0 \<le> SPEC (\<lambda>out. output_invariant mem (n * n) out) (\<lambda>_. each_operation (33 * (n * n) + 3))"
proof -
  have Ms: "memory_size n mm = 24 + 13 * (n * n) + 5 * n + 3 * mm" by (rule Z.memory_size_eq)
  have MX: "memory_size n mm < word_bound" by (rule Z.memory_size_lt)
  have hl: "length h = n" using h by (simp add: list_represents_def)
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s, t, out). less_op i nn) (output_body n nn mem h) (0, 0, 0, out0)
    \<le> SPEC (\<lambda>(i, s, t, out). output_invariant mem (n * n) out) (\<lambda>_. each_operation (33 * (n * n) + 3))"
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(i, s, t, out). i \<le> n * n \<and> i = s * n + t \<and> (i < n * n \<longrightarrow> t < n) \<and> output_invariant mem i out"
          and E = "\<lambda>(i, s, t, out). 33 * (n * n - i)" and B = "\<lambda>(i, s, t, out). i < n * n" and cb = 1
          and cf = "\<lambda>_ _. 30"]])
    subgoal using OI by (auto simp: output_invariant_def)
    subgoal for st using nn by (cases st) (simp add: less_op_spec less_op_spec')
    subgoal premises P for st
    proof -
      obtain i s t out where st: "st = (i, s, t, out)" by (cases st)
      have I: "i < n * n" "i = s * n + t" "t < n" "output_invariant mem i out" using P st by auto
      have sn: "s < n" using I s_lt_n by blast
      have ol: "length out = 1 + 2 * (n * n)" using I(4) by (simp add: output_invariant_def)
      have b1: "22 + i + n * n < length mem" "22 + i + n * n < word_bound" "i + 1 + n * n < word_bound"
        using I(1) M Ms MX by linarith+
      have b2: "i + 1 + n * n < length out" using I(1) ol by simp
      have b3: "t + 1 < word_bound" "s + 1 < word_bound" using sn I(3) n_lt' by simp_all
      have hv: "h ! s = J.bellman_ford s" "h ! t = J.bellman_ford t" using list_represents_nth[OF h] sn I(3) by auto
      note V = out_vals[OF N A sn I(3)]
      have V': "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s \<in> sints 64"
        "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s + h ! t \<in> sints 64"
        using V hv I(2) by auto
      have step: "output_invariant mem (Suc i) (output_cell n mem h i s t out)" by (rule output_invariant_step[OF I(4,1,2,3) h])
      have nx1: "Suc i = (if Suc t = n then Suc s else s) * n + (if Suc t = n then 0 else Suc t)"
        using I(2) by auto
      have nx2: "Suc i < n * n \<longrightarrow> (if Suc t = n then 0 else Suc t) < n" using I(3) sn by auto
      have nx3: "Suc i \<le> n * n" using I(1) by simp
      show ?thesis unfolding st nn
        apply (rule SPEC_conseq[OF output_body_spec[OF b1(1) b2 _ _ b1(2,3) b3 V']])
        apply (all \<open>(use hl sn I(3) in simp; fail)?\<close>)
        using nx1 nx2 nx3 step I(1) by (auto simp: mult_diff_Suc)
    qed
    subgoal for st by (cases st) (auto intro!: each_operation_mono)
    done
  show ?thesis
    unfolding output_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma output_invariant_apsp_entry:
  assumes N: "\<not> J.negative_cycle" and A: "\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t"
    and OI: "output_invariant mem (n * n) out" and st: "s < n" "t < n"
  shows "apsp_entry n out s t = weighted_graph.delta n (set ees) ww s t"
proof -
  let ?k = "s * n + t"
  have k: "?k < n * n" using st by simp
  have dm: "?k div n = s" "?k mod n = t" using matrix_index_div_mod[OF st(2)] by auto
  have c: "out ! (?k + 1 + n * n) = int (mem ! (22 + ?k + n * n))"
    "mem ! (22 + ?k + n * n) \<noteq> 0 \<Longrightarrow> out ! (?k + 1) = int (mem ! (22 + ?k)) - J.bellman_ford s + J.bellman_ford t"
    using OI k dm unfolding output_invariant_def by auto
  have i1: "1 + n * n + s * n + t = ?k + 1 + n * n" "1 + s * n + t = ?k + 1" by simp_all
  have D: "DW s t = apsp_out n mem s t" using A st by simp
  show ?thesis
  proof (cases "mem ! (22 + ?k + n * n) = 0")
    case True
    then have "DW s t = None" using D by (simp add: apsp_out_matrix_index)
    then show ?thesis using True c(1) delta_DW[OF N, of s t] unfolding apsp_entry_def i1 by simp
  next
    case False
    then have "DW s t = Some (mem ! (22 + ?k), mem ! (22 + ?k + n * n) - 1)" using D by (simp add: apsp_out_matrix_index)
    then show ?thesis using False c delta_DW[OF N, of s t] unfolding apsp_entry_def i1 by simp
  qed
qed

subsubsection \<open>The whole program\<close>

definition apsp_result :: "int list \<Rightarrow> bool" where
  "apsp_result out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and> (out ! 0 = 1 \<longleftrightarrow> J.negative_cycle) \<and>
     (\<not> J.negative_cycle \<longrightarrow> (\<forall>s<n. \<forall>t<n. apsp_entry n out s t = weighted_graph.delta n (set ees) ww s t))"

lemma int_update_spec: "i < length xs \<Longrightarrow> int_update xs i v \<le> SPEC (\<lambda>r. r = xs[i := v]) (\<lambda>_. each_operation 2)"
  unfolding int_update_def by (rule upd_spec)

lemma apsp_result_neg: "J.negative_cycle \<Longrightarrow> apsp_result ((replicate (2 * (n * n) + 1) 0)[0 := 1])"
  by (simp add: apsp_result_def)

lemma apsp_result_ok: "\<not> J.negative_cycle \<Longrightarrow> (\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t) \<Longrightarrow> output_invariant mem (n * n) out \<Longrightarrow> apsp_result out"
  using output_invariant_apsp_entry unfolding apsp_result_def by (auto simp: output_invariant_def)

lemma apsp_with_spec:
  assumes core: "\<And>wl. \<not> J.negative_cycle \<Longrightarrow> wl = reweighted_weights \<Longrightarrow> core n mm off dst wl
    \<le> SPEC (\<lambda>mem. (\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t) \<and> length mem = memory_size n mm)
      (\<lambda>_. each_operation (3000 * ((n + 1) * (n + mm + 1))))"
  shows "apsp_with core n mm off dst wt \<le> SPEC apsp_result (\<lambda>_. each_operation (3100 * ((n + 1) * (n + mm + 1))))"
proof -
  have nn: "n * n < word_bound" "2 * (n * n) < word_bound" "2 * (n * n) + 1 < word_bound" using nn_lt' by simp_all
  show ?thesis
    unfolding apsp_with_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF source_prog_spec] gwp_SPEC_final[OF bellman_ford_prog_spec] gwp_case_prod
        gwp_SPEC_final[OF potential_check_spec] gwp_SPEC_final[OF mul_op_spec] gwp_SPEC_final[OF add_op_spec]
        new_rule gwp_SPEC_final[OF reweight_prog_spec] gwp_SPEC_final[OF core]
        gwp_SPEC_final[OF output_prog_spec] gwp_SPEC_final[OF int_update_spec])
    using nn apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(rule Some_le_SomeI, rule each_operation_leI, uc_le, (simp add: algebra_simps; linarith?))?\<close>)
    apply (all \<open>(metis apsp_result_ok apsp_result_neg)\<close>)
    done
qed

lemma apsp_prog_spec:
  "apsp_prog n mm off dst wt \<le> SPEC apsp_result (\<lambda>_. each_operation (3100 * ((n + 1) * (n + mm + 1))))"
  unfolding apsp_prog_def by (rule apsp_with_spec, rule prr_prog_reweighted_weights)

end


subsection \<open>The end-to-end result\<close>

context apsp_csr
begin

text \<open>On a graph in CSR form with \<open>n\<close> vertices, \<open>m\<close> edges and signed weights, the
  LLVM code returns an array whose entry 0 is 1 exactly if the graph has a cycle of
  negative length; otherwise \<open>apsp_entry\<close> reads the lexicographically least distance pair
  (length, number of edges) of every pair of vertices from it. It takes
  \<open>O(n (n + m))\<close> steps.\<close>
theorem apsp_impl_correct:
  "llvm_htriple
     ($each_operation (3100 * ((n + 1) * (n + mm + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)
     (apsp_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS out. \<up>(apsp_result out) ** int64_array_assn out r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)"
  apply (rule Z.ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule apsp_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using apsp_prog_spec unfolding SPEC_REST_emb'_conv .

text \<open>What \<open>apsp_result\<close> says, spelled out.\<close>
lemma apsp_result_iff:
  "apsp_result out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and>
     (out ! 0 = 1 \<longleftrightarrow> (\<exists>v d. weighted_graph.has_walk (set ees) ww v v d \<and> fst d < 0)) \<and>
     ((\<nexists>v d. weighted_graph.has_walk (set ees) ww v v d \<and> fst d < 0) \<longrightarrow>
       (\<forall>s<n. \<forall>t<n. apsp_entry n out s t = weighted_graph.delta n (set ees) ww s t))"
  unfolding apsp_result_def J.negative_cycle_def by blast

end

declare
  source_in_impl_def[llvm_inline]
  source_out_impl_def[llvm_inline]
  source_impl_def[llvm_inline]
  bellman_ford_body_impl_def[llvm_inline]
  bellman_ford_pass_impl_def[llvm_inline]
  next_round_impl_def[llvm_inline]
  bellman_ford_impl_def[llvm_inline]
  check_body_impl_def[llvm_inline]
  check_impl_def[llvm_inline]
  potential_check_impl_def[llvm_inline]
  reweight_body_impl_def[llvm_inline]
  reweight_impl_def[llvm_inline]
  output_body_impl_def[llvm_inline]
  out_impl_def[llvm_inline]
  int_update_impl_def[llvm_inline]
  prr_impl_def[llvm_inline]
  narray_free_def[llvm_inline]

end
