section \<open>Johnson's reweighting in LLVM\<close>
theory PRR_Johnson_Impl
  imports PRR.PRR_Main "PRR_Generic.PRR_Johnson"
begin

text \<open>
  The verified program \<open>prr_johnson\<close> takes a graph in CSR form with signed 64 bit
  weights. It computes Bellman-Ford potentials (\<open>n\<close> rounds from the zero potential),
  checks them, and either reports a negative cycle or reweights the edges to natural
  numbers, runs the verified PR\&R program on them and shifts the distances back.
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


subsection \<open>Abstract bounds\<close>

definition max_abs_weight :: "int list \<Rightarrow> nat" where
  "max_abs_weight ws = Max (insert 0 ((\<lambda>x. nat \<bar>x\<bar>) ` set ws))"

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

locale johnson_csr =
  fixes n :: nat and off dst :: "nat list" and wt :: "int list"
  assumes off_len: "length off = Suc n"
    and off_0: "off ! 0 = 0"
    and off_mono: "\<And>x. x < n \<Longrightarrow> off ! x \<le> off ! Suc x"
    and off_n: "off ! n = length dst"
    and wt_len: "length wt = length dst"
    and dst_V: "\<And>j. j < length dst \<Longrightarrow> dst ! j < n"
    and csr_distinct: "distinct (csr_edges off dst)"
    and size_ok: "memory_size n (length dst) < 2^62"
    and weight_ok: "(n + 1) * (n * length dst + n + 1) * max_abs_weight wt < 2^62"
begin

abbreviation "mm \<equiv> length dst"
abbreviation "ees \<equiv> csr_edges off dst"
abbreviation "ww \<equiv> csr_weight off dst wt"
abbreviation "W \<equiv> max_abs_weight wt"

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

lemma W_wt: "j < mm \<Longrightarrow> \<bar>wt ! j\<bar> \<le> int W"
proof -
  assume j: "j < mm"
  have "nat \<bar>wt ! j\<bar> \<le> W" unfolding max_abs_weight_def using j wt_len by (intro Max_ge) auto
  then show ?thesis by linarith
qed

lemma W_ww: "(x,t) \<in> set ees \<Longrightarrow> \<bar>ww x t\<bar> \<le> int W"
  using W_wt ww_nth by (auto simp: in_ees)

lemma has_walk_lb: "J.has_walk u v d \<Longrightarrow> - (int (snd d) * int W) \<le> fst d"
proof (induction rule: J.has_walk.induct)
  case refl then show ?case by simp
next
  case (step x d t)
  have "- int W \<le> ww x t" using W_ww[OF step.hyps(2)] by linarith
  then show ?case using step.IH by (simp add: J.edge_dist_pair_def dist_pair_add_def algebra_simps)
qed

lemma bellman_ford_lb: assumes "\<not> J.negative_cycle" shows "- (int n * int W) \<le> J.bellman_ford v"
proof -
  obtain u d where d: "J.has_walk u v d" "snd d \<le> n" "fst d \<le> J.bellman_ford v" using J.bellman_ford_lower[OF assms] by blast
  have "int (snd d) * int W \<le> int n * int W" using d(2) by (intro mult_right_mono) auto
  then show ?thesis using has_walk_lb[OF d(1)] d(3) by linarith
qed

lemma bellman_ford_ub: "J.bellman_ford v \<le> 0" by (rule J.bellman_ford_nonpos)

subsubsection \<open>Bounds during Bellman-Ford\<close>

lemma relax_lb:
  assumes "e \<in> set ees" "\<And>v. - C \<le> g v"
  shows "- (C + int W) \<le> J.bellman_ford_relax e g v"
proof -
  obtain x t where e: "e = (x,t)" by (cases e)
  have "- int W \<le> ww x t" using W_ww assms(1) e by force
  then show ?thesis using assms(2)[of x] assms(2)[of v] W_ww
    by (auto simp: J.bellman_ford_relax_def e)
qed

lemma fold_lb:
  "set l \<subseteq> set ees \<Longrightarrow> (\<And>v. - C \<le> g v) \<Longrightarrow> - (C + int (length l) * int W) \<le> fold J.bellman_ford_relax l g v"
proof (induction l arbitrary: g C)
  case Nil then show ?case by simp
next
  case (Cons e l)
  have s: "e \<in> set ees" "set l \<subseteq> set ees" using Cons.prems(1) by auto
  have "\<And>v. - (C + int W) \<le> J.bellman_ford_relax e g v" using relax_lb[OF s(1)] Cons.prems(2) by blast
  from Cons.IH[OF s(2) this] show ?case by (simp add: algebra_simps)
qed

definition bellman_ford_partial :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "bellman_ford_partial r j = fold J.bellman_ford_relax (take j ees) ((J.bellman_ford_round ^^ r) (\<lambda>_. 0))"

lemma rounds_lb: "- (int r * int mm * int W) \<le> (J.bellman_ford_round ^^ r) (\<lambda>_. 0) v"
proof (induction r arbitrary: v)
  case 0 then show ?case by simp
next
  case (Suc r)
  have e: "(J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0) = fold J.bellman_ford_relax ees ((J.bellman_ford_round ^^ r) (\<lambda>_. 0))"
    using J.bellman_ford_round_def[of "(J.bellman_ford_round ^^ r) (\<lambda>_. 0)"] by simp
  have "- (int r * int mm * int W + int (length ees) * int W) \<le> fold J.bellman_ford_relax ees ((J.bellman_ford_round ^^ r) (\<lambda>_. 0)) v"
    using fold_lb[of ees "int r * int mm * int W"] Suc by simp
  then show ?case unfolding e by (simp add: algebra_simps)
qed

lemma rounds_ub: "(J.bellman_ford_round ^^ r) (\<lambda>_. 0) v \<le> 0"
  using J.bellman_ford_le_0_le[OF J.bellman_ford_le_rounds] .

lemma bellman_ford_partial_lb: "j \<le> mm \<Longrightarrow> - (int (r * mm + j) * int W) \<le> bellman_ford_partial r j v"
proof -
  assume j: "j \<le> mm"
  have "- (int r * int mm * int W + int (length (take j ees)) * int W) \<le> bellman_ford_partial r j v"
    unfolding bellman_ford_partial_def by (rule fold_lb) (auto dest: in_set_takeD intro: rounds_lb)
  then show ?thesis using j by (simp add: algebra_simps)
qed

lemma bellman_ford_partial_ub: "bellman_ford_partial r j v \<le> 0"
  unfolding bellman_ford_partial_def using J.fold_bellman_ford_relax_le rounds_ub order_trans by metis

lemma bellman_ford_partial_0: "bellman_ford_partial r 0 = (J.bellman_ford_round ^^ r) (\<lambda>_. 0)"
  by (simp add: bellman_ford_partial_def)

lemma bellman_ford_partial_m: "bellman_ford_partial r mm = (J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0)"
  using J.bellman_ford_round_def[of "(J.bellman_ford_round ^^ r) (\<lambda>_. 0)"] by (simp add: bellman_ford_partial_def)

lemma bellman_ford_partial_Suc: "j < mm \<Longrightarrow> bellman_ford_partial r (Suc j) = J.bellman_ford_relax (csr_source off j, dst ! j) (bellman_ford_partial r j)"
  by (simp add: bellman_ford_partial_def take_Suc_conv_app_nth ees_nth)

lemma bellman_ford_rounds: "J.bellman_ford = (J.bellman_ford_round ^^ n) (\<lambda>_. 0)"
  by (simp add: J.bellman_ford_def)

lemma bellman_ford_lb_all: "- (int n * int mm * int W) \<le> J.bellman_ford v"
  using rounds_lb by (simp add: bellman_ford_rounds)

subsubsection \<open>Ranges of the machine values\<close>

lemma wok_nm: "(n * mm + 1) * W < 2^62"
proof -
  have "(n * mm + 1) * W \<le> (n + 1) * (n * mm + n + 1) * W"
    by (intro mult_right_mono) (auto simp: algebra_simps)
  then show ?thesis using weight_ok by linarith
qed

lemma wok_nn: "(n + 1) * (n + 1) * W < 2^62"
proof -
  have "(n + 1) * (n + 1) * W \<le> (n + 1) * (n * mm + n + 1) * W"
    by (intro mult_right_mono mult_left_mono) auto
  then show ?thesis using weight_ok by linarith
qed

lemma int_lt_2_62: "(a::nat) < 2^62 \<Longrightarrow> int a < 2^62" by simp

lemma bellman_ford_ovf:
  assumes "r < n" "j < mm"
  shows "bellman_ford_partial r j v + wt ! j \<in> sints 64"
proof -
  have "r * mm + j + 1 \<le> n * mm"
  proof -
    have "r * mm + j + 1 \<le> r * mm + mm" using assms by simp
    also have "\<dots> = Suc r * mm" by simp
    also have "\<dots> \<le> n * mm" using assms by (intro mult_right_mono) auto
    finally show ?thesis .
  qed
  then have "(r * mm + j + 1) * W \<le> (n * mm + 1) * W" by (intro mult_right_mono) auto
  then have b: "int (r * mm + j) * int W + int W < 2^62" using wok_nm
    by (simp add: algebra_simps flip: of_nat_mult of_nat_add)
  have "int (r * mm + j) * int W \<ge> 0" by simp
  then show ?thesis using bellman_ford_partial_lb[of j r v] bellman_ford_partial_ub[of r j v] W_wt[OF assms(2)] b assms
    by (intro sints64I) linarith+
qed

lemma check_ovf: "j < mm \<Longrightarrow> J.bellman_ford v + wt ! j \<in> sints 64"
proof -
  assume j: "j < mm"
  have "(n * mm) * W + W < 2^62" using wok_nm by (simp add: algebra_simps)
  then have b: "int n * int mm * int W + int W < 2^62"
    by (simp flip: of_nat_mult of_nat_add)
  show ?thesis using bellman_ford_lb_all[of v] bellman_ford_ub[of v] W_wt[OF j] b
    by (intro sints64I) linarith+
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

lemma relax_F:
  assumes "list_represents h f" "j < mm" "\<not> f (csr_source off j) + wt ! j < f (dst ! j)"
  shows "list_represents h (J.bellman_ford_relax (csr_source off j, dst ! j) f)"
  using assms ww_nth[OF assms(2)] by (auto simp: list_represents_def J.bellman_ford_relax_def)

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

text \<open>Bellman-Ford: \<open>n\<close> rounds, each relaxing all edges in CSR order.\<close>
definition bellman_ford_body :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> int list \<Rightarrow> (nat \<times> int list, ecost) nrest" where
  "bellman_ford_body sA dA wA st = (case st of (j, h) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth sA j;
     t \<leftarrow> mop_array_nth dA j;
     wv \<leftarrow> mop_array_nth wA j;
     hx \<leftarrow> mop_array_nth h x;
     ht \<leftarrow> mop_array_nth h t;
     nv \<leftarrow> int_add_op hx wv;
     b \<leftarrow> int_less_op nv ht;
     h \<leftarrow> MIf b (mop_array_upd h t nv) (RETURNT h);
     j \<leftarrow> add_op j 1;
     RETURNT (j, h) })"

definition bellman_ford_pass :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> int list \<Rightarrow> (nat \<times> int list, ecost) nrest" where
  "bellman_ford_pass m sA dA wA st = (case st of (r, h) \<Rightarrow> doN {
     (j, h) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, h). less_op j m) (bellman_ford_body sA dA wA) (0, h);
     r \<leftarrow> add_op r 1;
     RETURNT (r, h) })"

definition bellman_ford_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "bellman_ford_prog n m sA dA wA = doN {
     h \<leftarrow> mop_array_new int64_assn 0 n;
     (r, h) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(r, h). less_op r n) (bellman_ford_pass m sA dA wA) (0, h);
     RETURNT h }"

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

sepref_register source_in source_out source_prog bellman_ford_body bellman_ford_pass bellman_ford_prog check_body check_prog reweight_body reweight_prog

sepref_def source_in_impl is "uncurry source_in" :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding source_in_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def source_out_impl is "uncurry source_out" :: "nat64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding source_out_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def source_impl is "uncurry2 source_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding source_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bellman_ford_body_impl is "uncurry3 bellman_ford_body" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a int64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn"
  unfolding bellman_ford_body_def arith_defs int_add_op_def int_less_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bellman_ford_pass_impl is "uncurry4 bellman_ford_pass" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a int64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn"
  unfolding bellman_ford_pass_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bellman_ford_impl is "uncurry4 bellman_ford_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a int64_array_assn"
  unfolding bellman_ford_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

sepref_def check_body_impl is "uncurry4 check_body" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a bool1_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a bool1_assn"
  unfolding check_body_def arith_defs int_add_op_def int_less_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def check_impl is "uncurry4 check_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding check_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def reweight_body_impl is "uncurry4 reweight_body" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding reweight_body_def arith_defs int_add_op_def int_sub_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

sepref_def reweight_impl is "uncurry4 reweight_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding reweight_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref


subsection \<open>Specifications of the phases\<close>

context johnson_csr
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

definition bellman_ford_step :: "nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list" where
  "bellman_ford_step sA h j = (if h ! (sA ! j) + wt ! j < h ! (dst ! j)
     then h[dst ! j := h ! (sA ! j) + wt ! j] else h)"

lemma bellman_ford_body_spec:
  assumes "j < mm" "sA ! j < length h" "dst ! j < length h" "j < length sA"
    "h ! (sA ! j) + wt ! j \<in> sints 64"
  shows "bellman_ford_body sA dst wt (j, h) \<le> SPEC (\<lambda>(j', h'). j' = Suc j \<and> h' = bellman_ford_step sA h j) (\<lambda>_. each_operation 20)"
proof -
  have b: "j + 1 < word_bound" using assms mm_lt by simp
  show ?thesis
    unfolding bellman_ford_body_def SPEC_def arith_defs int_add_op_def int_less_op_def
    apply (spec_vcg rules: nth_rule upd_rule)
    using assms b wt_len apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: bellman_ford_step_def)?\<close>)
    done
qed

lemma bellman_ford_step_list_represents:
  assumes "list_represents h (bellman_ford_partial r j)" "j < mm" "sA ! j = csr_source off j"
  shows "list_represents (bellman_ford_step sA h j) (bellman_ford_partial r (Suc j))"
proof -
  have x: "csr_source off j < n" "dst ! j < n" using source_lt dst_V assms(2) by auto
  have e: "h ! (sA ! j) = bellman_ford_partial r j (csr_source off j)" "h ! (dst ! j) = bellman_ford_partial r j (dst ! j)"
    using list_represents_nth[OF assms(1)] x assms(3) by auto
  show ?thesis
    using relax_T[OF assms(1,2)] relax_F[OF assms(1,2)] e
    by (cases "bellman_ford_partial r j (csr_source off j) + wt ! j < bellman_ford_partial r j (dst ! j)") (auto simp: bellman_ford_step_def bellman_ford_partial_Suc[OF assms(2)] assms(3))
qed

lemma bellman_ford_pass_loop:
  assumes r: "r < n" and S: "sources_invariant mm sA" and h: "list_represents h0 (bellman_ford_partial r 0)" and z: "z = 0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, h). less_op j mm) (bellman_ford_body sA dst wt) (z, h0)
    \<le> SPEC (\<lambda>(j, h). list_represents h (bellman_ford_partial r mm)) (\<lambda>_. each_operation (23 * mm + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(j, h). j \<le> mm \<and> list_represents h (bellman_ford_partial r j)"
        and E = "\<lambda>(j, h). 23 * (mm - j)" and B = "\<lambda>(j, h). j < mm" and cb = 1
        and cf = "\<lambda>_ _. 20"]])
  subgoal using h z by simp
  subgoal for st by (cases st) (simp add: less_op_spec less_op_spec')
  subgoal premises P for st
  proof -
    obtain j g where st: "st = (j, g)" by (cases st)
    have I: "j < mm" "list_represents g (bellman_ford_partial r j)" using P st by auto
    have sj: "sA ! j = csr_source off j" "j < length sA" using S I(1) by (auto simp: sources_invariant_def)
    have x: "csr_source off j < n" "dst ! j < n" using source_lt dst_V I(1) by auto
    have len: "length g = n" using I(2) by (simp add: list_represents_def)
    have ov: "g ! (sA ! j) + wt ! j \<in> sints 64"
      using bellman_ford_ovf[OF r I(1), of "csr_source off j"] list_represents_nth[OF I(2) x(1)] sj by simp
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF bellman_ford_body_spec[OF I(1) _ _ sj(2) ov]])
      using x len sj apply simp_all
      using bellman_ford_step_list_represents[OF I(2,1) sj(1)] I(1) by auto
  qed
  subgoal for st using z by (cases st) (auto intro!: each_operation_mono)
  done

lemma bellman_ford_pass_spec:
  assumes "r < n" "sources_invariant mm sA" "list_represents h ((J.bellman_ford_round ^^ r) (\<lambda>_. 0))"
  shows "bellman_ford_pass mm sA dst wt (r, h) \<le> SPEC (\<lambda>(r', h'). r' = Suc r \<and> list_represents h' ((J.bellman_ford_round ^^ Suc r) (\<lambda>_. 0)))
    (\<lambda>_. each_operation (23 * mm + 4))"
proof -
  have h: "list_represents h (bellman_ford_partial r 0)" using assms(3) by (simp add: bellman_ford_partial_0)
  have b: "r + 1 < word_bound" using assms n_lt' by simp
  show ?thesis
    unfolding bellman_ford_pass_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF bellman_ford_pass_loop[OF assms(1,2)]] gwp_SPEC_final[OF add_op_spec] gwp_case_prod)
    using b h apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: bellman_ford_partial_m)?\<close>)
    done
qed

lemma bellman_ford_prog_spec:
  assumes "sources_invariant mm sA"
  shows "bellman_ford_prog n mm sA dst wt \<le> SPEC (\<lambda>h. list_represents h J.bellman_ford) (\<lambda>_. each_operation ((23 * mm + 8) * n + 8))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(r, h). less_op r n) (bellman_ford_pass mm sA dst wt) (0, h0)
    \<le> SPEC (\<lambda>(r, h). list_represents h J.bellman_ford) (\<lambda>_. each_operation ((23 * mm + 7) * n + 3))"
    if "h0 = replicate n 0" for h0
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(r, h). r \<le> n \<and> list_represents h ((J.bellman_ford_round ^^ r) (\<lambda>_. 0))"
          and E = "\<lambda>(r, h). (23 * mm + 7) * (n - r)" and B = "\<lambda>(r, h). r < n" and cb = 1
          and cf = "\<lambda>_ _. 23 * mm + 4"]])
    subgoal using that by (simp add: list_represents_def)
    subgoal for st by (cases st) (simp add: less_op_spec less_op_spec')
    subgoal premises P for st
    proof -
      obtain r g where st: "st = (r, g)" by (cases st)
      have I: "r < n" "list_represents g ((J.bellman_ford_round ^^ r) (\<lambda>_. 0))" using P st by auto
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF bellman_ford_pass_spec[OF I(1) assms I(2)]])
        using I(1) by (auto simp: mult_diff_Suc)
    qed
    subgoal for st by (cases st) (auto simp: bellman_ford_rounds intro!: each_operation_mono)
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
  assumes S: "sources_invariant mm sA" and h: "list_represents h J.bellman_ford"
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
      have ov: "h ! (sA ! j) + wt ! j \<in> sints 64" using check_ovf[OF I(1)] hv by simp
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
    "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<le> int ((n + 1) * W)"
proof -
  have ok: "J.bellman_ford (dst ! i) \<le> J.bellman_ford (csr_source off i) + wt ! i"
    using J.bellman_ford_ok_iff N bellman_ford_ok_matrix_index i by blast
  have b: "int ((n + 1) * (n + 1) * W) < 2^62" by (rule int_lt_2_62[OF wok_nn])
  have c: "int ((n + 1) * W) \<le> int ((n + 1) * (n + 1) * W)"
    by (simp only: of_nat_le_iff) (intro mult_le_mono1; simp)
  have e: "int ((n + 1) * W) = int n * int W + int W" by (simp add: algebra_simps)
  note l = bellman_ford_lb[OF N, of "csr_source off i"] bellman_ford_lb[OF N, of "dst ! i"] bellman_ford_ub[of "csr_source off i"]
    bellman_ford_ub[of "dst ! i"] W_wt[OF i]
  have nw: "0 \<le> int n * int W" by simp
  have A: "- (2^62) \<le> wt ! i + J.bellman_ford (csr_source off i)" "wt ! i + J.bellman_ford (csr_source off i) \<le> 2^62"
    "- (2^62) \<le> wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i)"
    "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<le> 2^62"
    using l b c e nw by linarith+
  show "wt ! i + J.bellman_ford (csr_source off i) \<in> sints 64"
    "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<in> sints 64"
    using A by (simp_all only: sints64I)
  show "0 \<le> wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i)" using ok by simp
  show "wt ! i + J.bellman_ford (csr_source off i) - J.bellman_ford (dst ! i) \<le> int ((n + 1) * W)" using l e by linarith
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
definition johnson_out :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (int \<times> nat) option" where
  "johnson_out n out s t = (if out ! (1 + n * n + s * n + t) = 0 then None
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

definition johnson_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "johnson_prog n m offA dA wA = doN {
     sA \<leftarrow> source_prog n m offA;
     h \<leftarrow> bellman_ford_prog n m sA dA wA;
     ok \<leftarrow> check_prog m sA dA wA h;
     nn \<leftarrow> mul_op n n;
     a \<leftarrow> mul_op 2 nn;
     sz \<leftarrow> add_op a 1;
     out \<leftarrow> mop_array_new int64_assn 0 sz;
     MIf ok (doN {
       wl \<leftarrow> reweight_prog m sA dA wA h;
       mem \<leftarrow> prr_prog n m offA dA wl;
       output_prog n nn mem h out })
     (int_update out 0 1) }"

sepref_register output_body output_prog int_update johnson_prog

sepref_def int_update_impl is "uncurry2 int_update" :: "int64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a int64_assn\<^sup>k \<rightarrow>\<^sub>a int64_array_assn"
  unfolding int_update_def by sepref

sepref_def output_body_impl is "uncurry4 output_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a int64_array_assn"
  unfolding output_body_def arith_defs int_add_op_def int_sub_op_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def out_impl is "uncurry4 output_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>d \<rightarrow>\<^sub>a int64_array_assn"
  unfolding output_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def johnson_impl is "uncurry4 johnson_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a int64_array_assn"
  unfolding johnson_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref


subsection \<open>Correctness of the output and of the whole program\<close>

definition output_cell :: "nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list" where
  "output_cell n mem h i s t out = (let o1 = out[i + 1 + n * n := int (mem ! (22 + i + n * n))] in
     if mem ! (22 + i + n * n) = 0 then o1 else o1[i + 1 := int (mem ! (22 + i)) - h ! s + h ! t])"

context johnson_csr
begin

subsubsection \<open>PR\&R on the reweighted graph\<close>

lemma reweighted_weights_le: assumes "\<not> J.negative_cycle" "i < mm" shows "reweighted_weights ! i \<le> (n + 1) * W"
  using reweight_vals[OF assms] by (simp add: reweighted_weights_nth[OF assms(2)] nat_le_iff)

lemma max_weight_reweighted_weights: assumes "\<not> J.negative_cycle" shows "max_weight reweighted_weights \<le> (n + 1) * W"
  unfolding max_weight_def using reweighted_weights_le[OF assms] by (intro Max.boundedI) (auto simp: in_set_conv_nth)

lemma prr_reweighted_weights: assumes N: "\<not> J.negative_cycle" shows "prr_csr n off dst reweighted_weights"
proof -
  have "Suc n * max_weight reweighted_weights \<le> (n + 1) * ((n + 1) * W)" using mult_le_mono2[OF max_weight_reweighted_weights[OF N], of "Suc n"] by simp
  then have "Suc n * max_weight reweighted_weights < 2^62" using wok_nn by (simp add: algebra_simps)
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
  shows "a \<le> (n - 1) * ((n + 1) * W)"
proof -
  interpret P: prr_csr n off dst reweighted_weights by (rule prr_reweighted_weights[OF N])
  have "a \<le> (n - 1) * max_weight reweighted_weights" using P.delta_bound(1)[OF s] D by simp
  also have "\<dots> \<le> (n - 1) * ((n + 1) * W)" using max_weight_reweighted_weights[OF N] by (rule mult_le_mono2)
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
  then have a: "?a \<le> (n - 1) * ((n + 1) * W)" by (rule DW_bound[OF N st(1)])
  have "(n - 1) * ((n + 1) * W) + n * W \<le> (n + 1) * (n + 1) * W"
  proof -
    have "(n - 1) * ((n + 1) * W) \<le> n * ((n + 1) * W)" by (intro mult_le_mono1) simp
    then show ?thesis by (simp add: algebra_simps)
  qed
  then have "?a + n * W < 2^62" using a wok_nn by linarith
  then have b: "int ?a + int n * int W < 2^62" by (simp flip: of_nat_mult of_nat_add)
  have nw: "0 \<le> int n * int W" by simp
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

lemma output_invariant_johnson_out:
  assumes N: "\<not> J.negative_cycle" and A: "\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t"
    and OI: "output_invariant mem (n * n) out" and st: "s < n" "t < n"
  shows "johnson_out n out s t = weighted_graph.delta n (set ees) ww s t"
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
    then show ?thesis using True c(1) delta_DW[OF N, of s t] unfolding johnson_out_def i1 by simp
  next
    case False
    then have "DW s t = Some (mem ! (22 + ?k), mem ! (22 + ?k + n * n) - 1)" using D by (simp add: apsp_out_matrix_index)
    then show ?thesis using False c delta_DW[OF N, of s t] unfolding johnson_out_def i1 by simp
  qed
qed

subsubsection \<open>The whole program\<close>

definition johnson_result :: "int list \<Rightarrow> bool" where
  "johnson_result out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and> (out ! 0 = 1 \<longleftrightarrow> J.negative_cycle) \<and>
     (\<not> J.negative_cycle \<longrightarrow> (\<forall>s<n. \<forall>t<n. johnson_out n out s t = weighted_graph.delta n (set ees) ww s t))"

lemma int_update_spec: "i < length xs \<Longrightarrow> int_update xs i v \<le> SPEC (\<lambda>r. r = xs[i := v]) (\<lambda>_. each_operation 2)"
  unfolding int_update_def by (rule upd_spec)

lemma johnson_result_neg: "J.negative_cycle \<Longrightarrow> johnson_result ((replicate (2 * (n * n) + 1) 0)[0 := 1])"
  by (simp add: johnson_result_def)

lemma johnson_result_ok: "\<not> J.negative_cycle \<Longrightarrow> (\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t) \<Longrightarrow> output_invariant mem (n * n) out \<Longrightarrow> johnson_result out"
  using output_invariant_johnson_out unfolding johnson_result_def by (auto simp: output_invariant_def)

lemma johnson_prog_spec:
  "johnson_prog n mm off dst wt \<le> SPEC johnson_result (\<lambda>_. each_operation (3100 * ((n + 1) * (n + mm + 1))))"
proof -
  have nn: "n * n < word_bound" "2 * (n * n) < word_bound" "2 * (n * n) + 1 < word_bound" using nn_lt' by simp_all
  show ?thesis
    unfolding johnson_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF source_prog_spec] gwp_SPEC_final[OF bellman_ford_prog_spec]
        gwp_SPEC_final[OF check_prog_spec] gwp_SPEC_final[OF mul_op_spec] gwp_SPEC_final[OF add_op_spec]
        new_rule gwp_SPEC_final[OF reweight_prog_spec] gwp_SPEC_final[OF prr_prog_reweighted_weights]
        gwp_SPEC_final[OF output_prog_spec] gwp_SPEC_final[OF int_update_spec])
    using nn apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(rule Some_le_SomeI, rule each_operation_leI, uc_le, (simp add: algebra_simps; linarith?))?\<close>)
    apply (all \<open>(metis johnson_result_ok johnson_result_neg)\<close>)
    done
qed

end


subsection \<open>The end-to-end result\<close>

context johnson_csr
begin

text \<open>On a graph in CSR form with \<open>n\<close> vertices, \<open>m\<close> edges and signed weights, the
  LLVM code returns an array whose entry 0 is 1 exactly if the graph has a cycle of
  negative length; otherwise \<open>johnson_out\<close> reads the lexicographically least distance pair
  (length, number of edges) of every pair of vertices from it. It takes
  \<open>O(n (n + m))\<close> steps.\<close>
theorem johnson_impl_correct:
  "llvm_htriple
     ($each_operation (3100 * ((n + 1) * (n + mm + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)
     (johnson_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS out. \<up>(johnson_result out) ** int64_array_assn out r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)"
  apply (rule Z.ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule johnson_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using johnson_prog_spec unfolding SPEC_REST_emb'_conv .

text \<open>What \<open>johnson_result\<close> says, spelled out.\<close>
lemma johnson_result_iff:
  "johnson_result out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and>
     (out ! 0 = 1 \<longleftrightarrow> (\<exists>v d. weighted_graph.has_walk (set ees) ww v v d \<and> fst d < 0)) \<and>
     ((\<nexists>v d. weighted_graph.has_walk (set ees) ww v v d \<and> fst d < 0) \<longrightarrow>
       (\<forall>s<n. \<forall>t<n. johnson_out n out s t = weighted_graph.delta n (set ees) ww s t))"
  unfolding johnson_result_def J.negative_cycle_def by blast

end

declare
  source_in_impl_def[llvm_inline]
  source_out_impl_def[llvm_inline]
  source_impl_def[llvm_inline]
  bellman_ford_body_impl_def[llvm_inline]
  bellman_ford_pass_impl_def[llvm_inline]
  bellman_ford_impl_def[llvm_inline]
  check_body_impl_def[llvm_inline]
  check_impl_def[llvm_inline]
  reweight_body_impl_def[llvm_inline]
  reweight_impl_def[llvm_inline]
  output_body_impl_def[llvm_inline]
  out_impl_def[llvm_inline]
  int_update_impl_def[llvm_inline]
  prr_impl_def[llvm_inline]
  narray_free_def[llvm_inline]

export_llvm
  "prr_impl :: 64 word \<Rightarrow> 64 word \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr llM"
    is "int64_t *prr_apsp(int64_t, int64_t, int64_t*, int64_t*, int64_t*)"
  "johnson_impl :: 64 word \<Rightarrow> 64 word \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr llM"
    is "int64_t *prr_johnson(int64_t, int64_t, int64_t*, int64_t*, int64_t*)"
  file "../../../build/generated/prr.ll"

end
