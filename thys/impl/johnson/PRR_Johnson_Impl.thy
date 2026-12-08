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

abbreviation "si \<equiv> sint_assn' TYPE(64)"
abbreviation "ia \<equiv> array_assn si"

text \<open>Conversions between the two views of a 64 bit word. Both are the identity on
  the machine word; \<open>i2n\<close> needs a non-negative argument.\<close>
definition i2n :: "int \<Rightarrow> (nat, ecost) nrest" where "i2n i = RETURNT (nat i)"
definition n2i :: "nat \<Rightarrow> (int, ecost) nrest" where "n2i x = RETURNT (int x)"

lemma i2n_hnr[sepref_fr_rules]: "(\<lambda>x. return x, i2n) \<in> [\<lambda>i. 0 \<le> i]\<^sub>a si\<^sup>k \<rightarrow> sa"
  unfolding i2n_def
  apply sepref_to_hoare
  apply (simp add: sint_rel_def sint.rel_def snat_rel_def snat.rel_def in_br_conv)
  apply vcg'
  apply (auto simp: snat_def snat_invar_def word_msb_sint)
  done

lemma n2i_hnr[sepref_fr_rules]: "(\<lambda>x. return x, n2i) \<in> sa\<^sup>k \<rightarrow>\<^sub>a si"
  unfolding n2i_def
  apply sepref_to_hoare
  apply (simp add: sint_rel_def sint.rel_def snat_rel_def snat.rel_def in_br_conv)
  apply vcg'
  apply (auto simp: snat_def snat_invar_def word_msb_sint)
  done

sepref_register i2n n2i

definition addi :: "int \<Rightarrow> int \<Rightarrow> (int, ecost) nrest" where
  "addi a b = doN { ASSERT (a + b \<in> sints 64); SPECc2 ''add'' (+) a b }"
definition subi :: "int \<Rightarrow> int \<Rightarrow> (int, ecost) nrest" where
  "subi a b = doN { ASSERT (a - b \<in> sints 64); SPECc2 ''sub'' (-) a b }"
definition lti :: "int \<Rightarrow> int \<Rightarrow> (bool, ecost) nrest" where
  "lti a b = SPECc2 ''icmp_slt'' (<) a b"

lemmas int_defs = addi_def subi_def lti_def i2n_def n2i_def

lemma sints64I: "-(2^62) \<le> (x::int) \<Longrightarrow> x \<le> 2^62 \<Longrightarrow> x \<in> sints 64"
  by (simp add: sints_num)


subsection \<open>Abstract bounds\<close>

definition wabs :: "int list \<Rightarrow> nat" where
  "wabs ws = Max (insert 0 ((\<lambda>x. nat \<bar>x\<bar>) ` set ws))"

text \<open>Distances with natural-number weights, read as integers.\<close>
lemma delta_of_nat:
  fixes w1 :: "nat \<Rightarrow> nat \<Rightarrow> nat" and w2 :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes G: "prr_graph n E w1" and W: "\<And>x t. (x,t) \<in> E \<Longrightarrow> w2 x t = int (w1 x t)"
  shows "wgraph.delta n E w2 s v = map_option (\<lambda>d. (int (fst d), snd d)) (wgraph.delta n E w1 s v)"
proof -
  interpret G1: prr_graph n E w1 by (rule G)
  interpret G2: wgraph n E w2 .
  let ?f = "\<lambda>d::nat dp. (int (fst d), snd d)"
  have fwd: "G2.reach s v (?f d)" if "G1.reach s v d" for v d
    using that
  proof (induction rule: G1.reach.induct)
    case refl then show ?case using G2.reach.refl[of s] by simp
  next
    case (step x d t)
    have "G2.reach s t (?f d \<oplus> G2.edp x t)" by (rule G2.reach.step[OF step.IH step.hyps(2)])
    moreover have "?f d \<oplus> G2.edp x t = ?f (d \<oplus> G1.edp x t)"
      using W[OF step.hyps(2)] by (simp add: G1.edp_def G2.edp_def dpadd_def)
    ultimately show ?case by simp
  qed
  have bwd: "\<exists>d1. G1.reach s v d1 \<and> d = ?f d1" if "G2.reach s v d" for v d
    using that
  proof (induction rule: G2.reach.induct)
    case refl then show ?case using G1.reach.refl[of s] by (intro exI[of _ "(0,0)"]) simp
  next
    case (step x d t)
    then obtain d1 where d1: "G1.reach s x d1" "d = ?f d1" by blast
    have "G1.reach s t (d1 \<oplus> G1.edp x t)" by (rule G1.reach.step[OF d1(1) step.hyps(2)])
    moreover have "d \<oplus> G2.edp x t = ?f (d1 \<oplus> G1.edp x t)"
      using W[OF step.hyps(2)] d1(2) by (simp add: G1.edp_def G2.edp_def dpadd_def)
    ultimately show ?case by blast
  qed
  have mono: "mono ?f" by (auto intro!: monoI simp: less_eq_prod_def less_prod_def)
  have ex: "(\<exists>d. G2.reach s v d) \<longleftrightarrow> (\<exists>d. G1.reach s v d)" using fwd bwd by blast
  let ?S1 = "{d. G1.reach s v d \<and> snd d \<le> n}" and ?S2 = "{d. G2.reach s v d \<and> snd d \<le> n}"
  have S: "?S2 = ?f ` ?S1"
  proof (intro equalityI subsetI)
    fix d assume "d \<in> ?S2"
    then obtain d1 where "G1.reach s v d1" "d = ?f d1" "snd d \<le> n" using bwd by blast
    then show "d \<in> ?f ` ?S1" by force
  next
    fix d assume "d \<in> ?f ` ?S1"
    then show "d \<in> ?S2" using fwd by force
  qed
  show ?thesis
  proof (cases "\<exists>d. G1.reach s v d")
    case False then show ?thesis using ex by (simp add: G1.delta_def G2.delta_def)
  next
    case True
    then obtain d where "G1.reach s v d" by blast
    then obtain d' where "G1.reach s v d'" "snd d' \<le> n" using G1.reach_short by blast
    then have ne: "?S1 \<noteq> {}" by blast
    have "Min ?S2 = ?f (Min ?S1)"
      unfolding S using mono_Min_commute[OF mono G1.finite_reach_short ne] by simp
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
    and size_ok: "msize n (length dst) < 2^62"
    and weight_ok: "(n + 1) * (n * length dst + n + 1) * wabs wt < 2^62"
begin

abbreviation "mm \<equiv> length dst"
abbreviation "ees \<equiv> csr_edges off dst"
abbreviation "ww \<equiv> csr_w off dst wt"
abbreviation "W \<equiv> wabs wt"

text \<open>The structural facts about the CSR form, from the PR\&R locale with zero weights.\<close>
sublocale Z: prr_csr n off dst "replicate (length dst) 0"
  by unfold_locales
    (use size_ok in \<open>simp_all add: off_len off_0 off_mono off_n dst_V csr_distinct wmax_def set_replicate_conv_if\<close>)

sublocale J: jalgo n ees ww
  by unfold_locales (auto simp: csr_distinct dest: Z.es'_V)

lemma csr_w_nth_gen:
  fixes ws :: "'a::zero list"
  assumes "j < mm" shows "csr_w off dst ws (csr_src off j) (dst ! j) = ws ! j"
proof -
  have inset: "(csr_src off j, dst ! j) \<in> set ees" using assms by (auto simp: csr_edges_def)
  have "(LEAST i. i < mm \<and> ees ! i = (csr_src off j, dst ! j)) = j"
  proof (rule Least_equality)
    show "j < mm \<and> ees ! j = (csr_src off j, dst ! j)" using assms Z.es'_nth by simp
  next
    fix y assume "y < mm \<and> ees ! y = (csr_src off j, dst ! j)"
    then have "ees ! y = ees ! j" "y < mm" using Z.es'_nth assms by auto
    then show "j \<le> y" using nth_eq_iff_index_eq[OF csr_distinct] assms by simp
  qed
  then show ?thesis using inset by (simp add: csr_w_def)
qed

lemma ww_nth: "j < mm \<Longrightarrow> ww (csr_src off j) (dst ! j) = wt ! j"
  by (rule csr_w_nth_gen)

lemma ees_nth: "j < mm \<Longrightarrow> ees ! j = (csr_src off j, dst ! j)"
  by (rule Z.es'_nth)

lemma src_lt: "j < mm \<Longrightarrow> csr_src off j < n"
  using Z.src_props(1) by simp

lemma in_ees: "(x,t) \<in> set ees \<longleftrightarrow> (\<exists>j<mm. x = csr_src off j \<and> t = dst ! j)"
  by (auto simp: in_set_conv_nth ees_nth)

lemma W_wt: "j < mm \<Longrightarrow> \<bar>wt ! j\<bar> \<le> int W"
proof -
  assume j: "j < mm"
  have "nat \<bar>wt ! j\<bar> \<le> W" unfolding wabs_def using j wt_len by (intro Max_ge) auto
  then show ?thesis by linarith
qed

lemma W_ww: "(x,t) \<in> set ees \<Longrightarrow> \<bar>ww x t\<bar> \<le> int W"
  using W_wt ww_nth by (auto simp: in_ees)

lemma reach_lb: "J.reach u v d \<Longrightarrow> - (int (snd d) * int W) \<le> fst d"
proof (induction rule: J.reach.induct)
  case refl then show ?case by simp
next
  case (step x d t)
  have "- int W \<le> ww x t" using W_ww[OF step.hyps(2)] by linarith
  then show ?case using step.IH by (simp add: J.edp_def dpadd_def algebra_simps)
qed

lemma bf_lb: assumes "\<not> J.negcycle" shows "- (int n * int W) \<le> J.bf v"
proof -
  obtain u d where d: "J.reach u v d" "snd d \<le> n" "fst d \<le> J.bf v" using J.bf_lower[OF assms] by blast
  have "int (snd d) * int W \<le> int n * int W" using d(2) by (intro mult_right_mono) auto
  then show ?thesis using reach_lb[OF d(1)] d(3) by linarith
qed

lemma bf_ub: "J.bf v \<le> 0" by (rule J.bf_nonpos)

subsubsection \<open>Bounds during Bellman-Ford\<close>

lemma relax_lb:
  assumes "e \<in> set ees" "\<And>v. - C \<le> g v"
  shows "- (C + int W) \<le> J.bf_relax e g v"
proof -
  obtain x t where e: "e = (x,t)" by (cases e)
  have "- int W \<le> ww x t" using W_ww assms(1) e by force
  then show ?thesis using assms(2)[of x] assms(2)[of v] W_ww
    by (auto simp: J.bf_relax_def e)
qed

lemma fold_lb:
  "set l \<subseteq> set ees \<Longrightarrow> (\<And>v. - C \<le> g v) \<Longrightarrow> - (C + int (length l) * int W) \<le> fold J.bf_relax l g v"
proof (induction l arbitrary: g C)
  case Nil then show ?case by simp
next
  case (Cons e l)
  have s: "e \<in> set ees" "set l \<subseteq> set ees" using Cons.prems(1) by auto
  have "\<And>v. - (C + int W) \<le> J.bf_relax e g v" using relax_lb[OF s(1)] Cons.prems(2) by blast
  from Cons.IH[OF s(2) this] show ?case by (simp add: algebra_simps)
qed

definition hr :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "hr r j = fold J.bf_relax (take j ees) ((J.bf_round ^^ r) (\<lambda>_. 0))"

lemma rounds_lb: "- (int r * int mm * int W) \<le> (J.bf_round ^^ r) (\<lambda>_. 0) v"
proof (induction r arbitrary: v)
  case 0 then show ?case by simp
next
  case (Suc r)
  have e: "(J.bf_round ^^ Suc r) (\<lambda>_. 0) = fold J.bf_relax ees ((J.bf_round ^^ r) (\<lambda>_. 0))"
    using J.bf_round_def[of "(J.bf_round ^^ r) (\<lambda>_. 0)"] by simp
  have "- (int r * int mm * int W + int (length ees) * int W) \<le> fold J.bf_relax ees ((J.bf_round ^^ r) (\<lambda>_. 0)) v"
    using fold_lb[of ees "int r * int mm * int W"] Suc by simp
  then show ?case unfolding e by (simp add: algebra_simps)
qed

lemma rounds_ub: "(J.bf_round ^^ r) (\<lambda>_. 0) v \<le> 0"
  using J.bf_le_0_le[OF J.bf_le_rounds] .

lemma hr_lb: "j \<le> mm \<Longrightarrow> - (int (r * mm + j) * int W) \<le> hr r j v"
proof -
  assume j: "j \<le> mm"
  have "- (int r * int mm * int W + int (length (take j ees)) * int W) \<le> hr r j v"
    unfolding hr_def by (rule fold_lb) (auto dest: in_set_takeD intro: rounds_lb)
  then show ?thesis using j by (simp add: algebra_simps)
qed

lemma hr_ub: "hr r j v \<le> 0"
  unfolding hr_def using J.fold_bf_relax_le rounds_ub order_trans by metis

lemma hr_0: "hr r 0 = (J.bf_round ^^ r) (\<lambda>_. 0)"
  by (simp add: hr_def)

lemma hr_m: "hr r mm = (J.bf_round ^^ Suc r) (\<lambda>_. 0)"
  using J.bf_round_def[of "(J.bf_round ^^ r) (\<lambda>_. 0)"] by (simp add: hr_def)

lemma hr_Suc: "j < mm \<Longrightarrow> hr r (Suc j) = J.bf_relax (csr_src off j, dst ! j) (hr r j)"
  by (simp add: hr_def take_Suc_conv_app_nth ees_nth)

lemma bf_rounds: "J.bf = (J.bf_round ^^ n) (\<lambda>_. 0)"
  by (simp add: J.bf_def)

lemma bf_lb_all: "- (int n * int mm * int W) \<le> J.bf v"
  using rounds_lb by (simp add: bf_rounds)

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

lemma bf_ovf:
  assumes "r < n" "j < mm"
  shows "hr r j v + wt ! j \<in> sints 64"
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
  then show ?thesis using hr_lb[of j r v] hr_ub[of r j v] W_wt[OF assms(2)] b assms
    by (intro sints64I) linarith+
qed

lemma chk_ovf: "j < mm \<Longrightarrow> J.bf v + wt ! j \<in> sints 64"
proof -
  assume j: "j < mm"
  have "(n * mm) * W + W < 2^62" using wok_nm by (simp add: algebra_simps)
  then have b: "int n * int mm * int W + int W < 2^62"
    by (simp flip: of_nat_mult of_nat_add)
  show ?thesis using bf_lb_all[of v] bf_ub[of v] W_wt[OF j] b
    by (intro sints64I) linarith+
qed

subsubsection \<open>Lists representing potentials\<close>

definition lrel :: "int list \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> bool" where
  "lrel h f \<longleftrightarrow> length h = n \<and> (\<forall>v<n. h ! v = f v)"

lemma lrel_nth: "lrel h f \<Longrightarrow> v < n \<Longrightarrow> h ! v = f v"
  and lrel_len: "lrel h f \<Longrightarrow> length h = n"
  by (simp_all add: lrel_def)

lemma relax_T:
  assumes "lrel h f" "j < mm" "f (csr_src off j) + wt ! j < f (dst ! j)"
  shows "lrel (h[dst ! j := f (csr_src off j) + wt ! j]) (J.bf_relax (csr_src off j, dst ! j) f)"
  using assms dst_V[OF assms(2)] ww_nth[OF assms(2)]
  by (auto simp: lrel_def J.bf_relax_def nth_list_update)

lemma relax_F:
  assumes "lrel h f" "j < mm" "\<not> f (csr_src off j) + wt ! j < f (dst ! j)"
  shows "lrel h (J.bf_relax (csr_src off j, dst ! j) f)"
  using assms ww_nth[OF assms(2)] by (auto simp: lrel_def J.bf_relax_def)

lemma bf_ok_idx: "J.bf_ok g \<longleftrightarrow> (\<forall>i<mm. g (dst ! i) \<le> g (csr_src off i) + wt ! i)"
proof
  assume A: "J.bf_ok g"
  show "\<forall>i<mm. g (dst ! i) \<le> g (csr_src off i) + wt ! i"
  proof (intro allI impI)
    fix i assume i: "i < mm"
    have "ees ! i \<in> set ees" using i by simp
    then show "g (dst ! i) \<le> g (csr_src off i) + wt ! i"
      using A ees_nth[OF i] ww_nth[OF i] unfolding J.bf_ok_def by fastforce
  qed
qed (auto simp: J.bf_ok_def in_set_conv_nth ees_nth ww_nth)

end


subsection \<open>Programs\<close>

text \<open>The source vertex of every edge, from the CSR offsets.\<close>
definition src_in :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "src_in x st = (case st of (j, sA) \<Rightarrow> doN {
     sA \<leftarrow> mop_array_upd sA j x;
     j \<leftarrow> addc j 1;
     RETURNT (j, sA) })"

definition src_out :: "nat list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "src_out offA st = (case st of (x, sA) \<Rightarrow> doN {
     b \<leftarrow> mop_array_nth offA x;
     x1 \<leftarrow> addc x 1;
     e \<leftarrow> mop_array_nth offA x1;
     (j, sA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, sA). ltc j e) (src_in x) (b, sA);
     RETURNT (x1, sA) })"

definition src_c :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "src_c n m offA = doN {
     sA \<leftarrow> mop_array_new sa 0 m;
     (x, sA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, sA). ltc x n) (src_out offA) (0, sA);
     RETURNT sA }"

text \<open>Bellman-Ford: \<open>n\<close> rounds, each relaxing all edges in CSR order.\<close>
definition bf_body :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> int list \<Rightarrow> (nat \<times> int list, ecost) nrest" where
  "bf_body sA dA wA st = (case st of (j, h) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth sA j;
     t \<leftarrow> mop_array_nth dA j;
     wv \<leftarrow> mop_array_nth wA j;
     hx \<leftarrow> mop_array_nth h x;
     ht \<leftarrow> mop_array_nth h t;
     nv \<leftarrow> addi hx wv;
     b \<leftarrow> lti nv ht;
     h \<leftarrow> MIf b (mop_array_upd h t nv) (RETURNT h);
     j \<leftarrow> addc j 1;
     RETURNT (j, h) })"

definition bf_pass :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> int list \<Rightarrow> (nat \<times> int list, ecost) nrest" where
  "bf_pass m sA dA wA st = (case st of (r, h) \<Rightarrow> doN {
     (j, h) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, h). ltc j m) (bf_body sA dA wA) (0, h);
     r \<leftarrow> addc r 1;
     RETURNT (r, h) })"

definition bf_c :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "bf_c n m sA dA wA = doN {
     h \<leftarrow> mop_array_new si 0 n;
     (r, h) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(r, h). ltc r n) (bf_pass m sA dA wA) (0, h);
     RETURNT h }"

text \<open>Checking the potential: \<open>True\<close> iff no edge can be relaxed any more.\<close>
definition chk_body :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<times> bool \<Rightarrow> (nat \<times> bool, ecost) nrest" where
  "chk_body sA dA wA h st = (case st of (j, ok) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth sA j;
     t \<leftarrow> mop_array_nth dA j;
     wv \<leftarrow> mop_array_nth wA j;
     hx \<leftarrow> mop_array_nth h x;
     ht \<leftarrow> mop_array_nth h t;
     nv \<leftarrow> addi hx wv;
     b \<leftarrow> lti nv ht;
     ok \<leftarrow> MIf b (RETURNT False) (RETURNT ok);
     j \<leftarrow> addc j 1;
     RETURNT (j, ok) })"

definition chk_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (bool, ecost) nrest" where
  "chk_c m sA dA wA h = doN {
     (j, ok) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, ok). ltc j m) (chk_body sA dA wA h) (0, True);
     RETURNT ok }"

text \<open>Reweighting: \<open>w x t + h x - h t\<close>, a natural number for a feasible potential.\<close>
definition rw_body :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "rw_body sA dA wA h st = (case st of (j, wl) \<Rightarrow> doN {
     x \<leftarrow> mop_array_nth sA j;
     t \<leftarrow> mop_array_nth dA j;
     wv \<leftarrow> mop_array_nth wA j;
     hx \<leftarrow> mop_array_nth h x;
     ht \<leftarrow> mop_array_nth h t;
     a \<leftarrow> addi wv hx;
     c \<leftarrow> subi a ht;
     ASSERT (0 \<le> c);
     c \<leftarrow> i2n c;
     wl \<leftarrow> mop_array_upd wl j c;
     j \<leftarrow> addc j 1;
     RETURNT (j, wl) })"

definition rw_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (nat list, ecost) nrest" where
  "rw_c m sA dA wA h = doN {
     wl \<leftarrow> mop_array_new sa 0 m;
     (j, wl) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, wl). ltc j m) (rw_body sA dA wA h) (0, wl);
     RETURNT wl }"

sepref_register src_in src_out src_c bf_body bf_pass bf_c chk_body chk_c rw_body rw_c

sepref_def src_in_impl is "uncurry src_in" :: "sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding src_in_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def src_out_impl is "uncurry src_out" :: "ma\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding src_out_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def src_impl is "uncurry2 src_c" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding src_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bf_body_impl is "uncurry3 bf_body" :: "ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ia)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ia"
  unfolding bf_body_def arith_defs addi_def lti_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bf_pass_impl is "uncurry4 bf_pass" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ia)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ia"
  unfolding bf_pass_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bf_impl is "uncurry4 bf_c" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k \<rightarrow>\<^sub>a ia"
  unfolding bf_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

sepref_def chk_body_impl is "uncurry4 chk_body" :: "ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a (sa \<times>\<^sub>a bool1_assn)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a bool1_assn"
  unfolding chk_body_def arith_defs addi_def lti_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def chk_impl is "uncurry4 chk_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a ia\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding chk_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rw_body_impl is "uncurry4 rw_body" :: "ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding rw_body_def arith_defs addi_def subi_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

sepref_def rw_impl is "uncurry4 rw_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a ia\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding rw_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref


subsection \<open>Specifications of the phases\<close>

context johnson_csr
begin

lemma ltc_spec': "ltc a b \<le> SPEC (\<lambda>r. r = (a < b)) (\<lambda>_. Uc (Suc 0))"
  using ltc_spec by simp

lemma mm_le_msize: "mm < msize n mm" using Z.msize_eq by simp
lemma mm_lt: "mm < MAXW" using mm_le_msize Z.msize_lt by linarith
lemma n_lt': "n + 1 < MAXW" using Z.msize_eq Z.msize_lt by linarith
lemma nn_lt': "1 + 2 * (n * n) < MAXW" using Z.msize_eq Z.msize_lt by linarith

subsubsection \<open>Source vertices\<close>

definition srcInv :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "srcInv k sA \<longleftrightarrow> length sA = mm \<and> (\<forall>i<k. sA ! i = csr_src off i)"

lemma src_in_spec:
  assumes "j < length sA" "j + 1 < MAXW"
  shows "src_in x (j, sA) \<le> SPEC (\<lambda>(j', sA'). j' = Suc j \<and> sA' = sA[j := x]) (\<lambda>_. Uc 5)"
  unfolding src_in_def SPEC_def arith_defs
  apply (spec_vcg rules: upd_rule)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: )?\<close>)
  done

lemma src_in_loop:
  assumes x: "x < n" and b: "b = off ! x" and e: "e = off ! Suc x" and S: "srcInv b sA"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, sA). ltc j e) (src_in x) (b, sA)
    \<le> SPEC (\<lambda>(j, sA'). srcInv (off ! Suc x) sA') (\<lambda>_. Uc (8 * (off ! Suc x - off ! x) + 3))"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(j, sA). off ! x \<le> j \<and> j \<le> off ! Suc x \<and> srcInv j sA"
        and E = "\<lambda>(j, sA). 8 * (off ! Suc x - j)" and B = "\<lambda>(j, sA). j < off ! Suc x" and cb = 1
        and cf = "\<lambda>_ _. 5"]])
  subgoal using x b S off_mono by auto
  subgoal for st using e by (cases st) (simp add: ltc_spec ltc_spec')
  subgoal premises P for st
  proof -
    obtain j s where st: "st = (j, s)" by (cases st)
    have I: "off ! x \<le> j" "srcInv j s" "j < off ! Suc x" using P st by auto
    have jm: "j < mm" using I(3) Z.off_le_m[of "Suc x"] x by simp
    have c: "csr_src off j = x" using Z.src_eqI[OF x I(1,3)] .
    have up: "srcInv (Suc j) (s[j := x])"
      using I(2) jm c by (auto simp: srcInv_def nth_list_update less_Suc_eq)
    have l: "j < length s" using I(2) jm by (simp add: srcInv_def)
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF src_in_spec[OF l]])
      using jm mm_lt up I by auto
  qed
  subgoal for st using b by (cases st) (auto intro!: Uc_mono)
  done

lemma src_out_spec:
  assumes "x < n" "srcInv (off ! x) sA"
  shows "src_out off (x, sA) \<le> SPEC (\<lambda>(x', sA'). x' = Suc x \<and> srcInv (off ! Suc x) sA')
    (\<lambda>_. Uc (8 * (off ! Suc x - off ! x) + 10))"
proof -
  have a: "x + 1 < length off" "x < length off" using assms off_len by simp_all
  have b: "x + 1 < MAXW" using assms n_lt' by simp
  show ?thesis
    unfolding src_out_def SPEC_def
    apply (spec_vcg rules: nth_rule gwp_SPEC_final[OF src_in_loop] gwp_SPEC_final[OF addc_spec] gwp_case_prod)
    using assms a b apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma src_c_spec: "src_c n mm off \<le> SPEC (\<lambda>sA. srcInv mm sA) (\<lambda>_. Uc (13 * n + 9 * mm + 8))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, sA). ltc x n) (src_out off) (0, sA0)
    \<le> SPEC (\<lambda>(x, sA). srcInv mm sA) (\<lambda>_. Uc (13 * n + 8 * mm + 3))"
    if "sA0 = replicate mm 0" for sA0
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(x, sA). x \<le> n \<and> srcInv (off ! x) sA"
          and E = "\<lambda>(x, sA). 13 * (n - x) + 8 * (mm - off ! x)" and B = "\<lambda>(x, sA). x < n" and cb = 1
          and cf = "\<lambda>s _. 8 * (off ! Suc (fst s) - off ! fst s) + 10"]])
    subgoal using that off_0 by (simp add: srcInv_def)
    subgoal for st by (cases st) (simp add: ltc_spec ltc_spec')
    subgoal premises P for st
    proof -
      obtain x s where st: "st = (x, s)" by (cases st)
      have I: "x < n" "srcInv (off ! x) s" using P st by auto
      have o: "off ! x \<le> off ! Suc x" "off ! Suc x \<le> mm" using off_mono[OF I(1)] Z.off_le_m[of "Suc x"] I(1)
        by simp_all
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF src_out_spec[OF I]])
        using I o by auto
    qed
    subgoal for st using off_n by (cases st) (auto intro!: Uc_mono)
    done
  show ?thesis
    unfolding src_c_def SPEC_def
    apply (spec_vcg rules: new_rule gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

subsubsection \<open>Bellman-Ford\<close>

definition bstep :: "nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list" where
  "bstep sA h j = (if h ! (sA ! j) + wt ! j < h ! (dst ! j)
     then h[dst ! j := h ! (sA ! j) + wt ! j] else h)"

lemma bf_body_spec:
  assumes "j < mm" "sA ! j < length h" "dst ! j < length h" "j < length sA"
    "h ! (sA ! j) + wt ! j \<in> sints 64"
  shows "bf_body sA dst wt (j, h) \<le> SPEC (\<lambda>(j', h'). j' = Suc j \<and> h' = bstep sA h j) (\<lambda>_. Uc 20)"
proof -
  have b: "j + 1 < MAXW" using assms mm_lt by simp
  show ?thesis
    unfolding bf_body_def SPEC_def arith_defs addi_def lti_def
    apply (spec_vcg rules: nth_rule upd_rule)
    using assms b wt_len apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: bstep_def)?\<close>)
    done
qed

lemma bstep_lrel:
  assumes "lrel h (hr r j)" "j < mm" "sA ! j = csr_src off j"
  shows "lrel (bstep sA h j) (hr r (Suc j))"
proof -
  have x: "csr_src off j < n" "dst ! j < n" using src_lt dst_V assms(2) by auto
  have e: "h ! (sA ! j) = hr r j (csr_src off j)" "h ! (dst ! j) = hr r j (dst ! j)"
    using lrel_nth[OF assms(1)] x assms(3) by auto
  show ?thesis
    using relax_T[OF assms(1,2)] relax_F[OF assms(1,2)] e
    by (cases "hr r j (csr_src off j) + wt ! j < hr r j (dst ! j)") (auto simp: bstep_def hr_Suc[OF assms(2)] assms(3))
qed

lemma bf_pass_loop:
  assumes r: "r < n" and S: "srcInv mm sA" and h: "lrel h0 (hr r 0)" and z: "z = 0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, h). ltc j mm) (bf_body sA dst wt) (z, h0)
    \<le> SPEC (\<lambda>(j, h). lrel h (hr r mm)) (\<lambda>_. Uc (23 * mm + 3))"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(j, h). j \<le> mm \<and> lrel h (hr r j)"
        and E = "\<lambda>(j, h). 23 * (mm - j)" and B = "\<lambda>(j, h). j < mm" and cb = 1
        and cf = "\<lambda>_ _. 20"]])
  subgoal using h z by simp
  subgoal for st by (cases st) (simp add: ltc_spec ltc_spec')
  subgoal premises P for st
  proof -
    obtain j g where st: "st = (j, g)" by (cases st)
    have I: "j < mm" "lrel g (hr r j)" using P st by auto
    have sj: "sA ! j = csr_src off j" "j < length sA" using S I(1) by (auto simp: srcInv_def)
    have x: "csr_src off j < n" "dst ! j < n" using src_lt dst_V I(1) by auto
    have len: "length g = n" using I(2) by (simp add: lrel_def)
    have ov: "g ! (sA ! j) + wt ! j \<in> sints 64"
      using bf_ovf[OF r I(1), of "csr_src off j"] lrel_nth[OF I(2) x(1)] sj by simp
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF bf_body_spec[OF I(1) _ _ sj(2) ov]])
      using x len sj apply simp_all
      using bstep_lrel[OF I(2,1) sj(1)] I(1) by auto
  qed
  subgoal for st using z by (cases st) (auto intro!: Uc_mono)
  done

lemma bf_pass_spec:
  assumes "r < n" "srcInv mm sA" "lrel h ((J.bf_round ^^ r) (\<lambda>_. 0))"
  shows "bf_pass mm sA dst wt (r, h) \<le> SPEC (\<lambda>(r', h'). r' = Suc r \<and> lrel h' ((J.bf_round ^^ Suc r) (\<lambda>_. 0)))
    (\<lambda>_. Uc (23 * mm + 4))"
proof -
  have h: "lrel h (hr r 0)" using assms(3) by (simp add: hr_0)
  have b: "r + 1 < MAXW" using assms n_lt' by simp
  show ?thesis
    unfolding bf_pass_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF bf_pass_loop[OF assms(1,2)]] gwp_SPEC_final[OF addc_spec] gwp_case_prod)
    using b h apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: hr_m)?\<close>)
    done
qed

lemma bf_c_spec:
  assumes "srcInv mm sA"
  shows "bf_c n mm sA dst wt \<le> SPEC (\<lambda>h. lrel h J.bf) (\<lambda>_. Uc ((23 * mm + 8) * n + 8))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(r, h). ltc r n) (bf_pass mm sA dst wt) (0, h0)
    \<le> SPEC (\<lambda>(r, h). lrel h J.bf) (\<lambda>_. Uc ((23 * mm + 7) * n + 3))"
    if "h0 = replicate n 0" for h0
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(r, h). r \<le> n \<and> lrel h ((J.bf_round ^^ r) (\<lambda>_. 0))"
          and E = "\<lambda>(r, h). (23 * mm + 7) * (n - r)" and B = "\<lambda>(r, h). r < n" and cb = 1
          and cf = "\<lambda>_ _. 23 * mm + 4"]])
    subgoal using that by (simp add: lrel_def)
    subgoal for st by (cases st) (simp add: ltc_spec ltc_spec')
    subgoal premises P for st
    proof -
      obtain r g where st: "st = (r, g)" by (cases st)
      have I: "r < n" "lrel g ((J.bf_round ^^ r) (\<lambda>_. 0))" using P st by auto
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF bf_pass_spec[OF I(1) assms I(2)]])
        using I(1) by (auto simp: mult_diff_Suc)
    qed
    subgoal for st by (cases st) (auto simp: bf_rounds intro!: Uc_mono)
    done
  show ?thesis
    unfolding bf_c_def SPEC_def
    apply (spec_vcg rules: new_rule gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: algebra_simps)?\<close>)
    done
qed

subsubsection \<open>The check\<close>

lemma chk_body_spec:
  assumes "j < mm" "sA ! j < length h" "dst ! j < length h" "j < length sA"
    "h ! (sA ! j) + wt ! j \<in> sints 64"
  shows "chk_body sA dst wt h (j, ok) \<le> SPEC (\<lambda>(j', ok'). j' = Suc j \<and>
      ok' = (ok \<and> \<not> h ! (sA ! j) + wt ! j < h ! (dst ! j))) (\<lambda>_. Uc 16)"
proof -
  have b: "j + 1 < MAXW" using assms mm_lt by simp
  show ?thesis
    unfolding chk_body_def SPEC_def arith_defs addi_def lti_def
    apply (spec_vcg rules: nth_rule)
    using assms b wt_len apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma chk_c_spec:
  assumes S: "srcInv mm sA" and h: "lrel h J.bf"
  shows "chk_c mm sA dst wt h \<le> SPEC (\<lambda>ok. ok \<longleftrightarrow> \<not> J.negcycle) (\<lambda>_. Uc (19 * mm + 3))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, ok). ltc j mm) (chk_body sA dst wt h) (0, True)
    \<le> SPEC (\<lambda>(j, ok). ok \<longleftrightarrow> \<not> J.negcycle) (\<lambda>_. Uc (19 * mm + 3))"
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(j, ok). j \<le> mm \<and> (ok \<longleftrightarrow> (\<forall>i<j. J.bf (dst ! i) \<le> J.bf (csr_src off i) + wt ! i))"
          and E = "\<lambda>(j, ok). 19 * (mm - j)" and B = "\<lambda>(j, ok). j < mm" and cb = 1
          and cf = "\<lambda>_ _. 16"]])
    subgoal by simp
    subgoal for st by (cases st) (simp add: ltc_spec ltc_spec')
    subgoal premises P for st
    proof -
      obtain j ok where st: "st = (j, ok)" by (cases st)
      have I: "j < mm" "ok \<longleftrightarrow> (\<forall>i<j. J.bf (dst ! i) \<le> J.bf (csr_src off i) + wt ! i)"
        using P st by auto
      have sj: "sA ! j = csr_src off j" "j < length sA" using S I(1) by (auto simp: srcInv_def)
      have x: "csr_src off j < n" "dst ! j < n" using src_lt dst_V I(1) by auto
      have len: "length h = n" using h by (simp add: lrel_def)
      have hv: "h ! (sA ! j) = J.bf (csr_src off j)" "h ! (dst ! j) = J.bf (dst ! j)"
        using lrel_nth[OF h] x sj by auto
      have ov: "h ! (sA ! j) + wt ! j \<in> sints 64" using chk_ovf[OF I(1)] hv by simp
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF chk_body_spec[OF I(1) _ _ sj(2) ov]])
        using x len sj apply simp_all
        using I hv by (auto simp: less_Suc_eq not_less)
    qed
    subgoal premises P for st
    proof -
      obtain j ok where st: "st = (j, ok)" by (cases st)
      have K: "(\<forall>i<mm. J.bf (dst ! i) \<le> J.bf (csr_src off i) + wt ! i) \<longleftrightarrow> \<not> J.negcycle"
        using bf_ok_idx J.bf_ok_iff by blast
      have "j = mm" "ok \<longleftrightarrow> (\<forall>i<mm. J.bf (dst ! i) \<le> J.bf (csr_src off i) + wt ! i)"
        using P st by auto
      then show ?thesis using K st by (auto intro!: Uc_mono)
    qed
    done
  show ?thesis
    unfolding chk_c_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

subsubsection \<open>Reweighting\<close>

definition rwl :: "nat list" where
  "rwl = map (\<lambda>i. nat (wt ! i + J.bf (csr_src off i) - J.bf (dst ! i))) [0..<mm]"

lemma rwl_len[simp]: "length rwl = mm" by (simp add: rwl_def)

lemma rwl_nth: "i < mm \<Longrightarrow> rwl ! i = nat (wt ! i + J.bf (csr_src off i) - J.bf (dst ! i))"
  by (simp add: rwl_def)

lemma rw_vals:
  assumes N: "\<not> J.negcycle" and i: "i < mm"
  shows "wt ! i + J.bf (csr_src off i) \<in> sints 64"
    "wt ! i + J.bf (csr_src off i) - J.bf (dst ! i) \<in> sints 64"
    "0 \<le> wt ! i + J.bf (csr_src off i) - J.bf (dst ! i)"
    "wt ! i + J.bf (csr_src off i) - J.bf (dst ! i) \<le> int ((n + 1) * W)"
proof -
  have ok: "J.bf (dst ! i) \<le> J.bf (csr_src off i) + wt ! i"
    using J.bf_ok_iff N bf_ok_idx i by blast
  have b: "int ((n + 1) * (n + 1) * W) < 2^62" by (rule int_lt_2_62[OF wok_nn])
  have c: "int ((n + 1) * W) \<le> int ((n + 1) * (n + 1) * W)"
    by (simp only: of_nat_le_iff) (intro mult_le_mono1; simp)
  have e: "int ((n + 1) * W) = int n * int W + int W" by (simp add: algebra_simps)
  note l = bf_lb[OF N, of "csr_src off i"] bf_lb[OF N, of "dst ! i"] bf_ub[of "csr_src off i"]
    bf_ub[of "dst ! i"] W_wt[OF i]
  have nw: "0 \<le> int n * int W" by simp
  have A: "- (2^62) \<le> wt ! i + J.bf (csr_src off i)" "wt ! i + J.bf (csr_src off i) \<le> 2^62"
    "- (2^62) \<le> wt ! i + J.bf (csr_src off i) - J.bf (dst ! i)"
    "wt ! i + J.bf (csr_src off i) - J.bf (dst ! i) \<le> 2^62"
    using l b c e nw by linarith+
  show "wt ! i + J.bf (csr_src off i) \<in> sints 64"
    "wt ! i + J.bf (csr_src off i) - J.bf (dst ! i) \<in> sints 64"
    using A by (simp_all only: sints64I)
  show "0 \<le> wt ! i + J.bf (csr_src off i) - J.bf (dst ! i)" using ok by simp
  show "wt ! i + J.bf (csr_src off i) - J.bf (dst ! i) \<le> int ((n + 1) * W)" using l e by linarith
qed

lemma rw_body_spec:
  assumes "j < mm" "sA ! j < length h" "dst ! j < length h" "j < length sA" "j < length wl"
    "wt ! j + h ! (sA ! j) \<in> sints 64" "wt ! j + h ! (sA ! j) - h ! (dst ! j) \<in> sints 64"
    "0 \<le> wt ! j + h ! (sA ! j) - h ! (dst ! j)"
  shows "rw_body sA dst wt h (j, wl) \<le> SPEC (\<lambda>(j', wl'). j' = Suc j \<and>
      wl' = wl[j := nat (wt ! j + h ! (sA ! j) - h ! (dst ! j))]) (\<lambda>_. Uc 16)"
proof -
  have b: "j + 1 < MAXW" using assms mm_lt by simp
  show ?thesis
    unfolding rw_body_def SPEC_def arith_defs addi_def subi_def i2n_def
    apply (spec_vcg rules: nth_rule upd_rule)
    using assms b wt_len apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma rw_c_spec:
  assumes S: "srcInv mm sA" and h: "lrel h J.bf" and N: "\<not> J.negcycle"
  shows "rw_c mm sA dst wt h \<le> SPEC (\<lambda>wl. wl = rwl) (\<lambda>_. Uc (20 * mm + 8))"
proof -
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, wl). ltc j mm) (rw_body sA dst wt h) (0, wl0)
    \<le> SPEC (\<lambda>(j, wl). wl = rwl) (\<lambda>_. Uc (19 * mm + 3))"
    if "wl0 = replicate mm 0" for wl0
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(j, wl). j \<le> mm \<and> length wl = mm \<and> (\<forall>i<j. wl ! i = rwl ! i)"
          and E = "\<lambda>(j, wl). 19 * (mm - j)" and B = "\<lambda>(j, wl). j < mm" and cb = 1
          and cf = "\<lambda>_ _. 16"]])
    subgoal using that by simp
    subgoal for st by (cases st) (simp add: ltc_spec ltc_spec')
    subgoal premises P for st
    proof -
      obtain j wl where st: "st = (j, wl)" by (cases st)
      have I: "j < mm" "length wl = mm" "\<forall>i<j. wl ! i = rwl ! i" using P st by auto
      have sj: "sA ! j = csr_src off j" "j < length sA" using S I(1) by (auto simp: srcInv_def)
      have x: "csr_src off j < n" "dst ! j < n" using src_lt dst_V I(1) by auto
      have len: "length h = n" using h by (simp add: lrel_def)
      have hv: "h ! (sA ! j) = J.bf (csr_src off j)" "h ! (dst ! j) = J.bf (dst ! j)"
        using lrel_nth[OF h] x sj by auto
      note V = rw_vals[OF N I(1)]
      have up: "\<forall>i<Suc j. wl[j := nat (wt ! j + h ! (sA ! j) - h ! (dst ! j))] ! i = rwl ! i"
        using I hv by (auto simp: nth_list_update less_Suc_eq rwl_nth)
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF rw_body_spec[OF I(1) _ _ sj(2)]])
        using x len sj I(2) hv V apply simp_all
        using I up by auto
    qed
    subgoal for st by (cases st) (auto intro!: Uc_mono nth_equalityI)
    done
  show ?thesis
    unfolding rw_c_def SPEC_def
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
definition jout :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (int \<times> nat) option" where
  "jout n out s t = (if out ! (1 + n * n + s * n + t) = 0 then None
     else Some (out ! (1 + s * n + t), nat (out ! (1 + n * n + s * n + t)) - 1))"

definition out_body :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<times> nat \<times> nat \<times> int list
    \<Rightarrow> (nat \<times> nat \<times> nat \<times> int list, ecost) nrest" where
  "out_body n nn mem h st = (case st of (i, s, t, out) \<Rightarrow> doN {
     p \<leftarrow> addc 22 i;
     dv \<leftarrow> mop_array_nth mem p;
     q \<leftarrow> addc p nn;
     hv \<leftarrow> mop_array_nth mem q;
     i1 \<leftarrow> addc i 1;
     oi \<leftarrow> addc i1 nn;
     hvi \<leftarrow> n2i hv;
     out \<leftarrow> mop_array_upd out oi hvi;
     z \<leftarrow> eqc hv 0;
     out \<leftarrow> MIf z (RETURNT out) (doN {
       hs \<leftarrow> mop_array_nth h s;
       ht \<leftarrow> mop_array_nth h t;
       dvi \<leftarrow> n2i dv;
       a \<leftarrow> subi dvi hs;
       c \<leftarrow> addi a ht;
       mop_array_upd out i1 c });
     t1 \<leftarrow> addc t 1;
     e \<leftarrow> eqc t1 n;
     (s, t) \<leftarrow> MIf e (doN { s1 \<leftarrow> addc s 1; RETURNT (s1, 0) }) (RETURNT (s, t1));
     RETURNT (i1, s, t, out) })"

definition out_c :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "out_c n nn mem h out = doN {
     (i, s, t, out) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s, t, out). ltc i nn) (out_body n nn mem h) (0, 0, 0, out);
     RETURNT out }"

text \<open>An update with a constant index goes through a function call.\<close>
definition iupd :: "int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (int list, ecost) nrest" where
  "iupd out i v = mop_array_upd out i v"

definition johnson_c :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "johnson_c n m offA dA wA = doN {
     sA \<leftarrow> src_c n m offA;
     h \<leftarrow> bf_c n m sA dA wA;
     ok \<leftarrow> chk_c m sA dA wA h;
     nn \<leftarrow> mulc n n;
     a \<leftarrow> mulc 2 nn;
     sz \<leftarrow> addc a 1;
     out \<leftarrow> mop_array_new si 0 sz;
     MIf ok (doN {
       wl \<leftarrow> rw_c m sA dA wA h;
       mem \<leftarrow> prr_c n m offA dA wl;
       out_c n nn mem h out })
     (iupd out 0 1) }"

sepref_register out_body out_c iupd johnson_c

sepref_def iupd_impl is "uncurry2 iupd" :: "ia\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a si\<^sup>k \<rightarrow>\<^sub>a ia"
  unfolding iupd_def by sepref

sepref_def out_body_impl is "uncurry4 out_body"
  :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a (sa \<times>\<^sub>a sa \<times>\<^sub>a sa \<times>\<^sub>a ia)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a sa \<times>\<^sub>a sa \<times>\<^sub>a ia"
  unfolding out_body_def arith_defs addi_def subi_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def out_impl is "uncurry4 out_c" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k *\<^sub>a ia\<^sup>d \<rightarrow>\<^sub>a ia"
  unfolding out_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def johnson_impl is "uncurry4 johnson_c" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ia\<^sup>k \<rightarrow>\<^sub>a ia"
  unfolding johnson_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref


subsection \<open>Correctness of the output and of the whole program\<close>

definition outc :: "nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list" where
  "outc n mem h i s t out = (let o1 = out[i + 1 + n * n := int (mem ! (22 + i + n * n))] in
     if mem ! (22 + i + n * n) = 0 then o1 else o1[i + 1 := int (mem ! (22 + i)) - h ! s + h ! t])"

context johnson_csr
begin

subsubsection \<open>PR\&R on the reweighted graph\<close>

lemma rwl_le: assumes "\<not> J.negcycle" "i < mm" shows "rwl ! i \<le> (n + 1) * W"
  using rw_vals[OF assms] by (simp add: rwl_nth[OF assms(2)] nat_le_iff)

lemma wmax_rwl: assumes "\<not> J.negcycle" shows "wmax rwl \<le> (n + 1) * W"
  unfolding wmax_def using rwl_le[OF assms] by (intro Max.boundedI) (auto simp: in_set_conv_nth)

lemma prr_rwl: assumes N: "\<not> J.negcycle" shows "prr_csr n off dst rwl"
proof -
  have "Suc n * wmax rwl \<le> (n + 1) * ((n + 1) * W)" using mult_le_mono2[OF wmax_rwl[OF N], of "Suc n"] by simp
  then have "Suc n * wmax rwl < 2^62" using wok_nn by (simp add: algebra_simps)
  then show ?thesis
    by unfold_locales (use size_ok in \<open>simp_all add: off_len off_0 off_mono off_n dst_V csr_distinct\<close>)
qed

abbreviation "DW \<equiv> wgraph.delta n (set ees) (csr_w off dst rwl)"

lemma rw_int:
  assumes N: "\<not> J.negcycle" and e: "(x,t) \<in> set ees"
  shows "J.rw J.bf x t = int (csr_w off dst rwl x t)"
proof -
  obtain j where j: "j < mm" "x = csr_src off j" "t = dst ! j" using e by (auto simp: in_ees)
  have "csr_w off dst rwl x t = rwl ! j" using csr_w_nth_gen[OF j(1), of rwl] j by simp
  then show ?thesis using rw_vals(3)[OF N j(1)] j ww_nth[OF j(1)] by (simp add: J.rw_def rwl_nth)
qed

lemma delta_DW:
  assumes N: "\<not> J.negcycle"
  shows "wgraph.delta n (set ees) ww s t = map_option (\<lambda>d. (int (fst d) - J.bf s + J.bf t, snd d)) (DW s t)"
proof -
  have F: "J.feasible J.bf" using J.bf_ok_iff J.bf_ok_feasible N by blast
  have G: "prr_graph n (set ees) (csr_w off dst rwl)"
    by unfold_locales (auto dest: Z.es'_V)
  have "wgraph.delta n (set ees) ww s t = map_option (J.shift J.bf s t) (wgraph.delta n (set ees) (J.rw J.bf) s t)"
    by (rule J.delta_rw[OF F])
  also have "wgraph.delta n (set ees) (J.rw J.bf) s t = map_option (\<lambda>d. (int (fst d), snd d)) (DW s t)"
    by (rule delta_of_nat[OF G rw_int[OF N]])
  finally show ?thesis by (simp add: option.map_comp comp_def J.shift_def)
qed

lemma prr_c_rwl:
  assumes N: "\<not> J.negcycle" and wl: "wl = rwl"
  shows "prr_c n mm off dst wl \<le> SPEC (\<lambda>mem. (\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t) \<and> length mem = msize n mm)
    (\<lambda>_. Uc (3000 * ((n + 1) * (n + mm + 1))))"
  using prr_csr.prr_c_spec[OF prr_rwl[OF N]] wl by simp

lemma DW_bound:
  assumes N: "\<not> J.negcycle" and s: "s < n" and D: "DW s t = Some (a, b)"
  shows "a \<le> (n - 1) * ((n + 1) * W)"
proof -
  interpret P: prr_csr n off dst rwl by (rule prr_rwl[OF N])
  have "a \<le> (n - 1) * wmax rwl" using P.delta_bound(1)[OF s] D by simp
  also have "\<dots> \<le> (n - 1) * ((n + 1) * W)" using wmax_rwl[OF N] by (rule mult_le_mono2)
  finally show ?thesis .
qed

subsubsection \<open>The output loop\<close>

lemma out_body_spec:
  assumes "22 + i + n * n < length mem" "i + 1 + n * n < length out" "s < length h" "t < length h"
    "22 + i + n * n < MAXW" "i + 1 + n * n < MAXW" "t + 1 < MAXW" "s + 1 < MAXW"
    and V: "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s \<in> sints 64"
      "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s + h ! t \<in> sints 64"
  shows "out_body n (n * n) mem h (i, s, t, out) \<le> SPEC (\<lambda>(i', s', t', out'). i' = Suc i \<and>
      s' = (if Suc t = n then Suc s else s) \<and> t' = (if Suc t = n then 0 else Suc t) \<and>
      out' = outc n mem h i s t out) (\<lambda>_. Uc 30)"
proof -
  show ?thesis
    unfolding out_body_def SPEC_def arith_defs addi_def subi_def n2i_def
    apply (spec_vcg rules: nth_rule upd_rule gwp_case_prod)
    using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: outc_def Let_def)?\<close>)
    done
qed

definition oinv :: "nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> bool" where
  "oinv mem i out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and> out ! 0 = 0 \<and>
     (\<forall>k<i. out ! (k + 1 + n * n) = int (mem ! (22 + k + n * n)) \<and>
       (mem ! (22 + k + n * n) \<noteq> 0 \<longrightarrow> out ! (k + 1) = int (mem ! (22 + k)) - J.bf (k div n) + J.bf (k mod n)))"

lemma idx_div_mod: "t < n \<Longrightarrow> (s * n + t) div n = s \<and> (s * n + t) mod n = t"
  by simp

lemma s_lt_n: "s * n + t < n * n \<Longrightarrow> s < n"
  by (metis add_lessD1 mult_less_cancel2)

lemma oinv_step:
  assumes OI: "oinv mem i out" and i: "i < n * n" "i = s * n + t" "t < n" and h: "lrel h J.bf"
  shows "oinv mem (Suc i) (outc n mem h i s t out)"
proof -
  have sn: "s < n" using i s_lt_n by blast
  have hv: "h ! s = J.bf s" "h ! t = J.bf t" using lrel_nth[OF h] sn i(3) by auto
  have dm: "i div n = s" "i mod n = t" using idx_div_mod[OF i(3)] i(2) by auto
  have L: "length out = 1 + 2 * (n * n)" "out ! 0 = 0" using OI by (auto simp: oinv_def)
  have K: "\<forall>k<i. out ! (k + 1 + n * n) = int (mem ! (22 + k + n * n)) \<and>
       (mem ! (22 + k + n * n) \<noteq> 0 \<longrightarrow> out ! (k + 1) = int (mem ! (22 + k)) - J.bf (k div n) + J.bf (k mod n))"
    using OI by (simp add: oinv_def)
  let ?o1 = "out[i + 1 + n * n := int (mem ! (22 + i + n * n))]"
  have l1: "length ?o1 = 1 + 2 * (n * n)" "?o1 ! 0 = 0" using L by auto
  have k1: "?o1 ! (k + 1 + n * n) = out ! (k + 1 + n * n)" "?o1 ! (k + 1) = out ! (k + 1)" if "k < i" for k
    using that i(1) L by (auto simp: nth_list_update)
  have n1: "?o1 ! (i + 1 + n * n) = int (mem ! (22 + i + n * n))" using L i(1) by simp
  show ?thesis
  proof (cases "mem ! (22 + i + n * n) = 0")
    case True
    then have "outc n mem h i s t out = ?o1" by (simp add: outc_def)
    then show ?thesis using l1 k1 n1 K True by (auto simp: oinv_def less_Suc_eq)
  next
    case False
    let ?o2 = "?o1[i + 1 := int (mem ! (22 + i)) - h ! s + h ! t]"
    have o: "outc n mem h i s t out = ?o2" using False by (simp add: outc_def)
    have l2: "length ?o2 = 1 + 2 * (n * n)" "?o2 ! 0 = 0" using l1 by auto
    have k2: "?o2 ! (k + 1 + n * n) = out ! (k + 1 + n * n)" "?o2 ! (k + 1) = out ! (k + 1)" if "k < i" for k
      using that i(1) L k1[OF that] by (auto simp: nth_list_update)
    have n2: "?o2 ! (i + 1 + n * n) = int (mem ! (22 + i + n * n))"
      "?o2 ! (i + 1) = int (mem ! (22 + i)) - J.bf (i div n) + J.bf (i mod n)"
      using L i(1) n1 hv dm by (auto simp: nth_list_update)
    show ?thesis unfolding o oinv_def
    proof (intro conjI allI impI)
      fix k assume "k < Suc i"
      then consider "k < i" | "k = i" by linarith
      then show "?o2 ! (k + 1 + n * n) = int (mem ! (22 + k + n * n))"
        using k2 n2 K by cases auto
    next
      fix k assume "k < Suc i" "mem ! (22 + k + n * n) \<noteq> 0"
      then consider "k < i" "mem ! (22 + k + n * n) \<noteq> 0" | "k = i" by linarith
      then show "?o2 ! (k + 1) = int (mem ! (22 + k)) - J.bf (k div n) + J.bf (k mod n)"
        using k2 n2 K by cases auto
    qed (use l2 in auto)
  qed
qed

lemma apsp_out_idx:
  "apsp_out n mem s t = (if mem ! (22 + (s * n + t) + n * n) = 0 then None
     else Some (mem ! (22 + (s * n + t)), mem ! (22 + (s * n + t) + n * n) - 1))"
  by (simp add: apsp_out_def ac_simps)

lemma out_vals:
  assumes N: "\<not> J.negcycle" and A: "\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t"
    and st: "s < n" "t < n" and nz: "mem ! (22 + (s * n + t) + n * n) \<noteq> 0"
  shows "int (mem ! (22 + (s * n + t))) - J.bf s \<in> sints 64"
    "int (mem ! (22 + (s * n + t))) - J.bf s + J.bf t \<in> sints 64"
proof -
  let ?a = "mem ! (22 + (s * n + t))"
  have D: "DW s t = apsp_out n mem s t" using A st by simp
  have "\<exists>b. DW s t = Some (?a, b)" unfolding D apsp_out_idx using nz by simp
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
  note l = bf_lb[OF N, of s] bf_lb[OF N, of t] bf_ub[of s] bf_ub[of t]
  have "- (2^62) \<le> int ?a - J.bf s" "int ?a - J.bf s \<le> 2^62"
    "- (2^62) \<le> int ?a - J.bf s + J.bf t" "int ?a - J.bf s + J.bf t \<le> 2^62"
    using l b nw by linarith+
  then show "int ?a - J.bf s \<in> sints 64" "int ?a - J.bf s + J.bf t \<in> sints 64"
    by (simp_all only: sints64I)
qed

lemma out_c_spec:
  assumes N: "\<not> J.negcycle" and h: "lrel h J.bf" and M: "length mem = msize n mm"
    and A: "\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t" and nn: "nn = n * n"
    and OI: "length out0 = 1 + 2 * (n * n)" "out0 ! 0 = 0"
  shows "out_c n nn mem h out0 \<le> SPEC (\<lambda>out. oinv mem (n * n) out) (\<lambda>_. Uc (33 * (n * n) + 3))"
proof -
  have Ms: "msize n mm = 24 + 13 * (n * n) + 5 * n + 3 * mm" by (rule Z.msize_eq)
  have MX: "msize n mm < MAXW" by (rule Z.msize_lt)
  have hl: "length h = n" using h by (simp add: lrel_def)
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s, t, out). ltc i nn) (out_body n nn mem h) (0, 0, 0, out0)
    \<le> SPEC (\<lambda>(i, s, t, out). oinv mem (n * n) out) (\<lambda>_. Uc (33 * (n * n) + 3))"
    apply (rule SPEC_conseq[OF while_Uc[where
          I = "\<lambda>(i, s, t, out). i \<le> n * n \<and> i = s * n + t \<and> (i < n * n \<longrightarrow> t < n) \<and> oinv mem i out"
          and E = "\<lambda>(i, s, t, out). 33 * (n * n - i)" and B = "\<lambda>(i, s, t, out). i < n * n" and cb = 1
          and cf = "\<lambda>_ _. 30"]])
    subgoal using OI by (auto simp: oinv_def)
    subgoal for st using nn by (cases st) (simp add: ltc_spec ltc_spec')
    subgoal premises P for st
    proof -
      obtain i s t out where st: "st = (i, s, t, out)" by (cases st)
      have I: "i < n * n" "i = s * n + t" "t < n" "oinv mem i out" using P st by auto
      have sn: "s < n" using I s_lt_n by blast
      have ol: "length out = 1 + 2 * (n * n)" using I(4) by (simp add: oinv_def)
      have b1: "22 + i + n * n < length mem" "22 + i + n * n < MAXW" "i + 1 + n * n < MAXW"
        using I(1) M Ms MX by linarith+
      have b2: "i + 1 + n * n < length out" using I(1) ol by simp
      have b3: "t + 1 < MAXW" "s + 1 < MAXW" using sn I(3) n_lt' by simp_all
      have hv: "h ! s = J.bf s" "h ! t = J.bf t" using lrel_nth[OF h] sn I(3) by auto
      note V = out_vals[OF N A sn I(3)]
      have V': "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s \<in> sints 64"
        "mem ! (22 + i + n * n) \<noteq> 0 \<Longrightarrow> int (mem ! (22 + i)) - h ! s + h ! t \<in> sints 64"
        using V hv I(2) by auto
      have step: "oinv mem (Suc i) (outc n mem h i s t out)" by (rule oinv_step[OF I(4,1,2,3) h])
      have nx1: "Suc i = (if Suc t = n then Suc s else s) * n + (if Suc t = n then 0 else Suc t)"
        using I(2) by auto
      have nx2: "Suc i < n * n \<longrightarrow> (if Suc t = n then 0 else Suc t) < n" using I(3) sn by auto
      have nx3: "Suc i \<le> n * n" using I(1) by simp
      show ?thesis unfolding st nn
        apply (rule SPEC_conseq[OF out_body_spec[OF b1(1) b2 _ _ b1(2,3) b3 V']])
        apply (all \<open>(use hl sn I(3) in simp; fail)?\<close>)
        using nx1 nx2 nx3 step I(1) by (auto simp: mult_diff_Suc)
    qed
    subgoal for st by (cases st) (auto intro!: Uc_mono)
    done
  show ?thesis
    unfolding out_c_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_case_prod)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma oinv_jout:
  assumes N: "\<not> J.negcycle" and A: "\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t"
    and OI: "oinv mem (n * n) out" and st: "s < n" "t < n"
  shows "jout n out s t = wgraph.delta n (set ees) ww s t"
proof -
  let ?k = "s * n + t"
  have k: "?k < n * n" using st by simp
  have dm: "?k div n = s" "?k mod n = t" using idx_div_mod[OF st(2)] by auto
  have c: "out ! (?k + 1 + n * n) = int (mem ! (22 + ?k + n * n))"
    "mem ! (22 + ?k + n * n) \<noteq> 0 \<Longrightarrow> out ! (?k + 1) = int (mem ! (22 + ?k)) - J.bf s + J.bf t"
    using OI k dm unfolding oinv_def by auto
  have i1: "1 + n * n + s * n + t = ?k + 1 + n * n" "1 + s * n + t = ?k + 1" by simp_all
  have D: "DW s t = apsp_out n mem s t" using A st by simp
  show ?thesis
  proof (cases "mem ! (22 + ?k + n * n) = 0")
    case True
    then have "DW s t = None" using D by (simp add: apsp_out_idx)
    then show ?thesis using True c(1) delta_DW[OF N, of s t] unfolding jout_def i1 by simp
  next
    case False
    then have "DW s t = Some (mem ! (22 + ?k), mem ! (22 + ?k + n * n) - 1)" using D by (simp add: apsp_out_idx)
    then show ?thesis using False c delta_DW[OF N, of s t] unfolding jout_def i1 by simp
  qed
qed

subsubsection \<open>The whole program\<close>

definition jres :: "int list \<Rightarrow> bool" where
  "jres out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and> (out ! 0 = 1 \<longleftrightarrow> J.negcycle) \<and>
     (\<not> J.negcycle \<longrightarrow> (\<forall>s<n. \<forall>t<n. jout n out s t = wgraph.delta n (set ees) ww s t))"

lemma iupd_spec: "i < length xs \<Longrightarrow> iupd xs i v \<le> SPEC (\<lambda>r. r = xs[i := v]) (\<lambda>_. Uc 2)"
  unfolding iupd_def by (rule upd_spec)

lemma jres_neg: "J.negcycle \<Longrightarrow> jres ((replicate (2 * (n * n) + 1) 0)[0 := 1])"
  by (simp add: jres_def)

lemma jres_ok: "\<not> J.negcycle \<Longrightarrow> (\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t) \<Longrightarrow> oinv mem (n * n) out \<Longrightarrow> jres out"
  using oinv_jout unfolding jres_def by (auto simp: oinv_def)

lemma johnson_c_spec:
  "johnson_c n mm off dst wt \<le> SPEC jres (\<lambda>_. Uc (3100 * ((n + 1) * (n + mm + 1))))"
proof -
  have nn: "n * n < MAXW" "2 * (n * n) < MAXW" "2 * (n * n) + 1 < MAXW" using nn_lt' by simp_all
  show ?thesis
    unfolding johnson_c_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF src_c_spec] gwp_SPEC_final[OF bf_c_spec]
        gwp_SPEC_final[OF chk_c_spec] gwp_SPEC_final[OF mulc_spec] gwp_SPEC_final[OF addc_spec]
        new_rule gwp_SPEC_final[OF rw_c_spec] gwp_SPEC_final[OF prr_c_rwl]
        gwp_SPEC_final[OF out_c_spec] gwp_SPEC_final[OF iupd_spec])
    using nn apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(rule Some_le_SomeI, rule Uc_leI, uc_le, (simp add: algebra_simps; linarith?))?\<close>)
    apply (all \<open>(metis jres_ok jres_neg)\<close>)
    done
qed

end


subsection \<open>The end-to-end result\<close>

context johnson_csr
begin

text \<open>On a graph in CSR form with \<open>n\<close> vertices, \<open>m\<close> edges and signed weights, the
  LLVM code returns an array whose entry 0 is 1 exactly if the graph has a cycle of
  negative length; otherwise \<open>jout\<close> reads the lexicographically least distance pair
  (length, number of edges) of every pair of vertices from it. It takes
  \<open>O(n (n + m))\<close> steps.\<close>
theorem johnson_impl_correct:
  "llvm_htriple
     ($Uc (3100 * ((n + 1) * (n + mm + 1)))
      ** hn_ctxt sa n ni ** hn_ctxt sa mm mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ia wt wti)
     (johnson_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS out. \<up>(jres out) ** ia out r)
      ** hn_ctxt sa n ni ** hn_ctxt sa mm mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ia wt wti)"
  apply (rule Z.ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule johnson_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using johnson_c_spec unfolding SPEC_REST_emb'_conv .

text \<open>What \<open>jres\<close> says, spelled out.\<close>
lemma jres_iff:
  "jres out \<longleftrightarrow> length out = 1 + 2 * (n * n) \<and>
     (out ! 0 = 1 \<longleftrightarrow> (\<exists>v d. wgraph.reach (set ees) ww v v d \<and> fst d < 0)) \<and>
     ((\<nexists>v d. wgraph.reach (set ees) ww v v d \<and> fst d < 0) \<longrightarrow>
       (\<forall>s<n. \<forall>t<n. jout n out s t = wgraph.delta n (set ees) ww s t))"
  unfolding jres_def J.negcycle_def by blast

end

declare
  src_in_impl_def[llvm_inline]
  src_out_impl_def[llvm_inline]
  src_impl_def[llvm_inline]
  bf_body_impl_def[llvm_inline]
  bf_pass_impl_def[llvm_inline]
  bf_impl_def[llvm_inline]
  chk_body_impl_def[llvm_inline]
  chk_impl_def[llvm_inline]
  rw_body_impl_def[llvm_inline]
  rw_impl_def[llvm_inline]
  out_body_impl_def[llvm_inline]
  out_impl_def[llvm_inline]
  iupd_impl_def[llvm_inline]
  prr_impl_def[llvm_inline]
  narray_free_def[llvm_inline]

export_llvm
  "prr_impl :: 64 word \<Rightarrow> 64 word \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr llM"
    is "int64_t *prr_apsp(int64_t, int64_t, int64_t*, int64_t*, int64_t*)"
  "johnson_impl :: 64 word \<Rightarrow> 64 word \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr llM"
    is "int64_t *prr_johnson(int64_t, int64_t, int64_t*, int64_t*, int64_t*)"
  file "../../../code/prr.ll"

end
