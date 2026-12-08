section \<open>Graphs, Distance Pairs and the Selected Shortest-Path Tree\<close>
theory PRR_Graph
  imports Complex_Main "HOL-Library.Product_Lexorder"
begin

text \<open>
  This theory formalizes Section 2 (Notation) of
  Kawarabayashi, Kohara, Masuda: \<^emph>\<open>Pruned Report-and-Run\<close> (arXiv:2612.10885),
  for non-negative edge weights from any linearly ordered cancellative
  commutative monoid (class \<open>weight\<close> below).

  Distance pairs \<open>\<delta>(s,v) = (dist(s,v), hop(s,v))\<close> are compared lexicographically.
  Instead of the paper's ``lexicographically minimal reversed vertex sequence''
  we define the selected shortest path directly by its predecessor function
  \<open>pred s v\<close> (minimal predecessor id among all optimal last edges); this is
  exactly the path that the paper's tie-breaking selects.\<close>

subsection \<open>Weights\<close>

text \<open>Edge weights live in an arbitrary linearly ordered, cancellative,
  commutative monoid. The algorithm and its correctness proof use only
  \<open>0\<close>, \<open>+\<close> and \<open>\<le>\<close>/\<open><\<close> on weights (HOL's type system enforces this: no
  other operation is available on a type variable of this class), together
  with non-negativity of the edge weights (a locale assumption below).
  Instances include \<^typ>\<open>nat\<close>, \<^typ>\<open>int\<close>, \<^typ>\<open>rat\<close> and \<^typ>\<open>real\<close>.
  IEEE floating point is \<^emph>\<open>not\<close> an instance: rounded addition is neither
  associative nor cancellative.\<close>

class weight = linordered_cancel_ab_semigroup_add + comm_monoid_add

subclass (in weight) ordered_cancel_comm_monoid_add ..
subclass (in weight) ordered_ab_semigroup_monoid_add_imp_le ..

lemma w_le_add: "0 \<le> (b::'w::weight) \<Longrightarrow> a \<le> a + b"
  using add_left_mono[of 0 b a] by simp

lemma w_lt_add: "0 < (b::'w::weight) \<Longrightarrow> a < a + b"
  using add_strict_left_mono[of 0 b a] by simp

instance nat :: weight ..
instance int :: weight ..
instance rat :: weight ..
instance real :: weight ..

subsection \<open>Distance pairs\<close>

declare split_paired_All[simp del] split_paired_Ex[simp del]

text \<open>A distance pair \<open>(dist, hops)\<close>.\<close>
type_synonym 'w dp = "'w \<times> nat"

definition dpadd :: "'w::weight dp \<Rightarrow> 'w dp \<Rightarrow> 'w dp" (infixl \<open>\<oplus>\<close> 65) where
  "a \<oplus> b = (fst a + fst b, snd a + snd b)"

lemma dpadd_simps[simp]: "(a,b) \<oplus> (c,d) = (a+c, b+d)"
  by (simp add: dpadd_def)

lemma dpadd_0[simp]: "(0,0) \<oplus> a = a" "a \<oplus> (0,0) = a"
  by (cases a; simp)+

lemma dpadd_assoc: "a \<oplus> b \<oplus> c = a \<oplus> (b \<oplus> c)"
  by (cases a; cases b; cases c; simp add: add.assoc)

lemma dpadd_comm: "a \<oplus> b = b \<oplus> a"
  by (cases a; cases b; simp add: add.commute)

lemma dpadd_mono: "a \<le> b \<Longrightarrow> a \<oplus> c \<le> b \<oplus> c"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dpadd_mono2: "a \<le> b \<Longrightarrow> c \<oplus> a \<le> c \<oplus> b"
  using dpadd_mono[of a b c] by (simp add: dpadd_comm)

lemma dpadd_strict_mono: "a < b \<Longrightarrow> a \<oplus> c < b \<oplus> c"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dpadd_strict_mono2: "a < b \<Longrightarrow> c \<oplus> a < c \<oplus> b"
  using dpadd_strict_mono[of a b c] by (simp add: dpadd_comm)

lemma dpadd_cancel[simp]: "c \<oplus> a = c \<oplus> b \<longleftrightarrow> a = b"
  by (cases a; cases b; cases c; auto)

lemma dpadd_cancel2[simp]: "a \<oplus> c = b \<oplus> c \<longleftrightarrow> a = b"
  by (cases a; cases b; cases c; auto)

lemma dpadd_le_cancel[simp]: "c \<oplus> a \<le> c \<oplus> b \<longleftrightarrow> a \<le> b"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dpadd_less_cancel[simp]: "c \<oplus> a < c \<oplus> b \<longleftrightarrow> a < b"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dpadd_le_self: "0 \<le> fst b \<Longrightarrow> a \<le> a \<oplus> b"
  by (cases a; cases b; auto simp: less_eq_prod_def less_prod_def le_less)

lemma dpadd_less_self: "0 \<le> fst b \<Longrightarrow> snd b > 0 \<Longrightarrow> a < a \<oplus> b"
  by (cases a; cases b; auto simp: less_eq_prod_def less_prod_def le_less)

lemma dp_ge0_iff: "(0,0) \<le> (a::'w::weight dp) \<longleftrightarrow> 0 \<le> fst a"
  by (cases a; auto simp: less_eq_prod_def less_prod_def le_less)

subsection \<open>Graphs\<close>

text \<open>The definitions are made in a locale without assumptions, so that they
  also have their intended meaning for graphs with negative weights
  (theory \<open>PRR_Johnson\<close>). The lemmas below assume non-negative weights.\<close>

locale wgraph =
  fixes n :: nat and E :: "(nat \<times> nat) set" and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::weight"
begin

definition "edp x t = (w x t, 1::nat)"

lemma edp_snd[simp]: "snd (edp x t) = 1" by (simp add: edp_def)

lemma snd_dpadd_edp[simp]: "snd (a \<oplus> edp x t) = Suc (snd a)" by (simp add: edp_def dpadd_def)

text \<open>\<open>reach s v d\<close>: there is a walk from \<open>s\<close> to \<open>v\<close> of total distance pair \<open>d\<close>.\<close>
inductive reach :: "nat \<Rightarrow> nat \<Rightarrow> 'w dp \<Rightarrow> bool" for s where
  refl: "reach s s (0,0)"
| step: "reach s x d \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> reach s t (d \<oplus> edp x t)"

lemma reach_trans: "reach u v d2 \<Longrightarrow> reach s u d1 \<Longrightarrow> reach s v (d1 \<oplus> d2)"
proof (induction rule: reach.induct)
  case refl then show ?case by simp
next
  case (step x d t)
  then show ?case using reach.step[of s x "d1 \<oplus> d" t] by (simp add: dpadd_assoc)
qed

lemma reach_edge: "(x,t)\<in>E \<Longrightarrow> reach x t (edp x t)"
  using reach.step[OF reach.refl] by simp

lemma reach_hop_pos: "reach s v d \<Longrightarrow> v \<noteq> s \<Longrightarrow> snd d > 0"
  by (induction rule: reach.induct) (auto simp: dpadd_def)

text \<open>The distance pair \<open>\<delta>(s,v)\<close>; \<open>None\<close> encodes \<open>\<infinity>\<close> (unreachable).\<close>
definition delta :: "nat \<Rightarrow> nat \<Rightarrow> 'w dp option" (\<open>\<delta>\<close>) where
  "\<delta> s v = (if \<exists>d. reach s v d then Some (Min {d. reach s v d \<and> snd d \<le> n}) else None)"

definition "reachable s v \<longleftrightarrow> (\<exists>d. reach s v d)"

text \<open>\<open>cand s v x\<close>: \<open>(x,v)\<close> is the last edge of some optimal (distance pair) walk.\<close>
definition cand :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cand s v x \<longleftrightarrow> (x,v)\<in>E \<and> (\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edp x v))"

definition pred :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "pred s v = (LEAST x. cand s v x)"

end

locale prr_graph = wgraph n E w for n E and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::weight" +
  assumes E_sub: "E \<subseteq> {..<n} \<times> {..<n}"
    and w_nonneg: "(x,t) \<in> E \<Longrightarrow> 0 \<le> w x t"
begin

abbreviation "V \<equiv> {..<n}"

lemma E_V: "(x,y)\<in>E \<Longrightarrow> x<n \<and> y<n" using E_sub by auto

lemma finite_E[simp, intro!]: "finite E"
  using E_sub finite_subset by blast





lemma reach_V: "reach s v d \<Longrightarrow> v = s \<or> v < n"
  by (induction rule: reach.induct) (auto dest: E_V)



lemma edp_nonneg: "(x,t)\<in>E \<Longrightarrow> 0 \<le> fst (edp x t)"
  by (simp add: edp_def w_nonneg)

lemma reach_nonneg: "reach s v d \<Longrightarrow> 0 \<le> fst d"
  by (induction rule: reach.induct) (auto simp: edp_def dest!: w_nonneg intro: add_nonneg_nonneg)

subsubsection \<open>Existence of minimal walks\<close>

text \<open>Over \<^typ>\<open>nat\<close> the minimum of the reachable distance pairs could be
  taken with \<open>LEAST\<close>; for a general (e.g.\ dense) weight type we show that
  every walk can be shortcut to a simple one that is no longer, and that
  there are only finitely many distance pairs of bounded hop count.\<close>

text \<open>Simple walks, as reversed vertex lists (current end first).\<close>
inductive swalk :: "nat \<Rightarrow> nat list \<Rightarrow> 'w dp \<Rightarrow> bool" for s where
  sw_refl: "swalk s [s] (0,0)"
| sw_step: "swalk s (x#p) d \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> t \<notin> set (x#p) \<Longrightarrow> swalk s (t#x#p) (d \<oplus> edp x t)"

lemma swalk_props: "swalk s p d \<Longrightarrow>
    p \<noteq> [] \<and> reach s (hd p) d \<and> distinct p \<and> length p = Suc (snd d) \<and> set p \<subseteq> insert s V"
  by (induction rule: swalk.induct) (auto intro: reach.intros dest: E_V)

lemma swalk_cut: "swalk s p d \<Longrightarrow> t \<in> set p \<Longrightarrow> \<exists>p' d'. swalk s p' d' \<and> hd p' = t \<and> d' \<le> d"
proof (induction rule: swalk.induct)
  case sw_refl then show ?case by (auto intro!: exI[of _ "[s]"] swalk.intros)
next
  case (sw_step x p d t')
  show ?case
  proof (cases "t = t'")
    case True then show ?thesis using swalk.sw_step[OF sw_step.hyps] by fastforce
  next
    case False
    then obtain p' d' where "swalk s p' d'" "hd p' = t" "d' \<le> d"
      using sw_step by auto
    moreover have "d \<le> d \<oplus> edp x t'" using edp_nonneg[OF sw_step.hyps(2)] by (rule dpadd_le_self)
    ultimately show ?thesis by (blast intro: order_trans)
  qed
qed

lemma reach_swalk: "reach s v d \<Longrightarrow> \<exists>p d'. swalk s p d' \<and> hd p = v \<and> d' \<le> d"
proof (induction rule: reach.induct)
  case refl then show ?case by (auto intro!: exI[of _ "[s]"] swalk.intros)
next
  case (step x d t)
  then obtain p d' where P: "swalk s p d'" "hd p = x" "d' \<le> d" by blast
  then obtain p0 where p: "p = x # p0" using swalk_props[OF P(1)] by (cases p) auto
  have le: "d \<le> d \<oplus> edp x t" using edp_nonneg[OF step.hyps(2)] by (rule dpadd_le_self)
  show ?case
  proof (cases "t \<in> set p")
    case True
    then show ?thesis using swalk_cut[OF P(1) True] P(3) le by (blast intro: order_trans)
  next
    case False
    then have "swalk s (t#p) (d' \<oplus> edp x t)" using P(1) step.hyps(2) p by (auto intro: swalk.intros)
    then show ?thesis using dpadd_mono[OF P(3)] by fastforce
  qed
qed

lemma reach_short: "reach s v d \<Longrightarrow> \<exists>d'. reach s v d' \<and> d' \<le> d \<and> snd d' \<le> n"
proof -
  assume "reach s v d"
  then obtain p d' where P: "swalk s p d'" "hd p = v" "d' \<le> d" using reach_swalk by blast
  note SP = swalk_props[OF P(1)]
  have "length p \<le> card (insert s V)"
    using SP distinct_card[of p] card_mono[of "insert s V" "set p"] by auto
  also have "\<dots> \<le> Suc n" using card_insert_le_m1[of "Suc n" V s] by simp
  finally show ?thesis using SP P by auto
qed

lemma finite_reach_hops: "finite {d. reach s v d \<and> snd d = k}"
proof (induction k arbitrary: v)
  case 0
  have "{d. reach s v d \<and> snd d = 0} \<subseteq> {(0,0)}"
    by (auto elim: reach.cases simp: dpadd_def)
  then show ?case by (rule finite_subset) simp
next
  case (Suc k)
  have "{d. reach s v d \<and> snd d = Suc k} \<subseteq>
      (\<Union>e\<in>E. (\<lambda>d. d \<oplus> edp (fst e) (snd e)) ` {d. reach s (fst e) d \<and> snd d = k})"
  proof
    fix d assume "d \<in> {d. reach s v d \<and> snd d = Suc k}"
    then have R: "reach s v d" "snd d = Suc k" by auto
    from R(1) show "d \<in> (\<Union>e\<in>E. (\<lambda>d. d \<oplus> edp (fst e) (snd e)) ` {d. reach s (fst e) d \<and> snd d = k})"
    proof (cases rule: reach.cases)
      case refl then show ?thesis using R(2) by simp
    next
      case (step x d0)
      then have "snd d0 = k" using R(2) by simp
      then show ?thesis using step by (intro UN_I[of "(x,v)"] image_eqI[of _ _ d0]) auto
    qed
  qed
  then show ?case by (rule finite_subset) (auto intro: Suc.IH)
qed

lemma finite_reach_short: "finite {d. reach s v d \<and> snd d \<le> k}"
proof -
  have "{d. reach s v d \<and> snd d \<le> k} = (\<Union>j\<le>k. {d. reach s v d \<and> snd d = j})" by auto
  then show ?thesis using finite_reach_hops by simp
qed



lemma delta_None_iff: "\<delta> s v = None \<longleftrightarrow> \<not>reachable s v"
  by (auto simp: delta_def reachable_def)

lemma reachable_iff: "reachable s v \<longleftrightarrow> \<delta> s v \<noteq> None"
  by (auto simp: delta_None_iff)

lemma delta_SomeD: "\<delta> s v = Some d \<Longrightarrow> reach s v d"
proof -
  assume D: "\<delta> s v = Some d"
  then obtain d1 where "reach s v d1" by (auto simp: delta_def split: if_splits)
  then obtain d' where "reach s v d'" "snd d' \<le> n" using reach_short by blast
  then have "Min {d. reach s v d \<and> snd d \<le> n} \<in> {d. reach s v d \<and> snd d \<le> n}"
    using finite_reach_short by (intro Min_in) auto
  then show ?thesis using D by (auto simp: delta_def split: if_splits)
qed

lemma delta_le: "reach s v d \<Longrightarrow> \<exists>d0. \<delta> s v = Some d0 \<and> d0 \<le> d"
proof -
  assume R: "reach s v d"
  then obtain d' where d': "reach s v d'" "d' \<le> d" "snd d' \<le> n" using reach_short by blast
  then have "Min {d. reach s v d \<and> snd d \<le> n} \<le> d'"
    using finite_reach_short by (intro Min_le) auto
  then show ?thesis using R d' by (auto simp: delta_def)
qed

lemma delta_minimal: "\<delta> s v = Some d0 \<Longrightarrow> reach s v d \<Longrightarrow> d0 \<le> d"
  using delta_le by fastforce

lemma reachable_delta: "reachable s v \<Longrightarrow> \<exists>d. \<delta> s v = Some d"
  by (auto simp: reachable_def dest: delta_le)

lemma delta_nonneg: "\<delta> s v = Some d \<Longrightarrow> (0,0) \<le> d"
  using reach_nonneg[OF delta_SomeD] by (simp add: dp_ge0_iff)

lemma delta_pos: "\<delta> s v = Some d \<Longrightarrow> v \<noteq> s \<Longrightarrow> (0,0) < d"
proof -
  assume D: "\<delta> s v = Some d" and NE: "v \<noteq> s"
  have "0 \<le> fst d" "0 < snd d"
    using reach_nonneg[OF delta_SomeD[OF D]] reach_hop_pos[OF delta_SomeD[OF D] NE] by auto
  then show ?thesis by (simp add: less_prod_def)
qed

lemma delta_self[simp]: "\<delta> s s = Some (0,0)"
proof -
  obtain d0 where "\<delta> s s = Some d0" "d0 \<le> (0,0)"
    using delta_le[OF reach.refl] by blast
  then show ?thesis using delta_nonneg[of s s d0] by auto
qed

lemma reachable_refl[simp]: "reachable s s"
  using reach.refl reachable_def by blast

lemma delta_hop_pos: "\<delta> s v = Some d \<Longrightarrow> v \<noteq> s \<Longrightarrow> snd d > 0"
  using delta_SomeD reach_hop_pos by blast

lemma reachable_V: "reachable s v \<Longrightarrow> v = s \<or> v < n"
  using reach_V reachable_def by blast

text \<open>Triangle inequalities.\<close>
lemma delta_triangle:
  assumes "\<delta> s u = Some a" "\<delta> u v = Some b"
  shows "\<exists>c. \<delta> s v = Some c \<and> c \<le> a \<oplus> b"
  using delta_le[OF reach_trans[OF delta_SomeD[OF assms(2)] delta_SomeD[OF assms(1)]]] .

lemma delta_edge:
  assumes "\<delta> s x = Some a" "(x,t)\<in>E"
  shows "\<exists>c. \<delta> s t = Some c \<and> c \<le> a \<oplus> edp x t"
  using delta_le[OF reach.step[OF delta_SomeD[OF assms(1)] assms(2)]] .

lemma reachable_edge: "reachable s x \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> reachable s t"
  by (auto simp: reachable_def intro: reach.step)

lemma reachable_trans: "reachable s u \<Longrightarrow> reachable u v \<Longrightarrow> reachable s v"
  by (auto simp: reachable_def intro: reach_trans)

text \<open>Bellman equation: the last edge of an optimal walk.\<close>
lemma delta_bellman:
  assumes D: "\<delta> s v = Some d" and NE: "v \<noteq> s"
  shows "\<exists>x a. (x,v)\<in>E \<and> \<delta> s x = Some a \<and> d = a \<oplus> edp x v"
proof -
  from delta_SomeD[OF D] have "reach s v d" .
  then obtain x d' where R: "reach s x d'" "(x,v)\<in>E" "d = d' \<oplus> edp x v"
    using NE by (cases rule: reach.cases) auto
  from delta_le[OF R(1)] obtain a where A: "\<delta> s x = Some a" "a \<le> d'" by blast
  have "reach s v (a \<oplus> edp x v)" using reach.step[OF delta_SomeD[OF A(1)] R(2)] .
  with D have "d \<le> a \<oplus> edp x v" by (rule delta_minimal)
  moreover have "a \<oplus> edp x v \<le> d" using dpadd_mono[OF A(2)] R(3) by simp
  ultimately show ?thesis using A R by (intro exI[of _ x] exI[of _ a]) auto
qed

subsection \<open>Selected predecessor and successor\<close>



lemma ex_cand: "reachable s v \<Longrightarrow> v \<noteq> s \<Longrightarrow> \<exists>x. cand s v x"
  using delta_bellman reachable_delta unfolding cand_def by fastforce

lemma pred_cand: "reachable s v \<Longrightarrow> v \<noteq> s \<Longrightarrow> cand s v (pred s v)"
  unfolding pred_def using ex_cand by (blast intro: LeastI_ex)

lemma pred_le: "cand s v x \<Longrightarrow> pred s v \<le> x"
  unfolding pred_def by (rule Least_le)

lemma candD:
  assumes "cand s v x"
  obtains a where "(x,v)\<in>E" "\<delta> s x = Some a" "\<delta> s v = Some (a \<oplus> edp x v)"
  using assms unfolding cand_def by blast

lemma cand_reachable: "cand s v x \<Longrightarrow> reachable s x \<and> reachable s v"
  by (auto elim!: candD simp: reachable_iff)

lemma cand_less: "cand s v x \<Longrightarrow> the (\<delta> s x) < the (\<delta> s v)"
  by (auto elim!: candD intro!: dpadd_less_self edp_nonneg)

lemma cand_ne: "cand s v x \<Longrightarrow> x \<noteq> v"
  using cand_less by fastforce

lemma cand_ne_src: "cand s v x \<Longrightarrow> v \<noteq> s"
proof
  assume "cand s v x" "v = s"
  then have "the (\<delta> s x) < (0,0)" using cand_less by fastforce
  moreover have "(0,0) \<le> the (\<delta> s x)"
    using \<open>cand s v x\<close> delta_nonneg by (auto elim!: candD)
  ultimately show False by simp
qed

lemma pred_props:
  assumes "reachable s v" "v \<noteq> s"
  shows "(pred s v, v) \<in> E" "reachable s (pred s v)"
    "\<delta> s v = Some (the (\<delta> s (pred s v)) \<oplus> edp (pred s v) v)"
    "pred s v < n" "pred s v \<noteq> v"
  using pred_cand[OF assms] E_V cand_ne[OF pred_cand[OF assms]]
  by (auto elim!: candD simp: reachable_iff)

definition "hop s v = snd (the (\<delta> s v))"

lemma hop_pred: "reachable s v \<Longrightarrow> v \<noteq> s \<Longrightarrow> hop s v = Suc (hop s (pred s v))"
  using pred_props(3)[of s v] by (simp add: hop_def edp_def dpadd_def)

text \<open>Successor of the source on the selected path (first edge), by
  recursion on the hop count.\<close>
fun succ_f :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "succ_f s 0 y = y"
| "succ_f s (Suc k) y = (if pred s y = s then y else succ_f s k (pred s y))"

definition succ :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "succ s y = succ_f s (hop s y) y"

lemma succ_unfold:
  "reachable s y \<Longrightarrow> y \<noteq> s \<Longrightarrow> succ s y = (if pred s y = s then y else succ s (pred s y))"
  by (simp add: succ_def hop_pred)

subsection \<open>Vertices on the selected path\<close>

text \<open>\<open>onp s y v\<close>: \<open>v\<close> lies on the selected path \<open>\<pi>(s,y)\<close>.\<close>
inductive onp :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for s where
  onp_here: "reachable s y \<Longrightarrow> onp s y y"
| onp_back: "onp s (pred s y) v \<Longrightarrow> y \<noteq> s \<Longrightarrow> reachable s y \<Longrightarrow> onp s y v"

lemma onp_reachable: "onp s y v \<Longrightarrow> reachable s y \<and> reachable s v"
  by (induction rule: onp.induct) auto

lemma onp_src: "reachable s y \<Longrightarrow> onp s y s"
proof (induction "hop s y" arbitrary: y)
  case 0
  then have "y = s" using hop_pred[of s y] by (cases "y = s") auto
  then show ?case using onp.onp_here 0 by simp
next
  case (Suc k)
  show ?case proof (cases "y = s")
    case True then show ?thesis using onp.onp_here Suc by simp
  next
    case False
    with Suc have "hop s (pred s y) = k" "reachable s (pred s y)"
      using hop_pred pred_props by auto
    with Suc False show ?thesis by (auto intro: onp.onp_back)
  qed
qed

lemma onp_pred: "reachable s y \<Longrightarrow> y \<noteq> s \<Longrightarrow> onp s y (pred s y)"
  by (auto intro: onp.intros pred_props)

lemma onp_cases_ne: "onp s y v \<Longrightarrow> v \<noteq> y \<Longrightarrow> y \<noteq> s \<and> onp s (pred s y) v"
  by (cases rule: onp.cases) auto

text \<open>Optimal substructure: the selected path splits at any of its vertices.\<close>
lemma onp_split:
  assumes "onp s y v"
  shows "\<delta> v y \<noteq> None \<and> the (\<delta> s y) = the (\<delta> s v) \<oplus> the (\<delta> v y)"
  using assms
proof (induction rule: onp.induct)
  case (onp_here y) then show ?case by simp
next
  case (onp_back y v)
  let ?p = "pred s y"
  from onp_back.IH obtain b where B: "\<delta> v ?p = Some b"
    "the (\<delta> s ?p) = the (\<delta> s v) \<oplus> b" by auto
  have PR: "(?p,y)\<in>E" "reachable s ?p"
    "\<delta> s y = Some (the (\<delta> s ?p) \<oplus> edp ?p y)"
    using pred_props onp_back.hyps by auto
  from delta_edge[OF B(1) PR(1)] obtain c where C: "\<delta> v y = Some c" "c \<le> b \<oplus> edp ?p y"
    by blast
  have sv: "\<delta> s v = Some (the (\<delta> s v))"
    using onp_reachable[OF onp_back.hyps(1)] reachable_delta by fastforce
  from delta_triangle[OF sv C(1)] obtain e where
    "\<delta> s y = Some e" "e \<le> the (\<delta> s v) \<oplus> c" by blast
  then have 1: "the (\<delta> s v) \<oplus> b \<oplus> edp ?p y \<le> the (\<delta> s v) \<oplus> c"
    using PR(3) B(2) by simp
  have 2: "the (\<delta> s v) \<oplus> c \<le> the (\<delta> s v) \<oplus> b \<oplus> edp ?p y"
    using C(2) by (simp add: dpadd_assoc)
  from 1 2 have "the (\<delta> s v) \<oplus> c = the (\<delta> s v) \<oplus> b \<oplus> edp ?p y" by (rule antisym[rotated])
  then show ?case using C(1) PR(3) B(2) by (simp add: dpadd_assoc)
qed

lemma onp_reachable_mid: "onp s y v \<Longrightarrow> reachable v y"
  using onp_split delta_None_iff by blast

text \<open>Key structural lemma (paper Section 2.2): along the selected path
  \<open>\<pi>(s,y)\<close>, the selected path \<open>\<pi>(v,y)\<close> of any intermediate vertex \<open>v\<close>
  is a suffix, i.e., it has the same predecessor of \<open>y\<close>.\<close>
lemma onp_pred_eq:
  assumes O: "onp s y v" and NE: "v \<noteq> y"
  shows "pred v y = pred s y"
proof -
  let ?p = "pred s y"
  from onp_cases_ne[OF O NE] have ys: "y \<noteq> s" and Op: "onp s ?p v" by auto
  have Ry: "reachable s y" using onp_reachable[OF O] by simp
  note PR = pred_props[OF Ry ys]
  have Sy: "the (\<delta> s y) = the (\<delta> s v) \<oplus> the (\<delta> v y)" "\<delta> v y \<noteq> None"
    using onp_split[OF O] by auto
  have Sp: "the (\<delta> s ?p) = the (\<delta> s v) \<oplus> the (\<delta> v ?p)" "\<delta> v ?p \<noteq> None"
    using onp_split[OF Op] by auto
  have "the (\<delta> v y) = the (\<delta> v ?p) \<oplus> edp ?p y"
    using Sy(1) Sp(1) PR(3) by (simp add: dpadd_assoc)
  then have C1: "cand v y ?p"
    using PR(1) Sy(2) Sp(2) unfolding cand_def by auto
  have "?p \<le> x" if C: "cand v y x" for x
  proof -
    from C obtain a where A: "(x,y)\<in>E" "\<delta> v x = Some a" "\<delta> v y = Some (a \<oplus> edp x y)"
      by (rule candD)
    have sv: "\<delta> s v = Some (the (\<delta> s v))"
      using onp_reachable[OF O] onp_reachable[OF Op] reachable_delta by fastforce
    from delta_triangle[OF sv A(2)] obtain c where c: "\<delta> s x = Some c" "c \<le> the (\<delta> s v) \<oplus> a"
      by blast
    from delta_edge[OF c(1) A(1)] obtain e where e: "\<delta> s y = Some e" "e \<le> c \<oplus> edp x y" by blast
    have "c \<oplus> edp x y \<le> the (\<delta> s v) \<oplus> a \<oplus> edp x y" using dpadd_mono[OF c(2)] .
    also have "\<dots> = the (\<delta> s y)" using Sy A(3) by (simp add: dpadd_assoc)
    finally have "c \<oplus> edp x y = e" using e by simp
    then have "cand s y x" using A(1) c(1) e(1) unfolding cand_def by auto
    then show ?thesis by (rule pred_le)
  qed
  then have "?p \<le> pred v y" using pred_cand[of v y] C1 unfolding cand_def
    using cand_ne_src[OF C1] pred_cand[OF _ cand_ne_src[OF C1]] cand_reachable[OF C1] by blast
  moreover have "pred v y \<le> ?p" using pred_le[OF C1] .
  ultimately show ?thesis by simp
qed

lemma onp_src_eq: "onp s s v \<Longrightarrow> v = s"
  by (cases rule: onp.cases) auto

lemma onp_trans': "onp v y z \<Longrightarrow> onp s y v \<Longrightarrow> onp s y z"
proof (induction rule: onp.induct)
  case (onp_here y) then show ?case by (auto intro: onp.onp_here dest: onp_reachable)
next
  case (onp_back y z)
  have yv: "y \<noteq> v" by fact
  have "y \<noteq> s" using onp_back.prems yv onp_src_eq by blast
  have "pred v y = pred s y" using onp_pred_eq[OF onp_back.prems yv[symmetric]] .
  moreover have "onp s (pred s y) v" using onp_cases_ne[OF onp_back.prems yv[symmetric]] by simp
  ultimately have "onp s (pred v y) z" using onp_back.IH by simp
  then show ?case using \<open>y \<noteq> s\<close> \<open>pred v y = pred s y\<close> onp_reachable[OF onp_back.prems]
    by (auto intro: onp.onp_back)
qed

text \<open>Properties of the successor.\<close>
lemma succ_props_aux:
  "reachable s y \<Longrightarrow> y \<noteq> s \<Longrightarrow>
    onp s y (succ s y) \<and> pred s (succ s y) = s \<and> succ s y \<noteq> s \<and> reachable s (succ s y)"
proof (induction "hop s y" arbitrary: y)
  case 0 then show ?case using hop_pred by auto
next
  case (Suc k)
  note PR = pred_props[OF Suc.prems]
  show ?case
  proof (cases "pred s y = s")
    case True
    then show ?thesis
      using Suc.prems succ_unfold[OF Suc.prems] by (auto intro: onp.onp_here)
  next
    case False
    have k: "k = hop s (pred s y)" using Suc.hyps(2) hop_pred[OF Suc.prems] by simp
    note IH = Suc.hyps(1)[OF k PR(2) False]
    then show ?thesis
      using succ_unfold[OF Suc.prems] False Suc.prems by (auto intro: onp.onp_back)
  qed
qed

lemma succ_props:
  assumes "reachable s y" "y \<noteq> s"
  shows "onp s y (succ s y)" "pred s (succ s y) = s" "succ s y \<noteq> s"
    "reachable s (succ s y)"
  using succ_props_aux[OF assms] by auto

lemma succ_edge:
  assumes "reachable s y" "y \<noteq> s"
  shows "(s, succ s y) \<in> E" "\<delta> s (succ s y) = Some (edp s (succ s y))"
proof -
  note SP = succ_props[OF assms]
  have "(pred s (succ s y), succ s y) \<in> E" "\<delta> s (succ s y) = Some (the (\<delta> s s) \<oplus> edp s (succ s y))"
    using pred_props[OF SP(4) SP(3)] SP(2) by auto
  then show "(s, succ s y) \<in> E" "\<delta> s (succ s y) = Some (edp s (succ s y))"
    using SP(2) by auto
qed

text \<open>Lemma 6 (key step of pruning): for \<open>u = succ v t\<close> with \<open>u \<noteq> t\<close>, the
  predecessor \<open>x\<close> of \<open>t\<close> seen from \<open>u\<close> has successor \<open>u\<close> seen from \<open>v\<close>.\<close>
lemma pruning_key:
  assumes R: "reachable v t" "t \<noteq> v" and U: "u = succ v t" "u \<noteq> t"
  shows "pred u t = pred v t" "pred v t \<noteq> v" "succ v (pred v t) = u"
    "reachable v (pred v t)" "the (\<delta> v (pred v t)) < the (\<delta> v t)"
proof -
  note SP = succ_props[OF R]
  show 1: "pred u t = pred v t" using onp_pred_eq[OF SP(1)] U by simp
  show 2: "pred v t \<noteq> v"
  proof
    assume "pred v t = v"
    then have "succ v t = t" using succ_unfold[OF R] by simp
    with U show False by simp
  qed
  show "succ v (pred v t) = u" using succ_unfold[OF R] 2 U by simp
  show "reachable v (pred v t)" using pred_props[OF R] by simp
  show "the (\<delta> v (pred v t)) < the (\<delta> v t)" using pred_cand[OF R] by (rule cand_less)
qed

subsection \<open>Keys\<close>

text \<open>Keys \<open>\<kappa>(s,v) = (\<delta>(s,v), v)\<close>, compared lexicographically, with
  unreachable vertices having key \<open>\<infinity>\<close> (\<open>None\<close>).\<close>
definition kappa :: "nat \<Rightarrow> nat \<Rightarrow> ('w dp \<times> nat)" (\<open>\<kappa>\<close>) where
  "\<kappa> s v = (the (\<delta> s v), v)"

lemma kappa_inj: "\<kappa> s v = \<kappa> s v' \<Longrightarrow> v = v'"
  by (simp add: kappa_def)

lemma key_less_iff: "((a::'w::weight dp, x::nat) < (b, y)) \<longleftrightarrow> a < b \<or> (a = b \<and> x < y)"
  by (auto simp: less_prod_def[of "(a,x)"])

lemma key_le_iff: "((a::'w::weight dp, x::nat) \<le> (b, y)) \<longleftrightarrow> a < b \<or> (a = b \<and> x \<le> y)"
  by (auto simp: less_eq_prod_def[of "(a,x)"])

text \<open>Lemma 3, first part, with the vertex id tie-break: if \<open>t\<close> is reached
  from \<open>s\<close> through \<open>v\<close> optimally, keys below \<open>t\<close> seen from \<open>v\<close> are
  also below \<open>t\<close> seen from \<open>s\<close>.\<close>
lemma kappa_through:
  assumes O: "\<delta> s t = Some (the (\<delta> s v) \<oplus> the (\<delta> v t))" "reachable s v"
    and Z: "reachable v z" and L: "\<kappa> v z < \<kappa> v t"
  shows "reachable s z \<and> \<kappa> s z < \<kappa> s t"
proof -
  have sv: "\<delta> s v = Some (the (\<delta> s v))" using assms reachable_delta by fastforce
  have vz: "\<delta> v z = Some (the (\<delta> v z))" using Z reachable_delta by fastforce
  from delta_triangle[OF sv vz] obtain c where c: "\<delta> s z = Some c" "c \<le> the (\<delta> s v) \<oplus> the (\<delta> v z)"
    by blast
  from L have "the (\<delta> v z) < the (\<delta> v t) \<or> (the (\<delta> v z) = the (\<delta> v t) \<and> z < t)"
    by (simp add: kappa_def; auto simp: le_less)
  then have "c < the (\<delta> s t) \<or> (c \<le> the (\<delta> s t) \<and> z < t)"
  proof
    assume "the (\<delta> v z) < the (\<delta> v t)"
    then have "the (\<delta> s v) \<oplus> the (\<delta> v z) < the (\<delta> s v) \<oplus> the (\<delta> v t)" by simp
    then have "c < the (\<delta> s t)" using c O by (auto intro: le_less_trans)
    then show ?thesis by simp
  next
    assume "the (\<delta> v z) = the (\<delta> v t) \<and> z < t"
    then show ?thesis using c O by auto
  qed
  then show ?thesis using c by (auto simp: kappa_def key_less_iff reachable_iff)
qed

lemma kappa_onp:
  assumes "onp s t v" "reachable v z" "\<kappa> v z < \<kappa> v t"
  shows "reachable s z \<and> \<kappa> s z < \<kappa> s t"
proof -
  from onp_split[OF assms(1)] onp_reachable[OF assms(1)] reachable_delta
  have "\<delta> s t = Some (the (\<delta> s v) \<oplus> the (\<delta> v t))" by fastforce
  then show ?thesis using kappa_through assms onp_reachable by blast
qed

end

end
