section \<open>Graphs, Distance Pairs and the Selected Shortest-Path Tree\<close>
theory PRR_Graph
  imports Complex_Main "HOL-Library.Product_Lexorder"
begin

text \<open>
  This theory formalizes Section 2 (Notation) of
  Kawarabayashi, Kohara, Masuda: \<^emph>\<open>Pruned Report-and-Run\<close> (arXiv:2612.10885),
  for non-negative edge weights from any linearly ordered cancellative
  commutative monoid (class \<open>weight\<close> below).

  Distance pairs \<open>\<delta>(s,v) = (dist(s,v), edge_count(s,v))\<close> are compared lexicographically.
  Instead of the paper's ``lexicographically minimal reversed vertex sequence''
  we define the selected shortest path directly by its predecessor function
  \<open>tree_parent s v\<close> (minimal predecessor id among all optimal last edges); this is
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
type_synonym 'w dist_pair = "'w \<times> nat"

definition dist_pair_add :: "'w::weight dist_pair \<Rightarrow> 'w dist_pair \<Rightarrow> 'w dist_pair" (infixl \<open>\<oplus>\<close> 65) where
  "a \<oplus> b = (fst a + fst b, snd a + snd b)"

lemma dist_pair_add_simps[simp]: "(a,b) \<oplus> (c,d) = (a+c, b+d)"
  by (simp add: dist_pair_add_def)

lemma dist_pair_add_0[simp]: "(0,0) \<oplus> a = a" "a \<oplus> (0,0) = a"
  by (cases a; simp)+

lemma dist_pair_add_assoc: "a \<oplus> b \<oplus> c = a \<oplus> (b \<oplus> c)"
  by (cases a; cases b; cases c; simp add: add.assoc)

lemma dist_pair_add_comm: "a \<oplus> b = b \<oplus> a"
  by (cases a; cases b; simp add: add.commute)

lemma dist_pair_add_mono: "a \<le> b \<Longrightarrow> a \<oplus> c \<le> b \<oplus> c"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dist_pair_add_mono2: "a \<le> b \<Longrightarrow> c \<oplus> a \<le> c \<oplus> b"
  using dist_pair_add_mono[of a b c] by (simp add: dist_pair_add_comm)

lemma dist_pair_add_strict_mono: "a < b \<Longrightarrow> a \<oplus> c < b \<oplus> c"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dist_pair_add_strict_mono2: "a < b \<Longrightarrow> c \<oplus> a < c \<oplus> b"
  using dist_pair_add_strict_mono[of a b c] by (simp add: dist_pair_add_comm)

lemma dist_pair_add_cancel[simp]: "c \<oplus> a = c \<oplus> b \<longleftrightarrow> a = b"
  by (cases a; cases b; cases c; auto)

lemma dist_pair_add_cancel2[simp]: "a \<oplus> c = b \<oplus> c \<longleftrightarrow> a = b"
  by (cases a; cases b; cases c; auto)

lemma dist_pair_add_le_cancel[simp]: "c \<oplus> a \<le> c \<oplus> b \<longleftrightarrow> a \<le> b"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dist_pair_add_less_cancel[simp]: "c \<oplus> a < c \<oplus> b \<longleftrightarrow> a < b"
  by (cases a; cases b; cases c; auto simp: less_eq_prod_def less_prod_def)

lemma dist_pair_add_le_self: "0 \<le> fst b \<Longrightarrow> a \<le> a \<oplus> b"
  by (cases a; cases b; auto simp: less_eq_prod_def less_prod_def le_less)

lemma dist_pair_add_less_self: "0 \<le> fst b \<Longrightarrow> snd b > 0 \<Longrightarrow> a < a \<oplus> b"
  by (cases a; cases b; auto simp: less_eq_prod_def less_prod_def le_less)

lemma dist_pair_ge0_iff: "(0,0) \<le> (a::'w::weight dist_pair) \<longleftrightarrow> 0 \<le> fst a"
  by (cases a; auto simp: less_eq_prod_def less_prod_def le_less)

subsection \<open>Graphs\<close>

text \<open>The definitions are made in a locale without assumptions, so that they
  also have their intended meaning for graphs with negative weights
  (theory \<open>PRR_Johnson\<close>). The lemmas below assume non-negative weights.\<close>

locale weighted_graph =
  fixes n :: nat and E :: "(nat \<times> nat) set" and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::weight"
begin

definition "edge_dist_pair x t = (w x t, 1::nat)"

lemma edge_dist_pair_snd[simp]: "snd (edge_dist_pair x t) = 1" by (simp add: edge_dist_pair_def)

lemma snd_dist_pair_add_edge_dist_pair[simp]: "snd (a \<oplus> edge_dist_pair x t) = Suc (snd a)" by (simp add: edge_dist_pair_def dist_pair_add_def)

text \<open>\<open>has_walk s v d\<close>: there is a walk from \<open>s\<close> to \<open>v\<close> of total distance pair \<open>d\<close>.\<close>
inductive has_walk :: "nat \<Rightarrow> nat \<Rightarrow> 'w dist_pair \<Rightarrow> bool" for s where
  refl: "has_walk s s (0,0)"
| step: "has_walk s x d \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> has_walk s t (d \<oplus> edge_dist_pair x t)"

lemma has_walk_trans: "has_walk u v d2 \<Longrightarrow> has_walk s u d1 \<Longrightarrow> has_walk s v (d1 \<oplus> d2)"
proof (induction rule: has_walk.induct)
  case refl then show ?case by simp
next
  case (step x d t)
  then show ?case using has_walk.step[of s x "d1 \<oplus> d" t] by (simp add: dist_pair_add_assoc)
qed

lemma has_walk_edge: "(x,t)\<in>E \<Longrightarrow> has_walk x t (edge_dist_pair x t)"
  using has_walk.step[OF has_walk.refl] by simp

lemma has_walk_edge_count_pos: "has_walk s v d \<Longrightarrow> v \<noteq> s \<Longrightarrow> snd d > 0"
  by (induction rule: has_walk.induct) (auto simp: dist_pair_add_def)

text \<open>The distance pair \<open>\<delta>(s,v)\<close>; \<open>None\<close> encodes \<open>\<infinity>\<close> (unreachable).\<close>
definition delta :: "nat \<Rightarrow> nat \<Rightarrow> 'w dist_pair option" (\<open>\<delta>\<close>) where
  "\<delta> s v = (if \<exists>d. has_walk s v d then Some (Min {d. has_walk s v d \<and> snd d \<le> n}) else None)"

definition "reachable s v \<longleftrightarrow> (\<exists>d. has_walk s v d)"

text \<open>\<open>parent_candidate s v x\<close>: \<open>(x,v)\<close> is the last edge of some optimal (distance pair) walk.\<close>
definition parent_candidate :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "parent_candidate s v x \<longleftrightarrow> (x,v)\<in>E \<and> (\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edge_dist_pair x v))"

definition tree_parent :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tree_parent s v = (LEAST x. parent_candidate s v x)"

end

locale prr_graph = weighted_graph n E w for n E and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::weight" +
  assumes E_sub: "E \<subseteq> {..<n} \<times> {..<n}"
    and w_nonneg: "(x,t) \<in> E \<Longrightarrow> 0 \<le> w x t"
begin

abbreviation "V \<equiv> {..<n}"

lemma E_V: "(x,y)\<in>E \<Longrightarrow> x<n \<and> y<n" using E_sub by auto

lemma finite_E[simp, intro!]: "finite E"
  using E_sub finite_subset by blast





lemma has_walk_V: "has_walk s v d \<Longrightarrow> v = s \<or> v < n"
  by (induction rule: has_walk.induct) (auto dest: E_V)



lemma edge_dist_pair_nonneg: "(x,t)\<in>E \<Longrightarrow> 0 \<le> fst (edge_dist_pair x t)"
  by (simp add: edge_dist_pair_def w_nonneg)

lemma has_walk_nonneg: "has_walk s v d \<Longrightarrow> 0 \<le> fst d"
  by (induction rule: has_walk.induct) (auto simp: edge_dist_pair_def dest!: w_nonneg intro: add_nonneg_nonneg)

subsubsection \<open>Existence of minimal walks\<close>

text \<open>Over \<^typ>\<open>nat\<close> the minimum of the reachable distance pairs could be
  taken with \<open>LEAST\<close>; for a general (e.g.\ dense) weight type we show that
  every walk can be shortcut to a simple one that is no longer, and that
  there are only finitely many distance pairs of bounded hop count.\<close>

text \<open>Simple walks, as reversed vertex lists (current end first).\<close>
inductive simple_walk :: "nat \<Rightarrow> nat list \<Rightarrow> 'w dist_pair \<Rightarrow> bool" for s where
  simple_walk_refl: "simple_walk s [s] (0,0)"
| simple_walk_step: "simple_walk s (x#p) d \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> t \<notin> set (x#p) \<Longrightarrow> simple_walk s (t#x#p) (d \<oplus> edge_dist_pair x t)"

lemma simple_walk_props: "simple_walk s p d \<Longrightarrow>
    p \<noteq> [] \<and> has_walk s (hd p) d \<and> distinct p \<and> length p = Suc (snd d) \<and> set p \<subseteq> insert s V"
  by (induction rule: simple_walk.induct) (auto intro: has_walk.intros dest: E_V)

lemma simple_walk_cut: "simple_walk s p d \<Longrightarrow> t \<in> set p \<Longrightarrow> \<exists>p' d'. simple_walk s p' d' \<and> hd p' = t \<and> d' \<le> d"
proof (induction rule: simple_walk.induct)
  case simple_walk_refl then show ?case by (auto intro!: exI[of _ "[s]"] simple_walk.intros)
next
  case (simple_walk_step x p d t')
  show ?case
  proof (cases "t = t'")
    case True then show ?thesis using simple_walk.simple_walk_step[OF simple_walk_step.hyps] by fastforce
  next
    case False
    then obtain p' d' where "simple_walk s p' d'" "hd p' = t" "d' \<le> d"
      using simple_walk_step by auto
    moreover have "d \<le> d \<oplus> edge_dist_pair x t'" using edge_dist_pair_nonneg[OF simple_walk_step.hyps(2)] by (rule dist_pair_add_le_self)
    ultimately show ?thesis by (blast intro: order_trans)
  qed
qed

lemma has_walk_simple_walk: "has_walk s v d \<Longrightarrow> \<exists>p d'. simple_walk s p d' \<and> hd p = v \<and> d' \<le> d"
proof (induction rule: has_walk.induct)
  case refl then show ?case by (auto intro!: exI[of _ "[s]"] simple_walk.intros)
next
  case (step x d t)
  then obtain p d' where P: "simple_walk s p d'" "hd p = x" "d' \<le> d" by blast
  then obtain p0 where p: "p = x # p0" using simple_walk_props[OF P(1)] by (cases p) auto
  have le: "d \<le> d \<oplus> edge_dist_pair x t" using edge_dist_pair_nonneg[OF step.hyps(2)] by (rule dist_pair_add_le_self)
  show ?case
  proof (cases "t \<in> set p")
    case True
    then show ?thesis using simple_walk_cut[OF P(1) True] P(3) le by (blast intro: order_trans)
  next
    case False
    then have "simple_walk s (t#p) (d' \<oplus> edge_dist_pair x t)" using P(1) step.hyps(2) p by (auto intro: simple_walk.intros)
    then show ?thesis using dist_pair_add_mono[OF P(3)] by fastforce
  qed
qed

lemma has_walk_short: "has_walk s v d \<Longrightarrow> \<exists>d'. has_walk s v d' \<and> d' \<le> d \<and> snd d' \<le> n"
proof -
  assume "has_walk s v d"
  then obtain p d' where P: "simple_walk s p d'" "hd p = v" "d' \<le> d" using has_walk_simple_walk by blast
  note SP = simple_walk_props[OF P(1)]
  have "length p \<le> card (insert s V)"
    using SP distinct_card[of p] card_mono[of "insert s V" "set p"] by auto
  also have "\<dots> \<le> Suc n" using card_insert_le_m1[of "Suc n" V s] by simp
  finally show ?thesis using SP P by auto
qed

lemma finite_has_walk_hops: "finite {d. has_walk s v d \<and> snd d = k}"
proof (induction k arbitrary: v)
  case 0
  have "{d. has_walk s v d \<and> snd d = 0} \<subseteq> {(0,0)}"
    by (auto elim: has_walk.cases simp: dist_pair_add_def)
  then show ?case by (rule finite_subset) simp
next
  case (Suc k)
  have "{d. has_walk s v d \<and> snd d = Suc k} \<subseteq>
      (\<Union>e\<in>E. (\<lambda>d. d \<oplus> edge_dist_pair (fst e) (snd e)) ` {d. has_walk s (fst e) d \<and> snd d = k})"
  proof
    fix d assume "d \<in> {d. has_walk s v d \<and> snd d = Suc k}"
    then have R: "has_walk s v d" "snd d = Suc k" by auto
    from R(1) show "d \<in> (\<Union>e\<in>E. (\<lambda>d. d \<oplus> edge_dist_pair (fst e) (snd e)) ` {d. has_walk s (fst e) d \<and> snd d = k})"
    proof (cases rule: has_walk.cases)
      case refl then show ?thesis using R(2) by simp
    next
      case (step x d0)
      then have "snd d0 = k" using R(2) by simp
      then show ?thesis using step by (intro UN_I[of "(x,v)"] image_eqI[of _ _ d0]) auto
    qed
  qed
  then show ?case by (rule finite_subset) (auto intro: Suc.IH)
qed

lemma finite_has_walk_short: "finite {d. has_walk s v d \<and> snd d \<le> k}"
proof -
  have "{d. has_walk s v d \<and> snd d \<le> k} = (\<Union>j\<le>k. {d. has_walk s v d \<and> snd d = j})" by auto
  then show ?thesis using finite_has_walk_hops by simp
qed



lemma delta_None_iff: "\<delta> s v = None \<longleftrightarrow> \<not>reachable s v"
  by (auto simp: delta_def reachable_def)

lemma reachable_iff: "reachable s v \<longleftrightarrow> \<delta> s v \<noteq> None"
  by (auto simp: delta_None_iff)

lemma delta_SomeD: "\<delta> s v = Some d \<Longrightarrow> has_walk s v d"
proof -
  assume D: "\<delta> s v = Some d"
  then obtain d1 where "has_walk s v d1" by (auto simp: delta_def split: if_splits)
  then obtain d' where "has_walk s v d'" "snd d' \<le> n" using has_walk_short by blast
  then have "Min {d. has_walk s v d \<and> snd d \<le> n} \<in> {d. has_walk s v d \<and> snd d \<le> n}"
    using finite_has_walk_short by (intro Min_in) auto
  then show ?thesis using D by (auto simp: delta_def split: if_splits)
qed

lemma delta_le: "has_walk s v d \<Longrightarrow> \<exists>d0. \<delta> s v = Some d0 \<and> d0 \<le> d"
proof -
  assume R: "has_walk s v d"
  then obtain d' where d': "has_walk s v d'" "d' \<le> d" "snd d' \<le> n" using has_walk_short by blast
  then have "Min {d. has_walk s v d \<and> snd d \<le> n} \<le> d'"
    using finite_has_walk_short by (intro Min_le) auto
  then show ?thesis using R d' by (auto simp: delta_def)
qed

lemma delta_minimal: "\<delta> s v = Some d0 \<Longrightarrow> has_walk s v d \<Longrightarrow> d0 \<le> d"
  using delta_le by fastforce

lemma reachable_delta: "reachable s v \<Longrightarrow> \<exists>d. \<delta> s v = Some d"
  by (auto simp: reachable_def dest: delta_le)

lemma delta_nonneg: "\<delta> s v = Some d \<Longrightarrow> (0,0) \<le> d"
  using has_walk_nonneg[OF delta_SomeD] by (simp add: dist_pair_ge0_iff)

lemma delta_pos: "\<delta> s v = Some d \<Longrightarrow> v \<noteq> s \<Longrightarrow> (0,0) < d"
proof -
  assume D: "\<delta> s v = Some d" and NE: "v \<noteq> s"
  have "0 \<le> fst d" "0 < snd d"
    using has_walk_nonneg[OF delta_SomeD[OF D]] has_walk_edge_count_pos[OF delta_SomeD[OF D] NE] by auto
  then show ?thesis by (simp add: less_prod_def)
qed

lemma delta_self[simp]: "\<delta> s s = Some (0,0)"
proof -
  obtain d0 where "\<delta> s s = Some d0" "d0 \<le> (0,0)"
    using delta_le[OF has_walk.refl] by blast
  then show ?thesis using delta_nonneg[of s s d0] by auto
qed

lemma reachable_refl[simp]: "reachable s s"
  using has_walk.refl reachable_def by blast

lemma delta_edge_count_pos: "\<delta> s v = Some d \<Longrightarrow> v \<noteq> s \<Longrightarrow> snd d > 0"
  using delta_SomeD has_walk_edge_count_pos by blast

lemma reachable_V: "reachable s v \<Longrightarrow> v = s \<or> v < n"
  using has_walk_V reachable_def by blast

text \<open>Triangle inequalities.\<close>
lemma delta_triangle:
  assumes "\<delta> s u = Some a" "\<delta> u v = Some b"
  shows "\<exists>c. \<delta> s v = Some c \<and> c \<le> a \<oplus> b"
  using delta_le[OF has_walk_trans[OF delta_SomeD[OF assms(2)] delta_SomeD[OF assms(1)]]] .

lemma delta_edge:
  assumes "\<delta> s x = Some a" "(x,t)\<in>E"
  shows "\<exists>c. \<delta> s t = Some c \<and> c \<le> a \<oplus> edge_dist_pair x t"
  using delta_le[OF has_walk.step[OF delta_SomeD[OF assms(1)] assms(2)]] .

lemma reachable_edge: "reachable s x \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> reachable s t"
  by (auto simp: reachable_def intro: has_walk.step)

lemma reachable_trans: "reachable s u \<Longrightarrow> reachable u v \<Longrightarrow> reachable s v"
  by (auto simp: reachable_def intro: has_walk_trans)

text \<open>Bellman equation: the last edge of an optimal walk.\<close>
lemma delta_bellman:
  assumes D: "\<delta> s v = Some d" and NE: "v \<noteq> s"
  shows "\<exists>x a. (x,v)\<in>E \<and> \<delta> s x = Some a \<and> d = a \<oplus> edge_dist_pair x v"
proof -
  from delta_SomeD[OF D] have "has_walk s v d" .
  then obtain x d' where R: "has_walk s x d'" "(x,v)\<in>E" "d = d' \<oplus> edge_dist_pair x v"
    using NE by (cases rule: has_walk.cases) auto
  from delta_le[OF R(1)] obtain a where A: "\<delta> s x = Some a" "a \<le> d'" by blast
  have "has_walk s v (a \<oplus> edge_dist_pair x v)" using has_walk.step[OF delta_SomeD[OF A(1)] R(2)] .
  with D have "d \<le> a \<oplus> edge_dist_pair x v" by (rule delta_minimal)
  moreover have "a \<oplus> edge_dist_pair x v \<le> d" using dist_pair_add_mono[OF A(2)] R(3) by simp
  ultimately show ?thesis using A R by (intro exI[of _ x] exI[of _ a]) auto
qed

subsection \<open>Selected predecessor and successor\<close>



lemma ex_parent_candidate: "reachable s v \<Longrightarrow> v \<noteq> s \<Longrightarrow> \<exists>x. parent_candidate s v x"
  using delta_bellman reachable_delta unfolding parent_candidate_def by fastforce

lemma tree_parent_candidate: "reachable s v \<Longrightarrow> v \<noteq> s \<Longrightarrow> parent_candidate s v (tree_parent s v)"
  unfolding tree_parent_def using ex_parent_candidate by (blast intro: LeastI_ex)

lemma tree_parent_le: "parent_candidate s v x \<Longrightarrow> tree_parent s v \<le> x"
  unfolding tree_parent_def by (rule Least_le)

lemma parent_candidateD:
  assumes "parent_candidate s v x"
  obtains a where "(x,v)\<in>E" "\<delta> s x = Some a" "\<delta> s v = Some (a \<oplus> edge_dist_pair x v)"
  using assms unfolding parent_candidate_def by blast

lemma parent_candidate_reachable: "parent_candidate s v x \<Longrightarrow> reachable s x \<and> reachable s v"
  by (auto elim!: parent_candidateD simp: reachable_iff)

lemma parent_candidate_less: "parent_candidate s v x \<Longrightarrow> the (\<delta> s x) < the (\<delta> s v)"
  by (auto elim!: parent_candidateD intro!: dist_pair_add_less_self edge_dist_pair_nonneg)

lemma parent_candidate_ne: "parent_candidate s v x \<Longrightarrow> x \<noteq> v"
  using parent_candidate_less by fastforce

lemma parent_candidate_ne_source: "parent_candidate s v x \<Longrightarrow> v \<noteq> s"
proof
  assume "parent_candidate s v x" "v = s"
  then have "the (\<delta> s x) < (0,0)" using parent_candidate_less by fastforce
  moreover have "(0,0) \<le> the (\<delta> s x)"
    using \<open>parent_candidate s v x\<close> delta_nonneg by (auto elim!: parent_candidateD)
  ultimately show False by simp
qed

lemma tree_parent_props:
  assumes "reachable s v" "v \<noteq> s"
  shows "(tree_parent s v, v) \<in> E" "reachable s (tree_parent s v)"
    "\<delta> s v = Some (the (\<delta> s (tree_parent s v)) \<oplus> edge_dist_pair (tree_parent s v) v)"
    "tree_parent s v < n" "tree_parent s v \<noteq> v"
  using tree_parent_candidate[OF assms] E_V parent_candidate_ne[OF tree_parent_candidate[OF assms]]
  by (auto elim!: parent_candidateD simp: reachable_iff)

definition "edge_count s v = snd (the (\<delta> s v))"

lemma edge_count_tree_parent: "reachable s v \<Longrightarrow> v \<noteq> s \<Longrightarrow> edge_count s v = Suc (edge_count s (tree_parent s v))"
  using tree_parent_props(3)[of s v] by (simp add: edge_count_def edge_dist_pair_def dist_pair_add_def)

text \<open>Successor of the source on the selected path (first edge), by
  recursion on the hop count.\<close>
fun tree_first_hop_aux :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tree_first_hop_aux s 0 y = y"
| "tree_first_hop_aux s (Suc k) y = (if tree_parent s y = s then y else tree_first_hop_aux s k (tree_parent s y))"

definition tree_first_hop :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tree_first_hop s y = tree_first_hop_aux s (edge_count s y) y"

lemma tree_first_hop_unfold:
  "reachable s y \<Longrightarrow> y \<noteq> s \<Longrightarrow> tree_first_hop s y = (if tree_parent s y = s then y else tree_first_hop s (tree_parent s y))"
  by (simp add: tree_first_hop_def edge_count_tree_parent)

subsection \<open>Vertices on the selected path\<close>

text \<open>\<open>on_tree_path s y v\<close>: \<open>v\<close> lies on the selected path \<open>\<pi>(s,y)\<close>.\<close>
inductive on_tree_path :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for s where
  on_tree_path_here: "reachable s y \<Longrightarrow> on_tree_path s y y"
| on_tree_path_back: "on_tree_path s (tree_parent s y) v \<Longrightarrow> y \<noteq> s \<Longrightarrow> reachable s y \<Longrightarrow> on_tree_path s y v"

lemma on_tree_path_reachable: "on_tree_path s y v \<Longrightarrow> reachable s y \<and> reachable s v"
  by (induction rule: on_tree_path.induct) auto

lemma on_tree_path_source: "reachable s y \<Longrightarrow> on_tree_path s y s"
proof (induction "edge_count s y" arbitrary: y)
  case 0
  then have "y = s" using edge_count_tree_parent[of s y] by (cases "y = s") auto
  then show ?case using on_tree_path.on_tree_path_here 0 by simp
next
  case (Suc k)
  show ?case proof (cases "y = s")
    case True then show ?thesis using on_tree_path.on_tree_path_here Suc by simp
  next
    case False
    with Suc have "edge_count s (tree_parent s y) = k" "reachable s (tree_parent s y)"
      using edge_count_tree_parent tree_parent_props by auto
    with Suc False show ?thesis by (auto intro: on_tree_path.on_tree_path_back)
  qed
qed

lemma on_tree_path_tree_parent: "reachable s y \<Longrightarrow> y \<noteq> s \<Longrightarrow> on_tree_path s y (tree_parent s y)"
  by (auto intro: on_tree_path.intros tree_parent_props)

lemma on_tree_path_cases_ne: "on_tree_path s y v \<Longrightarrow> v \<noteq> y \<Longrightarrow> y \<noteq> s \<and> on_tree_path s (tree_parent s y) v"
  by (cases rule: on_tree_path.cases) auto

text \<open>Optimal substructure: the selected path splits at any of its vertices.\<close>
lemma on_tree_path_split:
  assumes "on_tree_path s y v"
  shows "\<delta> v y \<noteq> None \<and> the (\<delta> s y) = the (\<delta> s v) \<oplus> the (\<delta> v y)"
  using assms
proof (induction rule: on_tree_path.induct)
  case (on_tree_path_here y) then show ?case by simp
next
  case (on_tree_path_back y v)
  let ?p = "tree_parent s y"
  from on_tree_path_back.IH obtain b where B: "\<delta> v ?p = Some b"
    "the (\<delta> s ?p) = the (\<delta> s v) \<oplus> b" by auto
  have PR: "(?p,y)\<in>E" "reachable s ?p"
    "\<delta> s y = Some (the (\<delta> s ?p) \<oplus> edge_dist_pair ?p y)"
    using tree_parent_props on_tree_path_back.hyps by auto
  from delta_edge[OF B(1) PR(1)] obtain c where C: "\<delta> v y = Some c" "c \<le> b \<oplus> edge_dist_pair ?p y"
    by blast
  have sv: "\<delta> s v = Some (the (\<delta> s v))"
    using on_tree_path_reachable[OF on_tree_path_back.hyps(1)] reachable_delta by fastforce
  from delta_triangle[OF sv C(1)] obtain e where
    "\<delta> s y = Some e" "e \<le> the (\<delta> s v) \<oplus> c" by blast
  then have 1: "the (\<delta> s v) \<oplus> b \<oplus> edge_dist_pair ?p y \<le> the (\<delta> s v) \<oplus> c"
    using PR(3) B(2) by simp
  have 2: "the (\<delta> s v) \<oplus> c \<le> the (\<delta> s v) \<oplus> b \<oplus> edge_dist_pair ?p y"
    using C(2) by (simp add: dist_pair_add_assoc)
  from 1 2 have "the (\<delta> s v) \<oplus> c = the (\<delta> s v) \<oplus> b \<oplus> edge_dist_pair ?p y" by (rule antisym[rotated])
  then show ?case using C(1) PR(3) B(2) by (simp add: dist_pair_add_assoc)
qed

lemma on_tree_path_reachable_mid: "on_tree_path s y v \<Longrightarrow> reachable v y"
  using on_tree_path_split delta_None_iff by blast

text \<open>Key structural lemma (paper Section 2.2): along the selected path
  \<open>\<pi>(s,y)\<close>, the selected path \<open>\<pi>(v,y)\<close> of any intermediate vertex \<open>v\<close>
  is a suffix, i.e., it has the same predecessor of \<open>y\<close>.\<close>
lemma on_tree_path_tree_parent_eq:
  assumes O: "on_tree_path s y v" and NE: "v \<noteq> y"
  shows "tree_parent v y = tree_parent s y"
proof -
  let ?p = "tree_parent s y"
  from on_tree_path_cases_ne[OF O NE] have ys: "y \<noteq> s" and Op: "on_tree_path s ?p v" by auto
  have Ry: "reachable s y" using on_tree_path_reachable[OF O] by simp
  note PR = tree_parent_props[OF Ry ys]
  have Sy: "the (\<delta> s y) = the (\<delta> s v) \<oplus> the (\<delta> v y)" "\<delta> v y \<noteq> None"
    using on_tree_path_split[OF O] by auto
  have Sp: "the (\<delta> s ?p) = the (\<delta> s v) \<oplus> the (\<delta> v ?p)" "\<delta> v ?p \<noteq> None"
    using on_tree_path_split[OF Op] by auto
  have "the (\<delta> v y) = the (\<delta> v ?p) \<oplus> edge_dist_pair ?p y"
    using Sy(1) Sp(1) PR(3) by (simp add: dist_pair_add_assoc)
  then have C1: "parent_candidate v y ?p"
    using PR(1) Sy(2) Sp(2) unfolding parent_candidate_def by auto
  have "?p \<le> x" if C: "parent_candidate v y x" for x
  proof -
    from C obtain a where A: "(x,y)\<in>E" "\<delta> v x = Some a" "\<delta> v y = Some (a \<oplus> edge_dist_pair x y)"
      by (rule parent_candidateD)
    have sv: "\<delta> s v = Some (the (\<delta> s v))"
      using on_tree_path_reachable[OF O] on_tree_path_reachable[OF Op] reachable_delta by fastforce
    from delta_triangle[OF sv A(2)] obtain c where c: "\<delta> s x = Some c" "c \<le> the (\<delta> s v) \<oplus> a"
      by blast
    from delta_edge[OF c(1) A(1)] obtain e where e: "\<delta> s y = Some e" "e \<le> c \<oplus> edge_dist_pair x y" by blast
    have "c \<oplus> edge_dist_pair x y \<le> the (\<delta> s v) \<oplus> a \<oplus> edge_dist_pair x y" using dist_pair_add_mono[OF c(2)] .
    also have "\<dots> = the (\<delta> s y)" using Sy A(3) by (simp add: dist_pair_add_assoc)
    finally have "c \<oplus> edge_dist_pair x y = e" using e by simp
    then have "parent_candidate s y x" using A(1) c(1) e(1) unfolding parent_candidate_def by auto
    then show ?thesis by (rule tree_parent_le)
  qed
  then have "?p \<le> tree_parent v y" using tree_parent_candidate[of v y] C1 unfolding parent_candidate_def
    using parent_candidate_ne_source[OF C1] tree_parent_candidate[OF _ parent_candidate_ne_source[OF C1]] parent_candidate_reachable[OF C1] by blast
  moreover have "tree_parent v y \<le> ?p" using tree_parent_le[OF C1] .
  ultimately show ?thesis by simp
qed

lemma on_tree_path_source_eq: "on_tree_path s s v \<Longrightarrow> v = s"
  by (cases rule: on_tree_path.cases) auto

lemma on_tree_path_trans': "on_tree_path v y z \<Longrightarrow> on_tree_path s y v \<Longrightarrow> on_tree_path s y z"
proof (induction rule: on_tree_path.induct)
  case (on_tree_path_here y) then show ?case by (auto intro: on_tree_path.on_tree_path_here dest: on_tree_path_reachable)
next
  case (on_tree_path_back y z)
  have yv: "y \<noteq> v" by fact
  have "y \<noteq> s" using on_tree_path_back.prems yv on_tree_path_source_eq by blast
  have "tree_parent v y = tree_parent s y" using on_tree_path_tree_parent_eq[OF on_tree_path_back.prems yv[symmetric]] .
  moreover have "on_tree_path s (tree_parent s y) v" using on_tree_path_cases_ne[OF on_tree_path_back.prems yv[symmetric]] by simp
  ultimately have "on_tree_path s (tree_parent v y) z" using on_tree_path_back.IH by simp
  then show ?case using \<open>y \<noteq> s\<close> \<open>tree_parent v y = tree_parent s y\<close> on_tree_path_reachable[OF on_tree_path_back.prems]
    by (auto intro: on_tree_path.on_tree_path_back)
qed

text \<open>Properties of the successor.\<close>
lemma tree_first_hop_props_aux:
  "reachable s y \<Longrightarrow> y \<noteq> s \<Longrightarrow>
    on_tree_path s y (tree_first_hop s y) \<and> tree_parent s (tree_first_hop s y) = s \<and> tree_first_hop s y \<noteq> s \<and> reachable s (tree_first_hop s y)"
proof (induction "edge_count s y" arbitrary: y)
  case 0 then show ?case using edge_count_tree_parent by auto
next
  case (Suc k)
  note PR = tree_parent_props[OF Suc.prems]
  show ?case
  proof (cases "tree_parent s y = s")
    case True
    then show ?thesis
      using Suc.prems tree_first_hop_unfold[OF Suc.prems] by (auto intro: on_tree_path.on_tree_path_here)
  next
    case False
    have k: "k = edge_count s (tree_parent s y)" using Suc.hyps(2) edge_count_tree_parent[OF Suc.prems] by simp
    note IH = Suc.hyps(1)[OF k PR(2) False]
    then show ?thesis
      using tree_first_hop_unfold[OF Suc.prems] False Suc.prems by (auto intro: on_tree_path.on_tree_path_back)
  qed
qed

lemma tree_first_hop_props:
  assumes "reachable s y" "y \<noteq> s"
  shows "on_tree_path s y (tree_first_hop s y)" "tree_parent s (tree_first_hop s y) = s" "tree_first_hop s y \<noteq> s"
    "reachable s (tree_first_hop s y)"
  using tree_first_hop_props_aux[OF assms] by auto

lemma tree_first_hop_edge:
  assumes "reachable s y" "y \<noteq> s"
  shows "(s, tree_first_hop s y) \<in> E" "\<delta> s (tree_first_hop s y) = Some (edge_dist_pair s (tree_first_hop s y))"
proof -
  note SP = tree_first_hop_props[OF assms]
  have "(tree_parent s (tree_first_hop s y), tree_first_hop s y) \<in> E" "\<delta> s (tree_first_hop s y) = Some (the (\<delta> s s) \<oplus> edge_dist_pair s (tree_first_hop s y))"
    using tree_parent_props[OF SP(4) SP(3)] SP(2) by auto
  then show "(s, tree_first_hop s y) \<in> E" "\<delta> s (tree_first_hop s y) = Some (edge_dist_pair s (tree_first_hop s y))"
    using SP(2) by auto
qed

text \<open>Lemma 6 (key step of pruning): for \<open>u = tree_first_hop v t\<close> with \<open>u \<noteq> t\<close>, the
  predecessor \<open>x\<close> of \<open>t\<close> seen from \<open>u\<close> has successor \<open>u\<close> seen from \<open>v\<close>.\<close>
lemma pruning_key:
  assumes R: "reachable v t" "t \<noteq> v" and U: "u = tree_first_hop v t" "u \<noteq> t"
  shows "tree_parent u t = tree_parent v t" "tree_parent v t \<noteq> v" "tree_first_hop v (tree_parent v t) = u"
    "reachable v (tree_parent v t)" "the (\<delta> v (tree_parent v t)) < the (\<delta> v t)"
proof -
  note SP = tree_first_hop_props[OF R]
  show 1: "tree_parent u t = tree_parent v t" using on_tree_path_tree_parent_eq[OF SP(1)] U by simp
  show 2: "tree_parent v t \<noteq> v"
  proof
    assume "tree_parent v t = v"
    then have "tree_first_hop v t = t" using tree_first_hop_unfold[OF R] by simp
    with U show False by simp
  qed
  show "tree_first_hop v (tree_parent v t) = u" using tree_first_hop_unfold[OF R] 2 U by simp
  show "reachable v (tree_parent v t)" using tree_parent_props[OF R] by simp
  show "the (\<delta> v (tree_parent v t)) < the (\<delta> v t)" using tree_parent_candidate[OF R] by (rule parent_candidate_less)
qed

subsection \<open>Keys\<close>

text \<open>Keys \<open>\<kappa>(s,v) = (\<delta>(s,v), v)\<close>, compared lexicographically, with
  unreachable vertices having key \<open>\<infinity>\<close> (\<open>None\<close>).\<close>
definition kappa :: "nat \<Rightarrow> nat \<Rightarrow> ('w dist_pair \<times> nat)" (\<open>\<kappa>\<close>) where
  "\<kappa> s v = (the (\<delta> s v), v)"

lemma kappa_inj: "\<kappa> s v = \<kappa> s v' \<Longrightarrow> v = v'"
  by (simp add: kappa_def)

lemma key_less_iff: "((a::'w::weight dist_pair, x::nat) < (b, y)) \<longleftrightarrow> a < b \<or> (a = b \<and> x < y)"
  by (auto simp: less_prod_def[of "(a,x)"])

lemma key_le_iff: "((a::'w::weight dist_pair, x::nat) \<le> (b, y)) \<longleftrightarrow> a < b \<or> (a = b \<and> x \<le> y)"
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

lemma kappa_on_tree_path:
  assumes "on_tree_path s t v" "reachable v z" "\<kappa> v z < \<kappa> v t"
  shows "reachable s z \<and> \<kappa> s z < \<kappa> s t"
proof -
  from on_tree_path_split[OF assms(1)] on_tree_path_reachable[OF assms(1)] reachable_delta
  have "\<delta> s t = Some (the (\<delta> s v) \<oplus> the (\<delta> v t))" by fastforce
  then show ?thesis using kappa_through assms on_tree_path_reachable by blast
qed

end

end
