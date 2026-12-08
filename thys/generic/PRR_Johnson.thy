section \<open>Negative Weights: Johnson's Reweighting\<close>
theory PRR_Johnson
  imports PRR_Algorithm
begin

text \<open>
  For a graph whose weights may be negative, Johnson's technique computes a
  potential \<open>h\<close> with Bellman--Ford and runs PR\&R on the reweighted graph
  \<open>w\<^sub>h(x,t) = w(x,t) + h(x) - h(t) \<ge> 0\<close>. This theory proves, for any linearly
  ordered abelian group of weights (\<^typ>\<open>int\<close>, \<^typ>\<open>rat\<close>, \<^typ>\<open>real\<close>, \<dots>):
  \<^item> reweighting shifts the length of every walk from \<open>s\<close> to \<open>v\<close> by
    \<open>h(s) - h(v)\<close> and keeps its number of edges, so the lexicographically
    shortest distance pairs of the two graphs correspond (\<open>delta_reweight\<close>), and the
    distance pair \<open>\<delta>\<close> of the original graph is the minimum over \<^emph>\<open>all\<close> walks
    (\<open>delta_SomeD'\<close>, \<open>delta_minimal'\<close>);
  \<^item> \<open>n\<close> rounds of Bellman--Ford from the zero potential yield a feasible
    potential if and only if there is no negative cycle (\<open>bellman_ford_ok_iff\<close>);
  \<^item> the whole algorithm \<open>johnson\<close> reports a negative cycle exactly when
    there is one and otherwise returns \<open>\<delta>\<close> (\<open>johnson_None\<close>, \<open>johnson_Some\<close>).
\<close>

subclass (in linordered_ab_group_add) weight ..

subsection \<open>Graphs with arbitrary weights\<close>

locale johnson_graph = weighted_graph n E w for n E and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::linordered_ab_group_add" +
  assumes E_sub: "E \<subseteq> {..<n} \<times> {..<n}"
begin

lemma E_V: "(x,y)\<in>E \<Longrightarrow> x<n \<and> y<n" using E_sub by auto

text \<open>A negative cycle is a closed walk of negative length.\<close>
definition negative_cycle :: bool where
  "negative_cycle \<longleftrightarrow> (\<exists>v d. has_walk v v d \<and> fst d < 0)"

text \<open>Reweighting with a potential \<open>h\<close>, and feasibility of \<open>h\<close>.\<close>
definition reweight :: "(nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w" where
  "reweight h x t = w x t + h x - h t"

definition feasible :: "(nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "feasible h \<longleftrightarrow> (\<forall>x t. (x,t) \<in> E \<longrightarrow> 0 \<le> reweight h x t)"

lemma feasible_prr_graph: "feasible h \<Longrightarrow> prr_graph n E (reweight h)"
  by unfold_locales (use E_sub in \<open>auto simp: feasible_def\<close>)

subsubsection \<open>Reweighting shifts walk lengths\<close>

lemma has_walk_reweight_fwd:
  "has_walk s v d \<Longrightarrow> weighted_graph.has_walk E (reweight h) s v (fst d + h s - h v, snd d)"
proof (induction rule: has_walk.induct)
  case refl then show ?case using weighted_graph.has_walk.refl[of E "reweight h" s] by simp
next
  case (step x d t)
  have "weighted_graph.has_walk E (reweight h) s t ((fst d + h s - h x, snd d) \<oplus> weighted_graph.edge_dist_pair (reweight h) x t)"
    by (rule weighted_graph.has_walk.step[OF step.IH step.hyps(2)])
  moreover have "(fst d + h s - h x, snd d) \<oplus> weighted_graph.edge_dist_pair (reweight h) x t
      = (fst (d \<oplus> edge_dist_pair x t) + h s - h t, snd (d \<oplus> edge_dist_pair x t))"
    by (simp add: weighted_graph.edge_dist_pair_def edge_dist_pair_def reweight_def dist_pair_add_def algebra_simps)
  ultimately show ?case by simp
qed

lemma has_walk_reweight_bwd:
  assumes "weighted_graph.has_walk E (reweight h) s v d"
  shows "has_walk s v (fst d - h s + h v, snd d)"
proof -
  interpret G: weighted_graph n E "reweight h" .
  show ?thesis using assms
  proof (induction rule: G.has_walk.induct)
    case refl then show ?case using has_walk.refl[of s] by simp
  next
    case (step x d t)
    have "has_walk s t ((fst d - h s + h x, snd d) \<oplus> edge_dist_pair x t)"
      by (rule has_walk.step[OF step.IH step.hyps(2)])
    moreover have "(fst d - h s + h x, snd d) \<oplus> edge_dist_pair x t
        = (fst (d \<oplus> G.edge_dist_pair x t) - h s + h t, snd (d \<oplus> G.edge_dist_pair x t))"
      by (simp add: G.edge_dist_pair_def edge_dist_pair_def reweight_def dist_pair_add_def algebra_simps)
    ultimately show ?case by simp
  qed
qed

lemma has_walk_reweight: "has_walk s v (a,k) \<longleftrightarrow> weighted_graph.has_walk E (reweight h) s v (a + h s - h v, k)"
  using has_walk_reweight_fwd[of s v "(a,k)" h] has_walk_reweight_bwd[of h s v "(a + h s - h v, k)"]
  by (auto simp: algebra_simps)

lemma has_walk_reweight': "weighted_graph.has_walk E (reweight h) s v (a,k) \<longleftrightarrow> has_walk s v (a - h s + h v, k)"
  using has_walk_reweight[of s v "a - h s + h v" k h] by (simp add: algebra_simps)

lemma feasible_no_negative_cycle: "feasible h \<Longrightarrow> \<not> negative_cycle"
proof
  assume F: "feasible h" and "negative_cycle"
  then obtain v d where R: "has_walk v v d" "fst d < 0" by (auto simp: negative_cycle_def)
  interpret G': prr_graph n E "reweight h" by (rule feasible_prr_graph[OF F])
  have "G'.has_walk v v (fst d, snd d)" using has_walk_reweight_fwd[OF R(1), of h] by simp
  then have "0 \<le> fst d" using G'.has_walk_nonneg by fastforce
  then show False using R(2) by simp
qed

subsubsection \<open>Distance pairs under reweighting\<close>

definition shift :: "(nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w dist_pair \<Rightarrow> 'w dist_pair" where
  "shift h s v d = (fst d - h s + h v, snd d)"

lemma shift_mono: "mono (shift h s v)"
  by (auto intro!: monoI simp: shift_def less_eq_prod_def less_prod_def)

lemma shift_strict_mono: "strict_mono (shift h s v)"
  by (auto intro!: strict_monoI simp: shift_def less_prod_def)

lemma delta_reweight:
  assumes F: "feasible h"
  shows "\<delta> s v = map_option (shift h s v) (weighted_graph.delta n E (reweight h) s v)"
proof -
  interpret G': prr_graph n E "reweight h" by (rule feasible_prr_graph[OF F])
  let ?S = "{d. has_walk s v d \<and> snd d \<le> n}"
  let ?S' = "{d. G'.has_walk s v d \<and> snd d \<le> n}"
  have ex: "(\<exists>d. has_walk s v d) \<longleftrightarrow> (\<exists>d. G'.has_walk s v d)"
    using has_walk_reweight_fwd[of s v _ h] has_walk_reweight_bwd[of h s v] by blast
  have S: "?S = shift h s v ` ?S'"
  proof (intro equalityI subsetI)
    fix d assume "d \<in> ?S"
    then have "G'.has_walk s v (fst d + h s - h v, snd d)" "snd d \<le> n" using has_walk_reweight_fwd by auto
    moreover have "d = shift h s v (fst d + h s - h v, snd d)" by (simp add: shift_def)
    ultimately show "d \<in> shift h s v ` ?S'" by force
  next
    fix d assume "d \<in> shift h s v ` ?S'"
    then obtain d' where "G'.has_walk s v d'" "snd d' \<le> n" "d = shift h s v d'" by auto
    then show "d \<in> ?S" using has_walk_reweight_bwd[of h s v d'] by (simp add: shift_def)
  qed
  show ?thesis
  proof (cases "\<exists>d. G'.has_walk s v d")
    case False then show ?thesis using ex by (simp add: delta_def G'.delta_def)
  next
    case True
    then obtain d where "G'.has_walk s v d" by blast
    then obtain d' where "G'.has_walk s v d'" "snd d' \<le> n" using G'.has_walk_short by blast
    then have ne: "?S' \<noteq> {}" by blast
    have "Min ?S = shift h s v (Min ?S')"
      unfolding S using mono_Min_commute[OF shift_mono G'.finite_has_walk_short ne] by simp
    then show ?thesis using True ex by (simp add: delta_def G'.delta_def)
  qed
qed

text \<open>With a feasible potential (equivalently, without negative cycles, see
  below), \<open>\<delta>\<close> is the least distance pair over all walks.\<close>

lemma delta_None': "\<delta> s v = None \<longleftrightarrow> \<not> (\<exists>d. has_walk s v d)"
  by (simp add: delta_def)

lemma delta_SomeD':
  assumes F: "feasible h" and D: "\<delta> s v = Some d"
  shows "has_walk s v d"
proof -
  interpret G': prr_graph n E "reweight h" by (rule feasible_prr_graph[OF F])
  obtain d' where d': "G'.delta s v = Some d'" "d = shift h s v d'"
    using D delta_reweight[OF F, of s v] by auto
  show ?thesis using has_walk_reweight_bwd[OF G'.delta_SomeD[OF d'(1)]] d'(2) by (simp add: shift_def)
qed

lemma delta_minimal':
  assumes F: "feasible h" and D: "\<delta> s v = Some d0" and R: "has_walk s v d"
  shows "d0 \<le> d"
proof -
  interpret G': prr_graph n E "reweight h" by (rule feasible_prr_graph[OF F])
  obtain d' where d': "G'.delta s v = Some d'" "d0 = shift h s v d'"
    using D delta_reweight[OF F, of s v] by auto
  have R': "G'.has_walk s v (fst d + h s - h v, snd d)" using has_walk_reweight_fwd[OF R] .
  have "d' \<le> (fst d + h s - h v, snd d)" by (rule G'.delta_minimal[OF d'(1) R'])
  then have "shift h s v d' \<le> shift h s v (fst d + h s - h v, snd d)"
    by (rule monoD[OF shift_mono])
  then show ?thesis using d'(2) by (simp add: shift_def)
qed

lemma parent_candidate_reweight:
  assumes F: "feasible h"
  shows "parent_candidate s v x \<longleftrightarrow> weighted_graph.parent_candidate n E (reweight h) s v x"
proof -
  have inj: "shift h s v a = shift h s v b \<longleftrightarrow> a = b" for a b
    using strict_mono_eq[OF shift_strict_mono] .
  have eq: "shift h s x a' \<oplus> edge_dist_pair x v = shift h s v (a' \<oplus> weighted_graph.edge_dist_pair (reweight h) x v)" for a'
    by (simp add: shift_def dist_pair_add_def edge_dist_pair_def weighted_graph.edge_dist_pair_def reweight_def algebra_simps)
  let ?D = "weighted_graph.delta n E (reweight h)"
  have Dx: "\<delta> s x = map_option (shift h s x) (?D s x)" and Dv: "\<delta> s v = map_option (shift h s v) (?D s v)"
    using delta_reweight[OF F] by blast+
  have "(\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edge_dist_pair x v)) \<longleftrightarrow>
    (\<exists>a'. ?D s x = Some a' \<and> ?D s v = Some (a' \<oplus> weighted_graph.edge_dist_pair (reweight h) x v))"
  proof
    assume "\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edge_dist_pair x v)"
    then obtain a where A: "\<delta> s x = Some a" "\<delta> s v = Some (a \<oplus> edge_dist_pair x v)" by blast
    obtain a' where a': "?D s x = Some a'" "a = shift h s x a'" using A(1) Dx by auto
    obtain b' where b': "?D s v = Some b'" "a \<oplus> edge_dist_pair x v = shift h s v b'" using A(2) Dv by auto
    have "shift h s v b' = shift h s v (a' \<oplus> weighted_graph.edge_dist_pair (reweight h) x v)" using a'(2) b'(2) eq by simp
    then have "b' = a' \<oplus> weighted_graph.edge_dist_pair (reweight h) x v" using inj by blast
    then show "\<exists>a'. ?D s x = Some a' \<and> ?D s v = Some (a' \<oplus> weighted_graph.edge_dist_pair (reweight h) x v)"
      using a'(1) b'(1) by blast
  next
    assume "\<exists>a'. ?D s x = Some a' \<and> ?D s v = Some (a' \<oplus> weighted_graph.edge_dist_pair (reweight h) x v)"
    then obtain a' where A: "?D s x = Some a'" "?D s v = Some (a' \<oplus> weighted_graph.edge_dist_pair (reweight h) x v)" by blast
    have "\<delta> s x = Some (shift h s x a')" using A(1) Dx by simp
    moreover have "\<delta> s v = Some (shift h s x a' \<oplus> edge_dist_pair x v)" using A(2) Dv eq by simp
    ultimately show "\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edge_dist_pair x v)" by blast
  qed
  then show ?thesis by (simp add: parent_candidate_def weighted_graph.parent_candidate_def)
qed

lemma tree_parent_reweight: "feasible h \<Longrightarrow> tree_parent s v = weighted_graph.tree_parent n E (reweight h) s v"
  by (simp add: tree_parent_def weighted_graph.tree_parent_def parent_candidate_reweight)

subsubsection \<open>Shortening walks without negative cycles\<close>

inductive johnson_walk :: "nat \<Rightarrow> nat list \<Rightarrow> 'w dist_pair \<Rightarrow> bool" for s where
  johnson_walk_refl: "johnson_walk s [s] (0,0)"
| johnson_walk_step: "johnson_walk s (x#p) d \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> t \<notin> set (x#p) \<Longrightarrow> johnson_walk s (t#x#p) (d \<oplus> edge_dist_pair x t)"

lemma johnson_walk_props: "johnson_walk s p d \<Longrightarrow>
    p \<noteq> [] \<and> has_walk s (hd p) d \<and> distinct p \<and> length p = Suc (snd d) \<and> set p \<subseteq> insert s {..<n}"
  by (induction rule: johnson_walk.induct) (auto intro: has_walk.intros dest: E_V)

lemma johnson_walk_cut: "johnson_walk s p d \<Longrightarrow> t \<in> set p \<Longrightarrow>
    \<exists>p' d' c. johnson_walk s p' d' \<and> hd p' = t \<and> has_walk t (hd p) c \<and> d = d' \<oplus> c"
proof (induction rule: johnson_walk.induct)
  case johnson_walk_refl
  then show ?case using johnson_walk.johnson_walk_refl[of s] has_walk.refl[of s] by (intro exI[of _ "[s]"] exI[of _ "(0,0)"]) auto
next
  case (johnson_walk_step x p d t')
  show ?case
  proof (cases "t = t'")
    case True
    then show ?thesis using johnson_walk.johnson_walk_step[OF johnson_walk_step.hyps] has_walk.refl[of t]
      by (intro exI[of _ "t'#x#p"] exI[of _ "d \<oplus> edge_dist_pair x t'"] exI[of _ "(0,0)"]) auto
  next
    case False
    then obtain p' d' c where C: "johnson_walk s p' d'" "hd p' = t" "has_walk t x c" "d = d' \<oplus> c"
      using johnson_walk_step by auto
    have "has_walk t t' (c \<oplus> edge_dist_pair x t')" by (rule has_walk.step[OF C(3) johnson_walk_step.hyps(2)])
    then show ?thesis using C by (intro exI[of _ p'] exI[of _ d'] exI[of _ "c \<oplus> edge_dist_pair x t'"])
      (auto simp: dist_pair_add_assoc)
  qed
qed

lemma has_walk_johnson_walk:
  assumes N: "\<not> negative_cycle"
  shows "has_walk s v d \<Longrightarrow> \<exists>p d'. johnson_walk s p d' \<and> hd p = v \<and> fst d' \<le> fst d"
proof (induction rule: has_walk.induct)
  case refl then show ?case by (auto intro!: exI[of _ "[s]"] johnson_walk.intros)
next
  case (step x d t)
  then obtain p d' where P: "johnson_walk s p d'" "hd p = x" "fst d' \<le> fst d" by blast
  then obtain p0 where p: "p = x # p0" using johnson_walk_props[OF P(1)] by (cases p) auto
  show ?case
  proof (cases "t \<in> set p")
    case True
    obtain p' d'' c where C: "johnson_walk s p' d''" "hd p' = t" "has_walk t x c" "d' = d'' \<oplus> c"
      using johnson_walk_cut[OF P(1) True] P(2) by blast
    have "has_walk t t (c \<oplus> edge_dist_pair x t)" by (rule has_walk.step[OF C(3) step.hyps(2)])
    then have "0 \<le> fst c + w x t" using N by (force simp: negative_cycle_def edge_dist_pair_def dist_pair_add_def not_less)
    then have "fst d'' \<le> fst d'' + (fst c + w x t)" by simp
    also have "\<dots> = fst d' + w x t" using C(4) by (simp add: dist_pair_add_def add.assoc)
    also have "\<dots> \<le> fst d + w x t" using P(3) by simp
    finally have "fst d'' \<le> fst (d \<oplus> edge_dist_pair x t)" by (simp add: edge_dist_pair_def dist_pair_add_def)
    then show ?thesis using C(1,2) by blast
  next
    case False
    then have "johnson_walk s (t#p) (d' \<oplus> edge_dist_pair x t)" using P(1) step.hyps(2) p by (auto intro: johnson_walk.intros)
    then show ?thesis using P(3) by (intro exI[of _ "t#p"] exI[of _ "d' \<oplus> edge_dist_pair x t"]) (simp add: edge_dist_pair_def dist_pair_add_def)
  qed
qed

lemma has_walk_short':
  assumes N: "\<not> negative_cycle" and R: "has_walk s v d"
  shows "\<exists>d'. has_walk s v d' \<and> fst d' \<le> fst d \<and> snd d' \<le> n"
proof -
  obtain p d' where P: "johnson_walk s p d'" "hd p = v" "fst d' \<le> fst d" using has_walk_johnson_walk[OF N R] by blast
  note SP = johnson_walk_props[OF P(1)]
  have "length p \<le> card (insert s {..<n})"
    using SP distinct_card[of p] card_mono[of "insert s {..<n}" "set p"] by auto
  also have "\<dots> \<le> Suc n" using card_insert_le_m1[of "Suc n" "{..<n}" s] by simp
  finally show ?thesis using SP P by (intro exI[of _ d']) auto
qed

lemma has_walk_0: "has_walk u v d \<Longrightarrow> snd d = 0 \<Longrightarrow> d = (0,0)"
  by (cases rule: has_walk.cases) (auto simp: dist_pair_add_def)

end

subsection \<open>Bellman--Ford\<close>

locale johnson_algorithm = johnson_graph n "set es" w
  for n :: nat and es :: "(nat \<times> nat) list" and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::linordered_ab_group_add" +
  assumes es_distinct: "distinct es"
begin

definition bellman_ford_relax :: "nat \<times> nat \<Rightarrow> (nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> 'w" where
  "bellman_ford_relax e h = (case e of (x,t) \<Rightarrow> if h x + w x t < h t then h(t := h x + w x t) else h)"

definition bellman_ford_round :: "(nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> 'w" where
  "bellman_ford_round h = fold bellman_ford_relax es h"

text \<open>\<open>n\<close> rounds from the zero potential (one virtual source joined to all
  vertices by edges of length 0).\<close>
definition bellman_ford :: "nat \<Rightarrow> 'w" where
  "bellman_ford = (bellman_ford_round ^^ n) (\<lambda>_. 0)"

definition bellman_ford_ok :: "(nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "bellman_ford_ok h \<longleftrightarrow> (\<forall>e\<in>set es. h (snd e) \<le> h (fst e) + w (fst e) (snd e))"

lemma bellman_ford_ok_feasible: "bellman_ford_ok h \<longleftrightarrow> feasible h"
  by (auto simp: bellman_ford_ok_def feasible_def reweight_def algebra_simps)

lemma bellman_ford_relax_le: "bellman_ford_relax e h v \<le> h v"
  by (cases e) (auto simp: bellman_ford_relax_def)

lemma fold_bellman_ford_relax_le: "fold bellman_ford_relax l h v \<le> h v"
proof (induction l arbitrary: h)
  case Nil then show ?case by simp
next
  case (Cons e l) then show ?case using bellman_ford_relax_le[of e h v] by (auto intro: order_trans)
qed

lemma fold_bellman_ford_relax_edge:
  "e \<in> set l \<Longrightarrow> fold bellman_ford_relax l g (snd e) \<le> g (fst e) + w (fst e) (snd e)"
proof (induction l arbitrary: g)
  case Nil then show ?case by simp
next
  case (Cons e' l)
  let ?g' = "bellman_ford_relax e' g"
  show ?case
  proof (cases "e = e'")
    case True
    have "?g' (snd e) \<le> g (fst e) + w (fst e) (snd e)"
      using True by (cases e) (auto simp: bellman_ford_relax_def)
    then show ?thesis using fold_bellman_ford_relax_le[of l ?g' "snd e"] by (simp add: order_trans)
  next
    case False
    then have "fold bellman_ford_relax l ?g' (snd e) \<le> ?g' (fst e) + w (fst e) (snd e)"
      using Cons by auto
    also have "\<dots> \<le> g (fst e) + w (fst e) (snd e)" using bellman_ford_relax_le[of e' g "fst e"] by simp
    finally show ?thesis by simp
  qed
qed

text \<open>Soundness: every value is the length of some walk ending there.\<close>
definition bellman_ford_sound :: "(nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "bellman_ford_sound h \<longleftrightarrow> (\<forall>v. \<exists>u k. has_walk u v (h v, k))"

lemma bellman_ford_sound_0: "bellman_ford_sound (\<lambda>_. 0)"
  unfolding bellman_ford_sound_def using has_walk.refl by fastforce

lemma bellman_ford_sound_relax: "e \<in> set es \<Longrightarrow> bellman_ford_sound h \<Longrightarrow> bellman_ford_sound (bellman_ford_relax e h)"
proof -
  assume e: "e \<in> set es" and S: "bellman_ford_sound h"
  obtain x t where et: "e = (x,t)" by (cases e)
  show ?thesis
  proof (cases "h x + w x t < h t")
    case False then show ?thesis using S by (simp add: bellman_ford_relax_def et)
  next
    case True
    obtain u k where "has_walk u x (h x, k)" using S unfolding bellman_ford_sound_def by blast
    then have "has_walk u t ((h x, k) \<oplus> edge_dist_pair x t)" using e et by (auto intro: has_walk.step)
    then have "has_walk u t (h x + w x t, Suc k)" by (simp add: edge_dist_pair_def)
    then show ?thesis using S True by (auto simp: bellman_ford_sound_def bellman_ford_relax_def et)
  qed
qed

lemma bellman_ford_sound_fold: "set l \<subseteq> set es \<Longrightarrow> bellman_ford_sound h \<Longrightarrow> bellman_ford_sound (fold bellman_ford_relax l h)"
  by (induction l arbitrary: h) (auto intro: bellman_ford_sound_relax)

lemma bellman_ford_sound_rounds: "bellman_ford_sound ((bellman_ford_round ^^ r) (\<lambda>_. 0))"
  by (induction r) (auto simp: bellman_ford_round_def intro: bellman_ford_sound_0 bellman_ford_sound_fold)

text \<open>Completeness: after \<open>r\<close> rounds, no walk with at most \<open>r\<close> edges is shorter.\<close>
definition bellman_ford_le :: "nat \<Rightarrow> (nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "bellman_ford_le r h \<longleftrightarrow> (\<forall>u v d. has_walk u v d \<longrightarrow> snd d \<le> r \<longrightarrow> h v \<le> fst d)"

lemma bellman_ford_le_0: "bellman_ford_le 0 (\<lambda>_. 0)"
  unfolding bellman_ford_le_def using has_walk_0 by fastforce

lemma bellman_ford_le_round: "bellman_ford_le r h \<Longrightarrow> bellman_ford_le (Suc r) (bellman_ford_round h)"
  unfolding bellman_ford_le_def
proof (intro allI impI)
  fix u v d assume I: "\<forall>u v d. has_walk u v d \<longrightarrow> snd d \<le> r \<longrightarrow> h v \<le> fst d"
    and R: "has_walk u v d" and k: "snd d \<le> Suc r"
  from R show "bellman_ford_round h v \<le> fst d"
  proof (cases rule: has_walk.cases)
    case refl
    then have "h v \<le> 0" using I has_walk.refl[of u] by fastforce
    then show ?thesis using refl fold_bellman_ford_relax_le[of es h v] by (simp add: bellman_ford_round_def)
  next
    case (step x d0)
    have e: "(x,v) \<in> set es" by fact
    have "snd d0 \<le> r" using k step(1) by simp
    then have "h x \<le> fst d0" using I step(2) by blast
    moreover have "bellman_ford_round h v \<le> h x + w x v"
      using fold_bellman_ford_relax_edge[OF e, of h] by (simp add: bellman_ford_round_def)
    moreover have "h x + w x v \<le> fst d0 + w x v" using \<open>h x \<le> fst d0\<close> by simp
    ultimately have "bellman_ford_round h v \<le> fst d0 + w x v" by (blast intro: order_trans)
    then show ?thesis using step by (simp add: edge_dist_pair_def dist_pair_add_def)
  qed
qed

lemma bellman_ford_le_rounds: "bellman_ford_le r ((bellman_ford_round ^^ r) (\<lambda>_. 0))"
  by (induction r) (auto intro: bellman_ford_le_0 bellman_ford_le_round)

lemma bellman_ford_le_0_le: "bellman_ford_le r h \<Longrightarrow> h v \<le> 0"
  unfolding bellman_ford_le_def using has_walk.refl[of v] by fastforce

lemma bellman_ford_nonpos: "bellman_ford v \<le> 0"
  unfolding bellman_ford_def using bellman_ford_le_0_le[OF bellman_ford_le_rounds] .

lemma bellman_ford_feasible:
  assumes N: "\<not> negative_cycle"
  shows "bellman_ford_ok bellman_ford"
  unfolding bellman_ford_ok_def
proof
  fix e assume e: "e \<in> set es"
  obtain x t where et: "e = (x,t)" by (cases e)
  obtain u k where U: "has_walk u x (bellman_ford x, k)"
    using bellman_ford_sound_rounds[of n] unfolding bellman_ford_sound_def bellman_ford_def by blast
  have "has_walk u t ((bellman_ford x, k) \<oplus> edge_dist_pair x t)" using U e et by (auto intro: has_walk.step)
  then obtain d' where d': "has_walk u t d'" "fst d' \<le> fst ((bellman_ford x, k) \<oplus> edge_dist_pair x t)" "snd d' \<le> n"
    using has_walk_short'[OF N] by blast
  have "bellman_ford t \<le> fst d'" using bellman_ford_le_rounds[of n] d'(1,3) unfolding bellman_ford_le_def bellman_ford_def by blast
  then show "bellman_ford (snd e) \<le> bellman_ford (fst e) + w (fst e) (snd e)" using d'(2) et by (simp add: edge_dist_pair_def)
qed

theorem bellman_ford_ok_iff: "bellman_ford_ok bellman_ford \<longleftrightarrow> \<not> negative_cycle"
  using bellman_ford_feasible feasible_no_negative_cycle bellman_ford_ok_feasible by blast

text \<open>Without negative cycles, \<open>bellman_ford\<close> is bounded below by a walk with at most
  \<open>n\<close> edges (used to bound the reweighted weights in the implementation).\<close>
lemma bellman_ford_lower:
  assumes N: "\<not> negative_cycle"
  shows "\<exists>u d. has_walk u v d \<and> snd d \<le> n \<and> fst d \<le> bellman_ford v"
proof -
  obtain u k where U: "has_walk u v (bellman_ford v, k)"
    using bellman_ford_sound_rounds[of n] unfolding bellman_ford_sound_def bellman_ford_def by blast
  then show ?thesis using has_walk_short'[OF N U] by fastforce
qed

subsection \<open>The whole algorithm\<close>

lemma feasible_prr_algo: "feasible h \<Longrightarrow> prr_algo n es (reweight h)"
  using feasible_prr_graph[of h] es_distinct by (simp add: prr_algo_def prr_algo_axioms_def)

text \<open>Johnson's algorithm with PR\&R: \<open>None\<close> reports a negative cycle.\<close>
definition johnson :: "(nat \<Rightarrow> nat \<Rightarrow> 'w dist_pair option) option" where
  "johnson = (if bellman_ford_ok bellman_ford then
     Some (\<lambda>s v. map_option (shift bellman_ford s v) (distance (fst (prr_algo.prr n es (reweight bellman_ford))) s v))
   else None)"

theorem johnson_None: "johnson = None \<longleftrightarrow> negative_cycle"
  using bellman_ford_ok_iff by (simp add: johnson_def)

theorem johnson_Some:
  assumes J: "johnson = Some D" and s: "s < n"
  shows "D s v = weighted_graph.delta n (set es) w s v"
proof -
  have ok: "bellman_ford_ok bellman_ford" using J by (simp add: johnson_def split: if_splits)
  then have F: "feasible bellman_ford" by (simp add: bellman_ford_ok_feasible)
  interpret P: prr_algo n es "reweight bellman_ford" by (rule feasible_prr_algo[OF F])
  have "D s v = map_option (shift bellman_ford s v) (distance (fst P.prr) s v)"
    using J ok by (auto simp: johnson_def)
  also have "\<dots> = map_option (shift bellman_ford s v) (P.delta s v)" using P.prr_correct(1)[OF s] by simp
  also have "\<dots> = weighted_graph.delta n (set es) w s v" using delta_reweight[OF F] by simp
  finally show ?thesis .
qed

end

end
