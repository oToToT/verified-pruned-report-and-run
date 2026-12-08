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
    shortest distance pairs of the two graphs correspond (\<open>delta_rw\<close>), and the
    distance pair \<open>\<delta>\<close> of the original graph is the minimum over \<^emph>\<open>all\<close> walks
    (\<open>delta_SomeD'\<close>, \<open>delta_minimal'\<close>);
  \<^item> \<open>n\<close> rounds of Bellman--Ford from the zero potential yield a feasible
    potential if and only if there is no negative cycle (\<open>bf_ok_iff\<close>);
  \<^item> the whole algorithm \<open>johnson\<close> reports a negative cycle exactly when
    there is one and otherwise returns \<open>\<delta>\<close> (\<open>johnson_None\<close>, \<open>johnson_Some\<close>).
\<close>

subclass (in linordered_ab_group_add) weight ..

subsection \<open>Graphs with arbitrary weights\<close>

locale jgraph = wgraph n E w for n E and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::linordered_ab_group_add" +
  assumes E_sub: "E \<subseteq> {..<n} \<times> {..<n}"
begin

lemma E_V: "(x,y)\<in>E \<Longrightarrow> x<n \<and> y<n" using E_sub by auto

text \<open>A negative cycle is a closed walk of negative length.\<close>
definition negcycle :: bool where
  "negcycle \<longleftrightarrow> (\<exists>v d. reach v v d \<and> fst d < 0)"

text \<open>Reweighting with a potential \<open>h\<close>, and feasibility of \<open>h\<close>.\<close>
definition rw :: "(nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w" where
  "rw h x t = w x t + h x - h t"

definition feasible :: "(nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "feasible h \<longleftrightarrow> (\<forall>x t. (x,t) \<in> E \<longrightarrow> 0 \<le> rw h x t)"

lemma feasible_prr_graph: "feasible h \<Longrightarrow> prr_graph n E (rw h)"
  by unfold_locales (use E_sub in \<open>auto simp: feasible_def\<close>)

subsubsection \<open>Reweighting shifts walk lengths\<close>

lemma reach_rw_fwd:
  "reach s v d \<Longrightarrow> wgraph.reach E (rw h) s v (fst d + h s - h v, snd d)"
proof (induction rule: reach.induct)
  case refl then show ?case using wgraph.reach.refl[of E "rw h" s] by simp
next
  case (step x d t)
  have "wgraph.reach E (rw h) s t ((fst d + h s - h x, snd d) \<oplus> wgraph.edp (rw h) x t)"
    by (rule wgraph.reach.step[OF step.IH step.hyps(2)])
  moreover have "(fst d + h s - h x, snd d) \<oplus> wgraph.edp (rw h) x t
      = (fst (d \<oplus> edp x t) + h s - h t, snd (d \<oplus> edp x t))"
    by (simp add: wgraph.edp_def edp_def rw_def dpadd_def algebra_simps)
  ultimately show ?case by simp
qed

lemma reach_rw_bwd:
  assumes "wgraph.reach E (rw h) s v d"
  shows "reach s v (fst d - h s + h v, snd d)"
proof -
  interpret G: wgraph n E "rw h" .
  show ?thesis using assms
  proof (induction rule: G.reach.induct)
    case refl then show ?case using reach.refl[of s] by simp
  next
    case (step x d t)
    have "reach s t ((fst d - h s + h x, snd d) \<oplus> edp x t)"
      by (rule reach.step[OF step.IH step.hyps(2)])
    moreover have "(fst d - h s + h x, snd d) \<oplus> edp x t
        = (fst (d \<oplus> G.edp x t) - h s + h t, snd (d \<oplus> G.edp x t))"
      by (simp add: G.edp_def edp_def rw_def dpadd_def algebra_simps)
    ultimately show ?case by simp
  qed
qed

lemma reach_rw: "reach s v (a,k) \<longleftrightarrow> wgraph.reach E (rw h) s v (a + h s - h v, k)"
  using reach_rw_fwd[of s v "(a,k)" h] reach_rw_bwd[of h s v "(a + h s - h v, k)"]
  by (auto simp: algebra_simps)

lemma reach_rw': "wgraph.reach E (rw h) s v (a,k) \<longleftrightarrow> reach s v (a - h s + h v, k)"
  using reach_rw[of s v "a - h s + h v" k h] by (simp add: algebra_simps)

lemma feasible_no_negcycle: "feasible h \<Longrightarrow> \<not> negcycle"
proof
  assume F: "feasible h" and "negcycle"
  then obtain v d where R: "reach v v d" "fst d < 0" by (auto simp: negcycle_def)
  interpret G': prr_graph n E "rw h" by (rule feasible_prr_graph[OF F])
  have "G'.reach v v (fst d, snd d)" using reach_rw_fwd[OF R(1), of h] by simp
  then have "0 \<le> fst d" using G'.reach_nonneg by fastforce
  then show False using R(2) by simp
qed

subsubsection \<open>Distance pairs under reweighting\<close>

definition shift :: "(nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w dp \<Rightarrow> 'w dp" where
  "shift h s v d = (fst d - h s + h v, snd d)"

lemma shift_mono: "mono (shift h s v)"
  by (auto intro!: monoI simp: shift_def less_eq_prod_def less_prod_def)

lemma shift_strict_mono: "strict_mono (shift h s v)"
  by (auto intro!: strict_monoI simp: shift_def less_prod_def)

lemma delta_rw:
  assumes F: "feasible h"
  shows "\<delta> s v = map_option (shift h s v) (wgraph.delta n E (rw h) s v)"
proof -
  interpret G': prr_graph n E "rw h" by (rule feasible_prr_graph[OF F])
  let ?S = "{d. reach s v d \<and> snd d \<le> n}"
  let ?S' = "{d. G'.reach s v d \<and> snd d \<le> n}"
  have ex: "(\<exists>d. reach s v d) \<longleftrightarrow> (\<exists>d. G'.reach s v d)"
    using reach_rw_fwd[of s v _ h] reach_rw_bwd[of h s v] by blast
  have S: "?S = shift h s v ` ?S'"
  proof (intro equalityI subsetI)
    fix d assume "d \<in> ?S"
    then have "G'.reach s v (fst d + h s - h v, snd d)" "snd d \<le> n" using reach_rw_fwd by auto
    moreover have "d = shift h s v (fst d + h s - h v, snd d)" by (simp add: shift_def)
    ultimately show "d \<in> shift h s v ` ?S'" by force
  next
    fix d assume "d \<in> shift h s v ` ?S'"
    then obtain d' where "G'.reach s v d'" "snd d' \<le> n" "d = shift h s v d'" by auto
    then show "d \<in> ?S" using reach_rw_bwd[of h s v d'] by (simp add: shift_def)
  qed
  show ?thesis
  proof (cases "\<exists>d. G'.reach s v d")
    case False then show ?thesis using ex by (simp add: delta_def G'.delta_def)
  next
    case True
    then obtain d where "G'.reach s v d" by blast
    then obtain d' where "G'.reach s v d'" "snd d' \<le> n" using G'.reach_short by blast
    then have ne: "?S' \<noteq> {}" by blast
    have "Min ?S = shift h s v (Min ?S')"
      unfolding S using mono_Min_commute[OF shift_mono G'.finite_reach_short ne] by simp
    then show ?thesis using True ex by (simp add: delta_def G'.delta_def)
  qed
qed

text \<open>With a feasible potential (equivalently, without negative cycles, see
  below), \<open>\<delta>\<close> is the least distance pair over all walks.\<close>

lemma delta_None': "\<delta> s v = None \<longleftrightarrow> \<not> (\<exists>d. reach s v d)"
  by (simp add: delta_def)

lemma delta_SomeD':
  assumes F: "feasible h" and D: "\<delta> s v = Some d"
  shows "reach s v d"
proof -
  interpret G': prr_graph n E "rw h" by (rule feasible_prr_graph[OF F])
  obtain d' where d': "G'.delta s v = Some d'" "d = shift h s v d'"
    using D delta_rw[OF F, of s v] by auto
  show ?thesis using reach_rw_bwd[OF G'.delta_SomeD[OF d'(1)]] d'(2) by (simp add: shift_def)
qed

lemma delta_minimal':
  assumes F: "feasible h" and D: "\<delta> s v = Some d0" and R: "reach s v d"
  shows "d0 \<le> d"
proof -
  interpret G': prr_graph n E "rw h" by (rule feasible_prr_graph[OF F])
  obtain d' where d': "G'.delta s v = Some d'" "d0 = shift h s v d'"
    using D delta_rw[OF F, of s v] by auto
  have R': "G'.reach s v (fst d + h s - h v, snd d)" using reach_rw_fwd[OF R] .
  have "d' \<le> (fst d + h s - h v, snd d)" by (rule G'.delta_minimal[OF d'(1) R'])
  then have "shift h s v d' \<le> shift h s v (fst d + h s - h v, snd d)"
    by (rule monoD[OF shift_mono])
  then show ?thesis using d'(2) by (simp add: shift_def)
qed

lemma cand_rw:
  assumes F: "feasible h"
  shows "cand s v x \<longleftrightarrow> wgraph.cand n E (rw h) s v x"
proof -
  have inj: "shift h s v a = shift h s v b \<longleftrightarrow> a = b" for a b
    using strict_mono_eq[OF shift_strict_mono] .
  have eq: "shift h s x a' \<oplus> edp x v = shift h s v (a' \<oplus> wgraph.edp (rw h) x v)" for a'
    by (simp add: shift_def dpadd_def edp_def wgraph.edp_def rw_def algebra_simps)
  let ?D = "wgraph.delta n E (rw h)"
  have Dx: "\<delta> s x = map_option (shift h s x) (?D s x)" and Dv: "\<delta> s v = map_option (shift h s v) (?D s v)"
    using delta_rw[OF F] by blast+
  have "(\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edp x v)) \<longleftrightarrow>
    (\<exists>a'. ?D s x = Some a' \<and> ?D s v = Some (a' \<oplus> wgraph.edp (rw h) x v))"
  proof
    assume "\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edp x v)"
    then obtain a where A: "\<delta> s x = Some a" "\<delta> s v = Some (a \<oplus> edp x v)" by blast
    obtain a' where a': "?D s x = Some a'" "a = shift h s x a'" using A(1) Dx by auto
    obtain b' where b': "?D s v = Some b'" "a \<oplus> edp x v = shift h s v b'" using A(2) Dv by auto
    have "shift h s v b' = shift h s v (a' \<oplus> wgraph.edp (rw h) x v)" using a'(2) b'(2) eq by simp
    then have "b' = a' \<oplus> wgraph.edp (rw h) x v" using inj by blast
    then show "\<exists>a'. ?D s x = Some a' \<and> ?D s v = Some (a' \<oplus> wgraph.edp (rw h) x v)"
      using a'(1) b'(1) by blast
  next
    assume "\<exists>a'. ?D s x = Some a' \<and> ?D s v = Some (a' \<oplus> wgraph.edp (rw h) x v)"
    then obtain a' where A: "?D s x = Some a'" "?D s v = Some (a' \<oplus> wgraph.edp (rw h) x v)" by blast
    have "\<delta> s x = Some (shift h s x a')" using A(1) Dx by simp
    moreover have "\<delta> s v = Some (shift h s x a' \<oplus> edp x v)" using A(2) Dv eq by simp
    ultimately show "\<exists>a. \<delta> s x = Some a \<and> \<delta> s v = Some (a \<oplus> edp x v)" by blast
  qed
  then show ?thesis by (simp add: cand_def wgraph.cand_def)
qed

lemma pred_rw: "feasible h \<Longrightarrow> pred s v = wgraph.pred n E (rw h) s v"
  by (simp add: pred_def wgraph.pred_def cand_rw)

subsubsection \<open>Shortening walks without negative cycles\<close>

inductive jwalk :: "nat \<Rightarrow> nat list \<Rightarrow> 'w dp \<Rightarrow> bool" for s where
  jw_refl: "jwalk s [s] (0,0)"
| jw_step: "jwalk s (x#p) d \<Longrightarrow> (x,t)\<in>E \<Longrightarrow> t \<notin> set (x#p) \<Longrightarrow> jwalk s (t#x#p) (d \<oplus> edp x t)"

lemma jwalk_props: "jwalk s p d \<Longrightarrow>
    p \<noteq> [] \<and> reach s (hd p) d \<and> distinct p \<and> length p = Suc (snd d) \<and> set p \<subseteq> insert s {..<n}"
  by (induction rule: jwalk.induct) (auto intro: reach.intros dest: E_V)

lemma jwalk_cut: "jwalk s p d \<Longrightarrow> t \<in> set p \<Longrightarrow>
    \<exists>p' d' c. jwalk s p' d' \<and> hd p' = t \<and> reach t (hd p) c \<and> d = d' \<oplus> c"
proof (induction rule: jwalk.induct)
  case jw_refl
  then show ?case using jwalk.jw_refl[of s] reach.refl[of s] by (intro exI[of _ "[s]"] exI[of _ "(0,0)"]) auto
next
  case (jw_step x p d t')
  show ?case
  proof (cases "t = t'")
    case True
    then show ?thesis using jwalk.jw_step[OF jw_step.hyps] reach.refl[of t]
      by (intro exI[of _ "t'#x#p"] exI[of _ "d \<oplus> edp x t'"] exI[of _ "(0,0)"]) auto
  next
    case False
    then obtain p' d' c where C: "jwalk s p' d'" "hd p' = t" "reach t x c" "d = d' \<oplus> c"
      using jw_step by auto
    have "reach t t' (c \<oplus> edp x t')" by (rule reach.step[OF C(3) jw_step.hyps(2)])
    then show ?thesis using C by (intro exI[of _ p'] exI[of _ d'] exI[of _ "c \<oplus> edp x t'"])
      (auto simp: dpadd_assoc)
  qed
qed

lemma reach_jwalk:
  assumes N: "\<not> negcycle"
  shows "reach s v d \<Longrightarrow> \<exists>p d'. jwalk s p d' \<and> hd p = v \<and> fst d' \<le> fst d"
proof (induction rule: reach.induct)
  case refl then show ?case by (auto intro!: exI[of _ "[s]"] jwalk.intros)
next
  case (step x d t)
  then obtain p d' where P: "jwalk s p d'" "hd p = x" "fst d' \<le> fst d" by blast
  then obtain p0 where p: "p = x # p0" using jwalk_props[OF P(1)] by (cases p) auto
  show ?case
  proof (cases "t \<in> set p")
    case True
    obtain p' d'' c where C: "jwalk s p' d''" "hd p' = t" "reach t x c" "d' = d'' \<oplus> c"
      using jwalk_cut[OF P(1) True] P(2) by blast
    have "reach t t (c \<oplus> edp x t)" by (rule reach.step[OF C(3) step.hyps(2)])
    then have "0 \<le> fst c + w x t" using N by (force simp: negcycle_def edp_def dpadd_def not_less)
    then have "fst d'' \<le> fst d'' + (fst c + w x t)" by simp
    also have "\<dots> = fst d' + w x t" using C(4) by (simp add: dpadd_def add.assoc)
    also have "\<dots> \<le> fst d + w x t" using P(3) by simp
    finally have "fst d'' \<le> fst (d \<oplus> edp x t)" by (simp add: edp_def dpadd_def)
    then show ?thesis using C(1,2) by blast
  next
    case False
    then have "jwalk s (t#p) (d' \<oplus> edp x t)" using P(1) step.hyps(2) p by (auto intro: jwalk.intros)
    then show ?thesis using P(3) by (intro exI[of _ "t#p"] exI[of _ "d' \<oplus> edp x t"]) (simp add: edp_def dpadd_def)
  qed
qed

lemma reach_short':
  assumes N: "\<not> negcycle" and R: "reach s v d"
  shows "\<exists>d'. reach s v d' \<and> fst d' \<le> fst d \<and> snd d' \<le> n"
proof -
  obtain p d' where P: "jwalk s p d'" "hd p = v" "fst d' \<le> fst d" using reach_jwalk[OF N R] by blast
  note SP = jwalk_props[OF P(1)]
  have "length p \<le> card (insert s {..<n})"
    using SP distinct_card[of p] card_mono[of "insert s {..<n}" "set p"] by auto
  also have "\<dots> \<le> Suc n" using card_insert_le_m1[of "Suc n" "{..<n}" s] by simp
  finally show ?thesis using SP P by (intro exI[of _ d']) auto
qed

lemma reach_0: "reach u v d \<Longrightarrow> snd d = 0 \<Longrightarrow> d = (0,0)"
  by (cases rule: reach.cases) (auto simp: dpadd_def)

end

subsection \<open>Bellman--Ford\<close>

locale jalgo = jgraph n "set es" w
  for n :: nat and es :: "(nat \<times> nat) list" and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::linordered_ab_group_add" +
  assumes es_distinct: "distinct es"
begin

definition bf_relax :: "nat \<times> nat \<Rightarrow> (nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> 'w" where
  "bf_relax e h = (case e of (x,t) \<Rightarrow> if h x + w x t < h t then h(t := h x + w x t) else h)"

definition bf_round :: "(nat \<Rightarrow> 'w) \<Rightarrow> nat \<Rightarrow> 'w" where
  "bf_round h = fold bf_relax es h"

text \<open>\<open>n\<close> rounds from the zero potential (one virtual source joined to all
  vertices by edges of length 0).\<close>
definition bf :: "nat \<Rightarrow> 'w" where
  "bf = (bf_round ^^ n) (\<lambda>_. 0)"

definition bf_ok :: "(nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "bf_ok h \<longleftrightarrow> (\<forall>e\<in>set es. h (snd e) \<le> h (fst e) + w (fst e) (snd e))"

lemma bf_ok_feasible: "bf_ok h \<longleftrightarrow> feasible h"
  by (auto simp: bf_ok_def feasible_def rw_def algebra_simps)

lemma bf_relax_le: "bf_relax e h v \<le> h v"
  by (cases e) (auto simp: bf_relax_def)

lemma fold_bf_relax_le: "fold bf_relax l h v \<le> h v"
proof (induction l arbitrary: h)
  case Nil then show ?case by simp
next
  case (Cons e l) then show ?case using bf_relax_le[of e h v] by (auto intro: order_trans)
qed

lemma fold_bf_relax_edge:
  "e \<in> set l \<Longrightarrow> fold bf_relax l g (snd e) \<le> g (fst e) + w (fst e) (snd e)"
proof (induction l arbitrary: g)
  case Nil then show ?case by simp
next
  case (Cons e' l)
  let ?g' = "bf_relax e' g"
  show ?case
  proof (cases "e = e'")
    case True
    have "?g' (snd e) \<le> g (fst e) + w (fst e) (snd e)"
      using True by (cases e) (auto simp: bf_relax_def)
    then show ?thesis using fold_bf_relax_le[of l ?g' "snd e"] by (simp add: order_trans)
  next
    case False
    then have "fold bf_relax l ?g' (snd e) \<le> ?g' (fst e) + w (fst e) (snd e)"
      using Cons by auto
    also have "\<dots> \<le> g (fst e) + w (fst e) (snd e)" using bf_relax_le[of e' g "fst e"] by simp
    finally show ?thesis by simp
  qed
qed

text \<open>Soundness: every value is the length of some walk ending there.\<close>
definition bf_sound :: "(nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "bf_sound h \<longleftrightarrow> (\<forall>v. \<exists>u k. reach u v (h v, k))"

lemma bf_sound_0: "bf_sound (\<lambda>_. 0)"
  unfolding bf_sound_def using reach.refl by fastforce

lemma bf_sound_relax: "e \<in> set es \<Longrightarrow> bf_sound h \<Longrightarrow> bf_sound (bf_relax e h)"
proof -
  assume e: "e \<in> set es" and S: "bf_sound h"
  obtain x t where et: "e = (x,t)" by (cases e)
  show ?thesis
  proof (cases "h x + w x t < h t")
    case False then show ?thesis using S by (simp add: bf_relax_def et)
  next
    case True
    obtain u k where "reach u x (h x, k)" using S unfolding bf_sound_def by blast
    then have "reach u t ((h x, k) \<oplus> edp x t)" using e et by (auto intro: reach.step)
    then have "reach u t (h x + w x t, Suc k)" by (simp add: edp_def)
    then show ?thesis using S True by (auto simp: bf_sound_def bf_relax_def et)
  qed
qed

lemma bf_sound_fold: "set l \<subseteq> set es \<Longrightarrow> bf_sound h \<Longrightarrow> bf_sound (fold bf_relax l h)"
  by (induction l arbitrary: h) (auto intro: bf_sound_relax)

lemma bf_sound_rounds: "bf_sound ((bf_round ^^ r) (\<lambda>_. 0))"
  by (induction r) (auto simp: bf_round_def intro: bf_sound_0 bf_sound_fold)

text \<open>Completeness: after \<open>r\<close> rounds, no walk with at most \<open>r\<close> edges is shorter.\<close>
definition bf_le :: "nat \<Rightarrow> (nat \<Rightarrow> 'w) \<Rightarrow> bool" where
  "bf_le r h \<longleftrightarrow> (\<forall>u v d. reach u v d \<longrightarrow> snd d \<le> r \<longrightarrow> h v \<le> fst d)"

lemma bf_le_0: "bf_le 0 (\<lambda>_. 0)"
  unfolding bf_le_def using reach_0 by fastforce

lemma bf_le_round: "bf_le r h \<Longrightarrow> bf_le (Suc r) (bf_round h)"
  unfolding bf_le_def
proof (intro allI impI)
  fix u v d assume I: "\<forall>u v d. reach u v d \<longrightarrow> snd d \<le> r \<longrightarrow> h v \<le> fst d"
    and R: "reach u v d" and k: "snd d \<le> Suc r"
  from R show "bf_round h v \<le> fst d"
  proof (cases rule: reach.cases)
    case refl
    then have "h v \<le> 0" using I reach.refl[of u] by fastforce
    then show ?thesis using refl fold_bf_relax_le[of es h v] by (simp add: bf_round_def)
  next
    case (step x d0)
    have e: "(x,v) \<in> set es" by fact
    have "snd d0 \<le> r" using k step(1) by simp
    then have "h x \<le> fst d0" using I step(2) by blast
    moreover have "bf_round h v \<le> h x + w x v"
      using fold_bf_relax_edge[OF e, of h] by (simp add: bf_round_def)
    moreover have "h x + w x v \<le> fst d0 + w x v" using \<open>h x \<le> fst d0\<close> by simp
    ultimately have "bf_round h v \<le> fst d0 + w x v" by (blast intro: order_trans)
    then show ?thesis using step by (simp add: edp_def dpadd_def)
  qed
qed

lemma bf_le_rounds: "bf_le r ((bf_round ^^ r) (\<lambda>_. 0))"
  by (induction r) (auto intro: bf_le_0 bf_le_round)

lemma bf_le_0_le: "bf_le r h \<Longrightarrow> h v \<le> 0"
  unfolding bf_le_def using reach.refl[of v] by fastforce

lemma bf_nonpos: "bf v \<le> 0"
  unfolding bf_def using bf_le_0_le[OF bf_le_rounds] .

lemma bf_feasible:
  assumes N: "\<not> negcycle"
  shows "bf_ok bf"
  unfolding bf_ok_def
proof
  fix e assume e: "e \<in> set es"
  obtain x t where et: "e = (x,t)" by (cases e)
  obtain u k where U: "reach u x (bf x, k)"
    using bf_sound_rounds[of n] unfolding bf_sound_def bf_def by blast
  have "reach u t ((bf x, k) \<oplus> edp x t)" using U e et by (auto intro: reach.step)
  then obtain d' where d': "reach u t d'" "fst d' \<le> fst ((bf x, k) \<oplus> edp x t)" "snd d' \<le> n"
    using reach_short'[OF N] by blast
  have "bf t \<le> fst d'" using bf_le_rounds[of n] d'(1,3) unfolding bf_le_def bf_def by blast
  then show "bf (snd e) \<le> bf (fst e) + w (fst e) (snd e)" using d'(2) et by (simp add: edp_def)
qed

theorem bf_ok_iff: "bf_ok bf \<longleftrightarrow> \<not> negcycle"
  using bf_feasible feasible_no_negcycle bf_ok_feasible by blast

text \<open>Without negative cycles, \<open>bf\<close> is bounded below by a walk with at most
  \<open>n\<close> edges (used to bound the reweighted weights in the implementation).\<close>
lemma bf_lower:
  assumes N: "\<not> negcycle"
  shows "\<exists>u d. reach u v d \<and> snd d \<le> n \<and> fst d \<le> bf v"
proof -
  obtain u k where U: "reach u v (bf v, k)"
    using bf_sound_rounds[of n] unfolding bf_sound_def bf_def by blast
  then show ?thesis using reach_short'[OF N U] by fastforce
qed

subsection \<open>The whole algorithm\<close>

lemma feasible_prr_algo: "feasible h \<Longrightarrow> prr_algo n es (rw h)"
  using feasible_prr_graph[of h] es_distinct by (simp add: prr_algo_def prr_algo_axioms_def)

text \<open>Johnson's algorithm with PR\&R: \<open>None\<close> reports a negative cycle.\<close>
definition johnson :: "(nat \<Rightarrow> nat \<Rightarrow> 'w dp option) option" where
  "johnson = (if bf_ok bf then
     Some (\<lambda>s v. map_option (shift bf s v) (sD (fst (prr_algo.prr n es (rw bf))) s v))
   else None)"

theorem johnson_None: "johnson = None \<longleftrightarrow> negcycle"
  using bf_ok_iff by (simp add: johnson_def)

theorem johnson_Some:
  assumes J: "johnson = Some D" and s: "s < n"
  shows "D s v = wgraph.delta n (set es) w s v"
proof -
  have ok: "bf_ok bf" using J by (simp add: johnson_def split: if_splits)
  then have F: "feasible bf" by (simp add: bf_ok_feasible)
  interpret P: prr_algo n es "rw bf" by (rule feasible_prr_algo[OF F])
  have "D s v = map_option (shift bf s v) (sD (fst P.prr) s v)"
    using J ok by (auto simp: johnson_def)
  also have "\<dots> = map_option (shift bf s v) (P.delta s v)" using P.prr_correct(1)[OF s] by simp
  also have "\<dots> = wgraph.delta n (set es) w s v" using delta_rw[OF F] by simp
  finally show ?thesis .
qed

end

end
