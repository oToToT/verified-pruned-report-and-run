section \<open>Pruned Report-and-Run: Abstract Algorithm\<close>
theory PRR_Abstract
  imports PRR_Graph
begin

text \<open>
  The state of PR\&R (Algorithms 3 and 4 of the paper) as a record of
  mathematical functions, and the elementary steps of the algorithm as pure
  functions on this state. The imperative implementation is shown to compute
  exactly these functions (theory \<open>PRR_Impl\<close>); all correctness and
  amortization arguments are carried out here.

  Representation choices (equivalent to the paper):
  \<^item> \<open>distance s t = None\<close> encodes \<open>D[s,t] = \<infinity>\<close>.
  \<^item> \<open>stack s\<close> is the deletable stack \<open>H[s]\<close> as a list of vertices, top first;
    \<open>stack_key s t\<close> is the distance pair recorded with \<open>t\<close> when it was pushed.
  \<^item> \<open>queue\<close> is the stack \<open>Q\<close>, top first.
  \<^item> \<open>sources_via x u\<close> is \<open>C[x,u]\<close>; new elements are added at the front (the paper
    appends; the scan order of \<open>C[x,u]\<close> is irrelevant for the algorithm).
\<close>

record 'w prr_state =
  distance :: "nat \<Rightarrow> nat \<Rightarrow> 'w dist_pair option"
  parent :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  first_hop :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  settled :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  settled_order :: "nat \<Rightarrow> nat list"
  stack :: "nat \<Rightarrow> nat list"
  stack_key :: "nat \<Rightarrow> nat \<Rightarrow> 'w dist_pair"
  sources_via :: "nat \<Rightarrow> nat \<Rightarrow> nat list"
  edge_pointer :: "nat \<Rightarrow> nat"
  queue :: "nat list"

definition update2 :: "('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" where
  "update2 f a b c = f(a := (f a)(b := c))"

lemma update2_apply[simp]: "update2 f a b c a' b' = (if a' = a \<and> b' = b then c else f a' b')"
  by (auto simp: update2_def)

lemma update2_other[simp]: "a' \<noteq> a \<Longrightarrow> update2 f a b c a' = f a'"
  by (auto simp: update2_def)

text \<open>Keys with \<open>None\<close> as \<open>\<infinity>\<close>.\<close>
definition key_less :: "('w::weight dist_pair \<times> nat) option \<Rightarrow> ('w dist_pair \<times> nat) option \<Rightarrow> bool" where
  "key_less a b = (case a of None \<Rightarrow> False | Some a \<Rightarrow> (case b of None \<Rightarrow> True | Some b \<Rightarrow> a < b))"

lemma key_less_simps[simp]:
  "key_less None c = False" "key_less (Some a) None = True" "key_less (Some a) (Some b) = (a < b)"
  by (auto simp: key_less_def)

locale prr_algo = prr_graph n "set es" w
  for n :: nat and es :: "(nat \<times> nat) list" and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::weight" +
  assumes es_distinct: "distinct es"
begin

notation delta (\<open>\<delta>\<close>)
notation kappa (\<open>\<kappa>\<close>)

abbreviation "m \<equiv> length es"

definition out_neighbors :: "nat \<Rightarrow> nat list" where
  "out_neighbors x = map snd (filter (\<lambda>e. fst e = x) es)"

abbreviation "out_degree x \<equiv> length (out_neighbors x)"

lemma in_out_neighbors_iff: "t \<in> set (out_neighbors x) \<longleftrightarrow> (x,t) \<in> set es"
  by (force simp: out_neighbors_def)

lemma es_nth_E: "e < m \<Longrightarrow> es ! e \<in> set es" by simp

subsection \<open>Elementary steps\<close>

text \<open>\<open>Relax(s,x,t)\<close> with tie-breaking on the predecessor id (Algorithm 3).\<close>
definition relax :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "relax s x t st = (if settled st s t then st else
     (let d = the (distance st s x) \<oplus> edge_dist_pair x t in
      if distance st s t = None \<or> (d, x) < (the (distance st s t), parent st s t) then
        st\<lparr>distance := update2 (distance st) s t (Some d), parent := update2 (parent st) s t x,
           first_hop := update2 (first_hop st) s t (if s = x then t else first_hop st s x)\<rparr>
      else st))"

text \<open>\<open>Settle(s,x)\<close>: mark, append to \<open>L[s]\<close> and \<open>C[x,S[s,x]]\<close>, relax all
  outgoing edges, then pop settled entries from the top of \<open>H[s]\<close>.\<close>
definition settle_mark :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "settle_mark s x st = st\<lparr>settled := update2 (settled st) s x True, settled_order := (settled_order st)(s := settled_order st s @ [x]),
     sources_via := (if s \<noteq> x then update2 (sources_via st) x (first_hop st s x) (s # sources_via st x (first_hop st s x)) else sources_via st)\<rparr>"

definition relax_all :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "relax_all s x st = fold (relax s x) (out_neighbors x) st"

definition pop_settled :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "pop_settled s st = st\<lparr>stack := (stack st)(s := dropWhile (settled st s) (stack st s))\<rparr>"

definition settle :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "settle s x st = pop_settled s (relax_all s x (settle_mark s x st))"

definition top_key :: "'w prr_state \<Rightarrow> nat \<Rightarrow> ('w dist_pair \<times> nat) option" where
  "top_key st s = (case stack st s of [] \<Rightarrow> None | v # _ \<Rightarrow> Some (stack_key st s v, v))"

text \<open>\<open>Offer[Q](s,t)\<close> with the deletable stack (Algorithm 3).\<close>
definition offer :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "offer s t st = (if settled st s t then st else
     (case distance st s t of None \<Rightarrow> st | Some d \<Rightarrow>
        if key_less (Some (d,t)) (top_key st s) then
          st\<lparr>stack := (stack st)(s := t # removeAll t (stack st s)), stack_key := update2 (stack_key st) s t d,
             queue := (if s \<in> set (queue st) then queue st else s # queue st)\<rparr>
        else st))"

text \<open>Initial Report for edge number \<open>e\<close>: advance the pointer past vertices
  already settled from the source, then offer the next vertex of \<open>L[u]\<close>, or
  the top of \<open>H[u]\<close>.\<close>
definition skip_settled :: "'w prr_state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "skip_settled st s u p = (LEAST j. p \<le> j \<and> (length (settled_order st u) \<le> j \<or> \<not> settled st s (settled_order st u ! j)))"

definition initial_report_edge :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "initial_report_edge e st = (let s = fst (es!e); u = snd (es!e);
     p = skip_settled st s u (edge_pointer st e);
     st1 = st\<lparr>edge_pointer := (edge_pointer st)(e := p)\<rparr> in
     if p < length (settled_order st u) then offer s (settled_order st u ! p) st1
     else if stack st u \<noteq> [] then offer s (hd (stack st u)) st1 else st1)"

text \<open>One iteration of Additional Report.\<close>
definition additional_report_step :: "'w prr_state \<Rightarrow> 'w prr_state" where
  "additional_report_step st = (let u = hd (queue st); st1 = st\<lparr>queue := tl (queue st)\<rparr>;
     t = hd (stack st u); x = parent st u t in
     fold (\<lambda>s. offer s t) (sources_via st x u) st1)"

text \<open>Run phase.\<close>
definition run_source :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "run_source s st = (if stack st s \<noteq> [] then settle s (hd (stack st s)) st else st)"

text \<open>Initialization.\<close>
definition initial_state :: "'w prr_state" where
  "initial_state = \<lparr>distance = (\<lambda>_ _. None), parent = (\<lambda>_ _. 0), first_hop = (\<lambda>_ _. 0), settled = (\<lambda>_ _. False),
     settled_order = (\<lambda>_. []), stack = (\<lambda>_. []), stack_key = (\<lambda>_ _. (0,0)), sources_via = (\<lambda>_ _. []),
     edge_pointer = (\<lambda>_. 0), queue = []\<rparr>"

definition init_source :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "init_source s st = settle s s (st\<lparr>distance := update2 (distance st) s s (Some (0,0))\<rparr>)"

subsection \<open>Frame lemmas\<close>

lemma relax_frame[simp]:
  "settled (relax s x t st) = settled st" "settled_order (relax s x t st) = settled_order st" "stack (relax s x t st) = stack st"
  "stack_key (relax s x t st) = stack_key st" "sources_via (relax s x t st) = sources_via st" "edge_pointer (relax s x t st) = edge_pointer st"
  "queue (relax s x t st) = queue st"
  by (auto simp: relax_def Let_def)

lemma relax_other:
  "s' \<noteq> s \<Longrightarrow> distance (relax s x t st) s' = distance st s'"
  "s' \<noteq> s \<Longrightarrow> parent (relax s x t st) s' = parent st s'"
  "s' \<noteq> s \<Longrightarrow> first_hop (relax s x t st) s' = first_hop st s'"
  by (auto simp: relax_def Let_def)

lemma fold_relax_frame[simp]:
  "settled (fold (relax s x) ts st) = settled st" "settled_order (fold (relax s x) ts st) = settled_order st"
  "stack (fold (relax s x) ts st) = stack st" "stack_key (fold (relax s x) ts st) = stack_key st"
  "sources_via (fold (relax s x) ts st) = sources_via st" "edge_pointer (fold (relax s x) ts st) = edge_pointer st"
  "queue (fold (relax s x) ts st) = queue st"
  by (induction ts arbitrary: st; simp)+

lemma relax_all_frame[simp]:
  "settled (relax_all s x st) = settled st" "settled_order (relax_all s x st) = settled_order st" "stack (relax_all s x st) = stack st"
  "stack_key (relax_all s x st) = stack_key st" "sources_via (relax_all s x st) = sources_via st"
  "edge_pointer (relax_all s x st) = edge_pointer st" "queue (relax_all s x st) = queue st"
  by (simp_all add: relax_all_def)

lemma fold_relax_other:
  "s' \<noteq> s \<Longrightarrow> distance (fold (relax s x) ts st) s' = distance st s'"
  "s' \<noteq> s \<Longrightarrow> parent (fold (relax s x) ts st) s' = parent st s'"
  "s' \<noteq> s \<Longrightarrow> first_hop (fold (relax s x) ts st) s' = first_hop st s'"
  by (induction ts arbitrary: st; simp add: relax_other)+

lemma relax_all_other:
  "s' \<noteq> s \<Longrightarrow> distance (relax_all s x st) s' = distance st s'"
  "s' \<noteq> s \<Longrightarrow> parent (relax_all s x st) s' = parent st s'"
  "s' \<noteq> s \<Longrightarrow> first_hop (relax_all s x st) s' = first_hop st s'"
  unfolding relax_all_def by (simp_all add: fold_relax_other)

lemma settle_mark_frame[simp]:
  "distance (settle_mark s x st) = distance st" "parent (settle_mark s x st) = parent st"
  "first_hop (settle_mark s x st) = first_hop st" "stack (settle_mark s x st) = stack st"
  "stack_key (settle_mark s x st) = stack_key st" "edge_pointer (settle_mark s x st) = edge_pointer st"
  "queue (settle_mark s x st) = queue st"
  by (auto simp: settle_mark_def)

lemma pop_settled_frame[simp]:
  "distance (pop_settled s st) = distance st" "parent (pop_settled s st) = parent st"
  "first_hop (pop_settled s st) = first_hop st" "settled (pop_settled s st) = settled st"
  "settled_order (pop_settled s st) = settled_order st" "stack_key (pop_settled s st) = stack_key st"
  "sources_via (pop_settled s st) = sources_via st" "edge_pointer (pop_settled s st) = edge_pointer st"
  "queue (pop_settled s st) = queue st"
  by (auto simp: pop_settled_def)

lemma offer_frame[simp]:
  "distance (offer s t st) = distance st" "parent (offer s t st) = parent st" "first_hop (offer s t st) = first_hop st"
  "settled (offer s t st) = settled st" "settled_order (offer s t st) = settled_order st" "sources_via (offer s t st) = sources_via st"
  "edge_pointer (offer s t st) = edge_pointer st"
  by (auto simp: offer_def split: option.splits)

lemma fold_offer_frame[simp]:
  "distance (fold (\<lambda>s. offer s t) ss st) = distance st" "parent (fold (\<lambda>s. offer s t) ss st) = parent st"
  "first_hop (fold (\<lambda>s. offer s t) ss st) = first_hop st" "settled (fold (\<lambda>s. offer s t) ss st) = settled st"
  "settled_order (fold (\<lambda>s. offer s t) ss st) = settled_order st" "sources_via (fold (\<lambda>s. offer s t) ss st) = sources_via st"
  "edge_pointer (fold (\<lambda>s. offer s t) ss st) = edge_pointer st"
  by (induction ss arbitrary: st; simp)+

lemma initial_report_edge_frame[simp]:
  "distance (initial_report_edge e st) = distance st" "parent (initial_report_edge e st) = parent st" "first_hop (initial_report_edge e st) = first_hop st"
  "settled (initial_report_edge e st) = settled st" "settled_order (initial_report_edge e st) = settled_order st" "sources_via (initial_report_edge e st) = sources_via st"
  by (auto simp: initial_report_edge_def Let_def)

lemma additional_report_step_frame[simp]:
  "distance (additional_report_step st) = distance st" "parent (additional_report_step st) = parent st" "first_hop (additional_report_step st) = first_hop st"
  "settled (additional_report_step st) = settled st" "settled_order (additional_report_step st) = settled_order st" "sources_via (additional_report_step st) = sources_via st"
  "edge_pointer (additional_report_step st) = edge_pointer st"
  by (auto simp: additional_report_step_def Let_def)


subsection \<open>Invariants\<close>

definition reachable_set :: "nat \<Rightarrow> nat set" where "reachable_set v = {z. reachable v z}"

lemma in_reachable_set[simp]: "z \<in> reachable_set v \<longleftrightarrow> reachable v z" by (simp add: reachable_set_def)

lemma reachable_set_sub: "v < n \<Longrightarrow> reachable_set v \<subseteq> {..<n}"
  using reachable_V by (auto simp: reachable_set_def)

lemma finite_reachable_set[simp, intro!]: "finite (reachable_set v)"
  by (rule finite_subset[of _ "insert v {..<n}"]) (auto simp: reachable_set_def dest: reachable_V)

lemma card_reachable_set_le: "v < n \<Longrightarrow> card (reachable_set v) \<le> n"
  using card_mono[OF _ reachable_set_sub] by fastforce

lemma card_reachable_set_pos: "card (reachable_set v) > 0"
  using finite_reachable_set[of v] reachable_refl[of v]
  by (metis card_gt_0_iff empty_iff in_reachable_set)

definition unsettled' :: "(nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat set" where
  "unsettled' S v = {z. reachable v z \<and> \<not> S v z}"
abbreviation "unsettled st \<equiv> unsettled' (settled st)"

lemma finite_unsettled[simp, intro!]: "finite (unsettled' S v)"
  by (rule finite_subset[OF _ finite_reachable_set[of v]]) (auto simp: unsettled'_def)

definition next_target' :: "(nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat" where
  "next_target' S v = snd (Min (\<kappa> v ` unsettled' S v))"
abbreviation "next_target st \<equiv> next_target' (settled st)"

lemma next_target_props:
  assumes "unsettled' S v \<noteq> {}"
  shows "next_target' S v \<in> unsettled' S v" "\<And>z. z \<in> unsettled' S v \<Longrightarrow> \<kappa> v (next_target' S v) \<le> \<kappa> v z"
proof -
  have "Min (\<kappa> v ` unsettled' S v) \<in> \<kappa> v ` unsettled' S v" using assms by (intro Min_in) auto
  then obtain z0 where z0: "z0 \<in> unsettled' S v" "Min (\<kappa> v ` unsettled' S v) = \<kappa> v z0" by auto
  then have T: "next_target' S v = z0" by (simp add: next_target'_def kappa_def)
  then show "next_target' S v \<in> unsettled' S v" using z0 by simp
  fix z assume "z \<in> unsettled' S v"
  then show "\<kappa> v (next_target' S v) \<le> \<kappa> v z" using T z0(2)
    by (metis Min_le finite_imageI finite_unsettled imageI)
qed

lemma next_target_unique:
  assumes "t \<in> unsettled' S v" "\<And>z. z \<in> unsettled' S v \<Longrightarrow> \<kappa> v t \<le> \<kappa> v z"
  shows "next_target' S v = t"
proof -
  have ne: "unsettled' S v \<noteq> {}" using assms by auto
  have "\<kappa> v (next_target' S v) = \<kappa> v t"
    using next_target_props[OF ne] assms by (meson antisym)
  then show ?thesis by (rule kappa_inj)
qed

text \<open>Candidates for the tentative distance of \<open>z\<close> from \<open>v\<close>: relaxations of
  edges \<open>(x,z)\<close> out of settled vertices \<open>x\<close>, compared together with the
  predecessor id (the tie-breaking rule of \<open>Relax\<close>).\<close>
definition relax_candidates :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('w dist_pair \<times> nat) set" where
  "relax_candidates Lv v z = {(the (\<delta> v x) \<oplus> edge_dist_pair x z, x) | x. x \<in> set Lv \<and> (x,z) \<in> set es}"

definition relax_min :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('w dist_pair \<times> nat) option" where
  "relax_min Lv v z = (if relax_candidates Lv v z = {} then None else Some (Min (relax_candidates Lv v z)))"

lemma finite_relax_candidates[simp, intro!]: "finite (relax_candidates Lv v z)"
proof -
  have "relax_candidates Lv v z = (\<lambda>x. (the (\<delta> v x) \<oplus> edge_dist_pair x z, x)) ` {x \<in> set Lv. (x,z) \<in> set es}"
    by (auto simp: relax_candidates_def)
  then show ?thesis by simp
qed

lemma relax_min_SomeD:
  assumes "relax_min Lv v z = Some (d,x)"
  shows "x \<in> set Lv" "(x,z) \<in> set es" "d = the (\<delta> v x) \<oplus> edge_dist_pair x z"
    "\<And>y. y \<in> set Lv \<Longrightarrow> (y,z) \<in> set es \<Longrightarrow> (d,x) \<le> (the (\<delta> v y) \<oplus> edge_dist_pair y z, y)"
proof -
  have ne: "relax_candidates Lv v z \<noteq> {}" and M: "Min (relax_candidates Lv v z) = (d,x)"
    using assms by (auto simp: relax_min_def split: if_splits)
  have "(d,x) \<in> relax_candidates Lv v z" using Min_in[OF finite_relax_candidates ne] M by simp
  then show "x \<in> set Lv" "(x,z) \<in> set es" "d = the (\<delta> v x) \<oplus> edge_dist_pair x z"
    by (auto simp: relax_candidates_def)
  fix y assume "y \<in> set Lv" "(y,z) \<in> set es"
  then have "(the (\<delta> v y) \<oplus> edge_dist_pair y z, y) \<in> relax_candidates Lv v z" by (auto simp: relax_candidates_def)
  then show "(d,x) \<le> (the (\<delta> v y) \<oplus> edge_dist_pair y z, y)" using M Min_le[OF finite_relax_candidates] by metis
qed

lemma relax_min_None_iff: "relax_min Lv v z = None \<longleftrightarrow> (\<forall>x\<in>set Lv. (x,z) \<notin> set es)"
  by (auto simp: relax_min_def relax_candidates_def)

text \<open>Any tentative value is an upper bound of the true distance, with the
  selected predecessor as tie-breaker.\<close>
lemma relax_min_lower:
  assumes "set Lv \<subseteq> reachable_set v" "relax_min Lv v z = Some (d,x)"
  shows "reachable v z" "(the (\<delta> v z), tree_parent v z) \<le> (d,x) \<or> z = v" "the (\<delta> v z) \<le> d"
    "the (\<delta> v z) < d \<or> (the (\<delta> v z) = d \<and> tree_parent v z \<le> x \<and> z \<noteq> v)"
proof -
  note R = relax_min_SomeD[OF assms(2)]
  have rx: "reachable v x" using R(1) assms(1) by auto
  then obtain a where a: "\<delta> v x = Some a" using reachable_delta by blast
  show rz: "reachable v z" using reachable_edge[OF rx R(2)] .
  from delta_edge[OF a R(2)] obtain c where c: "\<delta> v z = Some c" "c \<le> a \<oplus> edge_dist_pair x z" by blast
  have dd: "d = a \<oplus> edge_dist_pair x z" using R(3) a by simp
  show "the (\<delta> v z) \<le> d" using c dd by simp
  show 4: "the (\<delta> v z) < d \<or> (the (\<delta> v z) = d \<and> tree_parent v z \<le> x \<and> z \<noteq> v)"
  proof (cases "c = d")
    case True
    then have parent_candidate: "parent_candidate v z x" unfolding parent_candidate_def using R(2) a c dd by auto
    then show ?thesis using True c tree_parent_le[OF parent_candidate] parent_candidate_ne_source[OF parent_candidate] by simp
  next
    case False then show ?thesis using c dd by auto
  qed
  then show "(the (\<delta> v z), tree_parent v z) \<le> (d,x) \<or> z = v"
    by (auto simp: key_le_iff)
qed

subsubsection \<open>The invariant at the start of each round\<close>

definition inv_settled_order :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_settled_order k st v \<longleftrightarrow> distinct (settled_order st v) \<and> sorted_wrt (\<lambda>a b. \<kappa> v a < \<kappa> v b) (settled_order st v)
    \<and> set (settled_order st v) \<subseteq> reachable_set v \<and> length (settled_order st v) = min k (card (reachable_set v))
    \<and> (\<forall>y\<in>set (settled_order st v). \<forall>z. reachable v z \<and> \<kappa> v z < \<kappa> v y \<longrightarrow> z \<in> set (settled_order st v))
    \<and> (\<forall>z. settled st v z \<longleftrightarrow> z \<in> set (settled_order st v))"

definition inv_distance :: "'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_distance st v \<longleftrightarrow>
    (\<forall>z\<in>set (settled_order st v). distance st v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> parent st v z = tree_parent v z \<and> first_hop st v z = tree_first_hop v z))
  \<and> (\<forall>z. z \<notin> set (settled_order st v) \<longrightarrow> distance st v z = map_option fst (relax_min (settled_order st v) v z)
        \<and> (relax_min (settled_order st v) v z \<noteq> None \<longrightarrow> parent st v z = snd (the (relax_min (settled_order st v) v z))
              \<and> first_hop st v z = (if parent st v z = v then z else tree_first_hop v (parent st v z))))"

definition inv_stack :: "'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_stack st v \<longleftrightarrow> distinct (stack st v)
    \<and> sorted_wrt (\<lambda>a b. (stack_key st v a, a) < (stack_key st v b, b)) (stack st v)
    \<and> (\<forall>z\<in>set (stack st v). z < n \<and> (\<not> settled st v z \<longrightarrow> distance st v z \<noteq> None \<and> the (distance st v z) \<le> stack_key st v z))
    \<and> (stack st v \<noteq> [] \<longrightarrow> \<not> settled st v (hd (stack st v)))"

definition inv_sources_via :: "'w prr_state \<Rightarrow> bool" where
  "inv_sources_via st \<longleftrightarrow> (\<forall>x u. distinct (sources_via st x u)
     \<and> set (sources_via st x u) = {s. s < n \<and> s \<noteq> x \<and> x \<in> set (settled_order st s) \<and> tree_first_hop s x = u})"

definition inv_edge_pointer :: "'w prr_state \<Rightarrow> bool" where
  "inv_edge_pointer st \<longleftrightarrow> (\<forall>e<m. edge_pointer st e \<le> length (settled_order st (snd (es!e)))
     \<and> (\<forall>j<edge_pointer st e. settled st (fst (es!e)) (settled_order st (snd (es!e)) ! j)))"

definition inv_outside :: "'w prr_state \<Rightarrow> bool" where
  "inv_outside st \<longleftrightarrow> (\<forall>v\<ge>n. settled_order st v = [] \<and> stack st v = [] \<and> (\<forall>z. \<not> settled st v z))"

definition inv_round :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "inv_round k st \<longleftrightarrow> (\<forall>v<n. inv_settled_order k st v \<and> inv_distance st v \<and> inv_stack st v)
     \<and> inv_sources_via st \<and> inv_edge_pointer st \<and> inv_outside st \<and> queue st = []"

subsubsection \<open>Consequences of the row invariants\<close>

lemma inv_settled_order_settled: "inv_settled_order k st v \<Longrightarrow> settled st v z \<longleftrightarrow> z \<in> set (settled_order st v)"
  by (simp add: inv_settled_order_def)

lemma inv_settled_order_unsettled: "inv_settled_order k st v \<Longrightarrow> z \<in> unsettled st v \<longleftrightarrow> reachable v z \<and> z \<notin> set (settled_order st v)"
  by (simp add: inv_settled_order_def unsettled'_def)

lemma inv_settled_order_self:
  assumes "inv_settled_order k st v" "k \<ge> 1"
  shows "v \<in> set (settled_order st v)"
proof -
  have "length (settled_order st v) \<ge> 1" using assms card_reachable_set_pos[of v] by (simp add: inv_settled_order_def)
  then obtain y where y: "y \<in> set (settled_order st v)" by (cases "settled_order st v") auto
  show ?thesis
  proof (cases "y = v")
    case True then show ?thesis using y by simp
  next
    case False
    have "reachable v y" using y assms(1) by (auto simp: inv_settled_order_def)
    then obtain d where d: "\<delta> v y = Some d" using reachable_delta by blast
    have "(0,0) < d" using delta_pos[OF d False] .
    then have "\<kappa> v v < \<kappa> v y" using d by (simp add: kappa_def key_less_iff)
    then show ?thesis using assms(1) y by (auto simp: inv_settled_order_def)
  qed
qed

lemma inv_settled_order_one:
  assumes "inv_settled_order (Suc 0) st v" "x \<in> set (settled_order st v)"
  shows "x = v"
proof -
  have v: "v \<in> set (settled_order st v)" using inv_settled_order_self[OF assms(1)] by simp
  have "length (settled_order st v) \<le> 1" using assms(1) by (simp add: inv_settled_order_def)
  then show ?thesis using v assms(2) by (cases "settled_order st v") auto
qed

lemma inv_settled_order_card:
  assumes "inv_settled_order k st v"
  shows "card (set (settled_order st v)) = length (settled_order st v)"
  using assms by (simp add: inv_settled_order_def distinct_card)

lemma inv_settled_order_full_iff:
  assumes "inv_settled_order k st v"
  shows "unsettled st v = {} \<longleftrightarrow> set (settled_order st v) = reachable_set v"
  using assms by (auto simp: inv_settled_order_def unsettled'_def)

lemma inv_settled_order_len_k:
  assumes "inv_settled_order k st v" "unsettled st v \<noteq> {}"
  shows "length (settled_order st v) = k"
proof -
  have sub: "set (settled_order st v) \<subset> reachable_set v" using assms inv_settled_order_full_iff[OF assms(1)]
    by (auto simp: inv_settled_order_def)
  have "length (settled_order st v) < card (reachable_set v)"
    using psubset_card_mono[OF finite_reachable_set sub] inv_settled_order_card[OF assms(1)] by simp
  then show ?thesis using assms(1) by (simp add: inv_settled_order_def)
qed

text \<open>Lemma 3 (prefix property): along the selected path to the target
  of \<open>v\<close>, every vertex that has not settled the target has exactly the same
  settled set and the same target.\<close>
lemma path_prop:
  assumes L: "\<And>y. y < n \<Longrightarrow> inv_settled_order k st y" and k: "k \<ge> 1"
    and v: "v < n" "unsettled st v \<noteq> {}" and t: "t = next_target st v"
    and z: "z < n" "on_tree_path v t z" "t \<notin> set (settled_order st z)"
  shows "set (settled_order st z) = set (settled_order st v)" "unsettled st z \<noteq> {}" "next_target st z = t"
proof -
  note Lv = L[OF v(1)] and Lz = L[OF z(1)]
  note T = next_target_props[OF v(2), folded t]
  have tz: "reachable z t" using on_tree_path_reachable_mid[OF z(2)] .
  have tun_z: "t \<in> unsettled st z" using tz z(3) inv_settled_order_unsettled[OF Lz] by simp
  have key: "reachable v y \<and> \<kappa> v y < \<kappa> v t" if "reachable z y" "\<kappa> z y < \<kappa> z t" for y
    using kappa_on_tree_path[OF z(2) that] .
  have sub: "set (settled_order st z) \<subseteq> set (settled_order st v)"
  proof
    fix y assume y: "y \<in> set (settled_order st z)"
    have ry: "reachable z y" using y Lz by (auto simp: inv_settled_order_def)
    have "y \<noteq> t" using y z(3) by auto
    then have ne: "\<kappa> z y \<noteq> \<kappa> z t" by (auto dest: kappa_inj)
    have "\<not> \<kappa> z t < \<kappa> z y" using Lz y tz z(3) by (auto simp: inv_settled_order_def)
    then have "\<kappa> z y < \<kappa> z t" using ne by auto
    from key[OF ry this] have "reachable v y" "\<kappa> v y < \<kappa> v t" by auto
    then show "y \<in> set (settled_order st v)" using T(2)[of y] inv_settled_order_unsettled[OF Lv] by (auto simp: not_le[symmetric])
  qed
  have "length (settled_order st z) = k" using inv_settled_order_len_k[OF Lz] tun_z by blast
  moreover have "length (settled_order st v) = k" using inv_settled_order_len_k[OF Lv v(2)] .
  ultimately have "card (set (settled_order st z)) = card (set (settled_order st v))"
    using inv_settled_order_card[OF Lz] inv_settled_order_card[OF Lv] by simp
  then show eq: "set (settled_order st z) = set (settled_order st v)" using sub by (simp add: card_subset_eq)
  show "unsettled st z \<noteq> {}" using tun_z by blast
  show "next_target st z = t"
  proof (rule next_target_unique[OF tun_z])
    fix y assume y: "y \<in> unsettled st z"
    have ry: "reachable z y" "y \<notin> set (settled_order st z)" using y inv_settled_order_unsettled[OF Lz] by auto
    show "\<kappa> z t \<le> \<kappa> z y"
    proof (rule ccontr)
      assume "\<not> \<kappa> z t \<le> \<kappa> z y"
      then have "\<kappa> z y < \<kappa> z t" by simp
      from key[OF ry(1) this] have "reachable v y" "\<kappa> v y < \<kappa> v t" by auto
      moreover have "y \<in> unsettled st v" using \<open>reachable v y\<close> ry(2) eq inv_settled_order_unsettled[OF Lv] by simp
      ultimately show False using T(2)[of y] by simp
    qed
  qed
qed

text \<open>At the target, the tentative distance pair and predecessor are exact.\<close>
lemma next_target_exact:
  assumes L: "inv_settled_order k st v" and k: "k \<ge> 1" and DS: "inv_distance st v"
    and v: "unsettled st v \<noteq> {}" and t: "t = next_target st v"
  shows "t \<noteq> v" "relax_min (settled_order st v) v t = Some (the (\<delta> v t), tree_parent v t)"
    "distance st v t = \<delta> v t" "parent st v t = tree_parent v t" "reachable v t" "t \<notin> set (settled_order st v)"
proof -
  note T = next_target_props[OF v, folded t]
  have tn: "reachable v t" "t \<notin> set (settled_order st v)" using T(1) inv_settled_order_unsettled[OF L] by auto
  then show "reachable v t" "t \<notin> set (settled_order st v)" by auto
  show tv: "t \<noteq> v" using tn inv_settled_order_self[OF L k] by auto
  let ?p = "tree_parent v t"
  have C: "parent_candidate v t ?p" using tree_parent_candidate[OF tn(1) tv] .
  from C obtain a where a: "(?p,t) \<in> set es" "\<delta> v ?p = Some a" "\<delta> v t = Some (a \<oplus> edge_dist_pair ?p t)"
    by (rule parent_candidateD)
  have "the (\<delta> v ?p) < the (\<delta> v t)" using parent_candidate_less[OF C] .
  then have kl: "\<kappa> v ?p < \<kappa> v t" by (simp add: kappa_def key_less_iff)
  have rp: "reachable v ?p" using parent_candidate_reachable[OF C] by simp
  have pin: "?p \<in> set (settled_order st v)"
  proof (rule ccontr)
    assume "?p \<notin> set (settled_order st v)"
    then have "?p \<in> unsettled st v" using rp inv_settled_order_unsettled[OF L] by simp
    then show False using T(2)[of ?p] kl by simp
  qed
  have mem: "(the (\<delta> v t), ?p) \<in> relax_candidates (settled_order st v) v t"
    using pin a unfolding relax_candidates_def by auto
  then have ne: "relax_candidates (settled_order st v) v t \<noteq> {}" by auto
  obtain d x where dx: "relax_min (settled_order st v) v t = Some (d,x)"
    using ne by (cases "Min (relax_candidates (settled_order st v) v t)") (auto simp: relax_min_def)
  have "(d,x) \<le> (the (\<delta> v t), ?p)"
    using relax_min_SomeD(4)[OF dx pin a(1)] a by simp
  moreover have "the (\<delta> v t) < d \<or> (the (\<delta> v t) = d \<and> ?p \<le> x \<and> t \<noteq> v)"
    using relax_min_lower(4)[OF _ dx] L by (auto simp: inv_settled_order_def)
  ultimately have "(d,x) = (the (\<delta> v t), ?p)"
    by (auto simp: key_le_iff)
  then show R: "relax_min (settled_order st v) v t = Some (the (\<delta> v t), tree_parent v t)" using dx by simp
  show "distance st v t = \<delta> v t" using DS tn R a by (auto simp: inv_distance_def)
  show "parent st v t = tree_parent v t" using DS tn R by (auto simp: inv_distance_def)
qed

text \<open>Lemma 2 (lower bound): the top of a stack is an unsettled reachable vertex
  whose recorded key is at least its true key.\<close>
lemma top_lower:
  assumes L: "inv_settled_order k st v" and DS: "inv_distance st v" and H: "inv_stack st v" and ne: "stack st v \<noteq> []"
  shows "hd (stack st v) \<in> unsettled st v" "\<kappa> v (hd (stack st v)) \<le> (stack_key st v (hd (stack st v)), hd (stack st v))"
    "unsettled st v \<noteq> {}" "\<kappa> v (next_target st v) \<le> (stack_key st v (hd (stack st v)), hd (stack st v))"
proof -
  let ?h = "hd (stack st v)"
  have hin: "?h \<in> set (stack st v)" using ne by simp
  have un: "\<not> settled st v ?h" using H ne by (simp add: inv_stack_def)
  then have hL: "?h \<notin> set (settled_order st v)" using inv_settled_order_settled[OF L] by simp
  have D: "distance st v ?h \<noteq> None" "the (distance st v ?h) \<le> stack_key st v ?h"
    using H hin un by (auto simp: inv_stack_def)
  have Deq: "distance st v ?h = map_option fst (relax_min (settled_order st v) v ?h)" using DS hL by (simp add: inv_distance_def)
  obtain d x where dx: "relax_min (settled_order st v) v ?h = Some (d,x)" using D(1) Deq by (cases "relax_min (settled_order st v) v ?h") auto
  have sub: "set (settled_order st v) \<subseteq> reachable_set v" using L by (simp add: inv_settled_order_def)
  have r: "reachable v ?h" using relax_min_lower(1)[OF sub dx] .
  show U: "?h \<in> unsettled st v" using r un by (simp add: unsettled'_def)
  have "the (\<delta> v ?h) \<le> d" using relax_min_lower(3)[OF sub dx] .
  also have "d \<le> stack_key st v ?h" using D(2) Deq dx by simp
  finally show K: "\<kappa> v ?h \<le> (stack_key st v ?h, ?h)" by (simp add: kappa_def key_le_iff le_less)
  show "unsettled st v \<noteq> {}" using U by blast
  have UN: "unsettled st v \<noteq> {}" using U by blast
  show "\<kappa> v (next_target st v) \<le> (stack_key st v ?h, ?h)" using order_trans[OF next_target_props(2)[OF UN U] K] .
qed


subsection \<open>The Report phase\<close>

definition inv_queue :: "'w prr_state \<Rightarrow> bool" where
  "inv_queue st \<longleftrightarrow> distinct (queue st) \<and> (\<forall>u\<in>set (queue st). u < n \<and> stack st u \<noteq> []
     \<and> distance st u (hd (stack st u)) = Some (stack_key st u (hd (stack st u))))"

text \<open>\<open>v\<close> is \<^emph>\<open>top_le_target\<close> when the top of \<open>H[v]\<close> is at most \<open>\<kappa>*_v\<close>.\<close>
definition top_le_target :: "'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "top_le_target st v \<longleftrightarrow> (case top_key st v of None \<Rightarrow> False | Some k \<Rightarrow> k \<le> \<kappa> v (next_target st v))"

text \<open>The obligation of source \<open>v\<close> once its edge \<open>(v,u)\<close>, \<open>u = tree_first_hop v t\<close>, has been
  processed by Initial Report (this replaces the backward induction along
  \<open>\<pi>(s,t)\<close> in the proofs of Lemmas 4 and 7).\<close>
definition obligation :: "'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "obligation st v \<longleftrightarrow> (let t = next_target st v; u = tree_first_hop v t in
     (t \<in> set (settled_order st u) \<longrightarrow> top_le_target st v)
     \<and> (t \<notin> set (settled_order st u) \<longrightarrow> top_le_target st v \<or> \<not> top_le_target st u \<or> u \<in> set (queue st)))"

definition inv_initial_report :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "inv_initial_report j st \<longleftrightarrow> (\<forall>e<j. \<forall>v<n. unsettled st v \<noteq> {} \<longrightarrow> es!e = (v, tree_first_hop v (next_target st v)) \<longrightarrow> obligation st v)"

definition inv_report :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "inv_report k j st \<longleftrightarrow> (\<forall>v<n. inv_settled_order k st v \<and> inv_distance st v \<and> inv_stack st v)
     \<and> inv_sources_via st \<and> inv_edge_pointer st \<and> inv_outside st \<and> inv_queue st \<and> inv_initial_report j st"

lemma inv_round_rep: "inv_round k st \<Longrightarrow> inv_report k 0 st"
  by (simp add: inv_round_def inv_report_def inv_queue_def inv_initial_report_def)

subsubsection \<open>Comparing stack tops\<close>

text \<open>\<open>key_le a b\<close>: \<open>a \<le> b\<close> on keys with \<open>None\<close> as \<open>\<infinity>\<close>.\<close>
definition key_le :: "('w dist_pair \<times> nat) option \<Rightarrow> ('w dist_pair \<times> nat) option \<Rightarrow> bool" where
  "key_le a b = (case b of None \<Rightarrow> True | Some b \<Rightarrow> (case a of None \<Rightarrow> False | Some a \<Rightarrow> a \<le> b))"

lemma key_le_refl[simp]: "key_le a a" by (cases a) (auto simp: key_le_def)
lemma key_le_trans: "key_le a b \<Longrightarrow> key_le b c \<Longrightarrow> key_le a c"
  by (auto simp: key_le_def split: option.splits)
lemma key_le_None[simp]: "key_le a None" "key_le None b \<longleftrightarrow> b = None"
  by (auto simp: key_le_def split: option.splits)
lemma key_le_Some_Some[simp]: "key_le (Some a) (Some b) \<longleftrightarrow> a \<le> b" by (simp add: key_le_def)

lemma top_le_target_iff: "top_le_target st v \<longleftrightarrow> key_le (top_key st v) (Some (\<kappa> v (next_target st v)))"
  by (auto simp: top_le_target_def key_le_def split: option.splits)

lemma top_key_None_iff: "top_key st v = None \<longleftrightarrow> stack st v = []"
  by (auto simp: top_key_def split: list.splits)

lemma top_key_Cons: "stack st v = h # hs \<Longrightarrow> top_key st v = Some (stack_key st v h, h)"
  by (simp add: top_key_def)

lemma top_key_hd: "stack st v \<noteq> [] \<Longrightarrow> top_key st v = Some (stack_key st v (hd (stack st v)), hd (stack st v))"
  by (cases "stack st v") (auto simp: top_key_def)

subsubsection \<open>Offer\<close>

lemma offer_cases:
  obtains (nop) "offer s t st = st"
  | (push) d where "\<not> settled st s t" "distance st s t = Some d" "key_less (Some (d,t)) (top_key st s)"
      "offer s t st = st\<lparr>stack := (stack st)(s := t # removeAll t (stack st s)), stack_key := update2 (stack_key st) s t d,
             queue := (if s \<in> set (queue st) then queue st else s # queue st)\<rparr>"
proof (cases "\<not> settled st s t \<and> distance st s t \<noteq> None \<and> key_less (Some (the (distance st s t), t)) (top_key st s)")
  case True
  then obtain d where d: "distance st s t = Some d" by auto
  show thesis by (rule that(2)[of d]) (use True d in \<open>auto simp: offer_def\<close>)
next
  case False
  show thesis by (rule that(1)) (use False in \<open>auto simp: offer_def split: option.splits\<close>)
qed

lemma offer_inv_stack:
  assumes H: "inv_stack st v" and t: "t < n"
  shows "inv_stack (offer s t st) v"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using H by simp
next
  case (push d)
  show ?thesis
  proof (cases "v = s")
    case False then show ?thesis using H push(4) by (simp add: inv_stack_def)
  next
    case [simp]: True
    let ?H = "stack st s" and ?K = "stack_key st s" and ?K' = "(stack_key st s)(t := d)"
    have Hs: "distinct ?H" "sorted_wrt (\<lambda>a b. (?K a, a) < (?K b, b)) ?H"
      "\<forall>z\<in>set ?H. z < n \<and> (\<not> settled st s z \<longrightarrow> distance st s z \<noteq> None \<and> the (distance st s z) \<le> ?K z)"
      using H by (auto simp: inv_stack_def)
    have below: "(d,t) < (?K y, y)" if yin: "y \<in> set ?H" for y
    proof -
      obtain h hs where hh: "?H = h # hs" using yin by (cases ?H) auto
      have "(d,t) < (?K h, h)" using push(3) hh by (simp add: top_key_def)
      also have "(?K h, h) \<le> (?K y, y)" using Hs(2) yin hh by (auto simp: le_less)
      finally show ?thesis .
    qed
    have s1: "sorted_wrt (\<lambda>a b. (?K a, a) < (?K b, b)) (removeAll t ?H)"
      using Hs(2) by (simp add: removeAll_filter_not_eq sorted_wrt_filter)
    have s2: "sorted_wrt (\<lambda>a b. (?K' a, a) < (?K' b, b)) (removeAll t ?H)"
      by (rule sorted_wrt_mono_rel[OF _ s1]) auto
    have s3: "sorted_wrt (\<lambda>a b. (?K' a, a) < (?K' b, b)) (t # removeAll t ?H)"
      using s2 below by auto
    show ?thesis using push(1,2,4) Hs(1,3) s3 t
      by (auto simp: inv_stack_def distinct_removeAll)
  qed
qed

lemma offer_inv_queue:
  assumes Q: "inv_queue st" and s: "s < n"
  shows "inv_queue (offer s t st)"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using Q by simp
next
  case (push d)
  show ?thesis using Q s push(2,4) by (auto simp: inv_queue_def)
qed

lemma offer_Q_mono: "set (queue st) \<subseteq> set (queue (offer s t st))"
  by (cases rule: offer_cases[of s t st]) auto

lemma offer_top_key_mono: "key_le (top_key (offer s t st) v) (top_key st v)"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis by simp
next
  case (push d)
  then show ?thesis
    by (cases "top_key st s") (auto simp: top_key_def key_le_def split: list.splits if_splits)
qed

lemma offer_top_key_changed:
  assumes ch: "top_key (offer s t st) v \<noteq> top_key st v"
  shows "v \<in> set (queue (offer s t st))"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using ch by simp
next
  case (push d)
  show ?thesis
  proof (cases "v = s")
    case True then show ?thesis using push(4) by simp
  next
    case False
    then have "top_key (offer s t st) v = top_key st v" using push(4) by (simp add: top_key_def split: list.splits)
    then show ?thesis using ch by simp
  qed
qed

lemma offer_top_key_other: "u \<noteq> s \<Longrightarrow> top_key (offer s t st) u = top_key st u"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis by simp
next
  case (push d)
  assume "u \<noteq> s"
  then show ?thesis using push(4) by (simp add: top_key_def split: list.splits)
qed

lemma offer_top_key_le:
  assumes "\<not> settled st s t" "distance st s t = Some d"
  shows "key_le (top_key (offer s t st) s) (Some (d,t))"
  using assms by (cases "top_key st s") (auto simp: offer_def top_key_def key_le_def split: list.splits)

text \<open>A sequence of offers only lowers stack tops, only adds to \<open>Q\<close>, and every
  source whose top changed is in \<open>Q\<close> afterwards.\<close>
definition mono_step :: "'w prr_state \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "mono_step st st' \<longleftrightarrow> settled st' = settled st \<and> settled_order st' = settled_order st \<and> distance st' = distance st \<and> parent st' = parent st
     \<and> sources_via st' = sources_via st
     \<and> (\<forall>v. key_le (top_key st' v) (top_key st v)) \<and> set (queue st) \<subseteq> set (queue st')
     \<and> (\<forall>v. top_key st' v \<noteq> top_key st v \<longrightarrow> v \<in> set (queue st'))"

lemma mono_step_refl[simp]: "mono_step st st"
  by (simp add: mono_step_def)

lemma mono_step_trans: "mono_step st1 st2 \<Longrightarrow> mono_step st2 st3 \<Longrightarrow> mono_step st1 st3"
  unfolding mono_step_def by (metis (no_types, lifting) key_le_trans subset_trans subsetD)

lemma mono_step_offer: "mono_step st (offer s t st)"
  unfolding mono_step_def
  using offer_top_key_mono offer_Q_mono offer_top_key_changed by auto

lemma mono_step_fold_offer: "mono_step st (fold (\<lambda>s. offer s t) ss st)"
proof (induction ss arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  then show ?case using mono_step_trans[OF mono_step_offer[of st a t] Cons.IH[of "offer a t st"]] by simp
qed

lemma mono_step_ptr: "mono_step st (st\<lparr>edge_pointer := p\<rparr>)"
  by (simp add: mono_step_def top_key_def split: list.splits)

lemma mono_step_next_target: "mono_step st st' \<Longrightarrow> next_target st' = next_target st \<and> unsettled st' = unsettled st"
  by (simp add: mono_step_def)

lemma mono_step_top_le_target: "mono_step st st' \<Longrightarrow> top_le_target st v \<Longrightarrow> top_le_target st' v"
  unfolding top_le_target_iff mono_step_def by (metis key_le_trans)

lemma mono_step_obligation:
  assumes M: "mono_step st st'" and O: "obligation st v"
  shows "obligation st' v"
proof -
  have eq: "next_target st' = next_target st" "settled_order st' = settled_order st" using M by (auto simp: mono_step_def)
  have Q: "set (queue st) \<subseteq> set (queue st')" using M by (simp add: mono_step_def)
  have G: "top_le_target st z \<Longrightarrow> top_le_target st' z" for z using mono_step_top_le_target[OF M] .
  have NG: "\<not> top_le_target st z \<Longrightarrow> \<not> top_le_target st' z \<or> z \<in> set (queue st')" for z
  proof -
    assume "\<not> top_le_target st z"
    then show ?thesis
    proof (cases "top_key st' z = top_key st z")
      case True then show ?thesis using \<open>\<not> top_le_target st z\<close> eq by (simp add: top_le_target_def split: option.splits)
    next
      case False then show ?thesis using M by (auto simp: mono_step_def)
    qed
  qed
  show ?thesis using O unfolding obligation_def Let_def eq
    using G NG Q by blast
qed

lemma mono_step_inv_initial_report: "mono_step st st' \<Longrightarrow> inv_initial_report j st \<Longrightarrow> inv_initial_report j st'"
  unfolding inv_initial_report_def using mono_step_next_target mono_step_obligation by metis

lemma fold_offer_top_le_target:
  assumes "v \<in> set ss" "\<not> settled st v t" "distance st v t = Some d"
  shows "key_le (top_key (fold (\<lambda>s. offer s t) ss st) v) (Some (d,t))"
  using assms
proof (induction ss arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  show ?case
  proof (cases "a = v")
    case True
    have 1: "key_le (top_key (offer v t st) v) (Some (d,t))" using offer_top_key_le Cons.prems by blast
    have "mono_step (offer v t st) (fold (\<lambda>s. offer s t) ss (offer v t st))"
      by (rule mono_step_fold_offer)
    then have "key_le (top_key (fold (\<lambda>s. offer s t) ss (offer v t st)) v) (top_key (offer v t st) v)"
      by (simp add: mono_step_def)
    then show ?thesis using 1 True by (auto intro: key_le_trans)
  next
    case False
    then have "v \<in> set ss" using Cons.prems by simp
    then show ?thesis using Cons.IH[of "offer a t st"] Cons.prems by simp
  qed
qed

lemma fold_offer_inv_stack:
  assumes "inv_stack st v" "t < n"
  shows "inv_stack (fold (\<lambda>s. offer s t) ss st) v"
  using assms by (induction ss arbitrary: st) (auto intro: offer_inv_stack)

lemma fold_offer_inv_queue:
  assumes "inv_queue st" "set ss \<subseteq> {..<n}"
  shows "inv_queue (fold (\<lambda>s. offer s t) ss st)"
  using assms by (induction ss arbitrary: st) (auto intro: offer_inv_queue)

subsubsection \<open>Facts about good sources\<close>

lemma top_le_target_hd:
  assumes L: "inv_settled_order k st u" and DS: "inv_distance st u" and H: "inv_stack st u" and G: "top_le_target st u"
  shows "stack st u \<noteq> []" "unsettled st u \<noteq> {}" "hd (stack st u) = next_target st u"
    "stack_key st u (hd (stack st u)) = the (\<delta> u (next_target st u))"
proof -
  show ne: "stack st u \<noteq> []" using G by (auto simp: top_le_target_def top_key_def)
  note TL = top_lower[OF L DS H ne]
  show "unsettled st u \<noteq> {}" by (fact TL(3))
  have "(stack_key st u (hd (stack st u)), hd (stack st u)) \<le> \<kappa> u (next_target st u)"
    using G top_key_hd[OF ne] by (simp add: top_le_target_def)
  then have eq: "(stack_key st u (hd (stack st u)), hd (stack st u)) = \<kappa> u (next_target st u)" using TL(4) by simp
  then show "hd (stack st u) = next_target st u" by (simp add: kappa_def)
  show "stack_key st u (hd (stack st u)) = the (\<delta> u (next_target st u))" using arg_cong[OF eq, of fst] by (simp add: kappa_def)
qed

lemma top_le_target_of_offer_next_target:
  assumes L: "inv_settled_order k st v" "k \<ge> 1" and DS: "inv_distance st v" and ne: "unsettled st v \<noteq> {}"
    and M: "mono_step st st'" and K: "key_le (top_key st' v) (Some (the (distance st v (next_target st v)), next_target st v))"
  shows "top_le_target st' v"
proof -
  have "distance st v (next_target st v) = \<delta> v (next_target st v)" using next_target_exact(3)[OF L DS ne HOL.refl] .
  then have "the (distance st v (next_target st v)) = the (\<delta> v (next_target st v))" by simp
  then show ?thesis using K mono_step_next_target[OF M] by (simp add: top_le_target_iff kappa_def)
qed

lemma top_le_target_of_offer_next_target':
  assumes L: "inv_settled_order k st v" "k \<ge> 1" and DS: "inv_distance st v" and ne: "unsettled st v \<noteq> {}"
    and T: "next_target st' v = next_target st v" and K: "key_le (top_key st' v) (Some (the (distance st v (next_target st v)), next_target st v))"
  shows "top_le_target st' v"
proof -
  have "distance st v (next_target st v) = \<delta> v (next_target st v)" using next_target_exact(3)[OF L DS ne HOL.refl] .
  then have "the (distance st v (next_target st v)) = the (\<delta> v (next_target st v))" by simp
  then show ?thesis using K T by (simp add: top_le_target_iff kappa_def)
qed

lemma skip_settled_props:
  fixes s :: nat
  assumes "p0 \<le> length (settled_order st u)"
  defines "p \<equiv> skip_settled st s u p0"
  shows "p0 \<le> p" "p \<le> length (settled_order st u)" "\<And>j. p0 \<le> j \<Longrightarrow> j < p \<Longrightarrow> settled st s (settled_order st u ! j)"
    "p < length (settled_order st u) \<Longrightarrow> \<not> settled st s (settled_order st u ! p)"
proof -
  let ?Pr = "\<lambda>j. p0 \<le> j \<and> (length (settled_order st u) \<le> j \<or> \<not> settled st s (settled_order st u ! j))"
  have ex: "?Pr (length (settled_order st u))" using assms(1) by simp
  have Pp: "?Pr p" unfolding p_def skip_settled_def by (rule LeastI[of ?Pr, OF ex])
  then show "p0 \<le> p" "p < length (settled_order st u) \<Longrightarrow> \<not> settled st s (settled_order st u ! p)" by auto
  show "p \<le> length (settled_order st u)" unfolding p_def skip_settled_def by (rule Least_le[of ?Pr, OF ex])
  fix j assume "p0 \<le> j" "j < p"
  then show "settled st s (settled_order st u ! j)"
    using not_less_Least[of j ?Pr] unfolding p_def skip_settled_def by (auto simp: not_le)
qed

lemma skip_settled_eq:
  assumes "p0 \<le> q" "q \<le> length (settled_order st u)" "\<And>j. p0 \<le> j \<Longrightarrow> j < q \<Longrightarrow> settled st s (settled_order st u ! j)"
    "q < length (settled_order st u) \<Longrightarrow> \<not> settled st s (settled_order st u ! q)"
  shows "skip_settled st s u p0 = q"
  unfolding skip_settled_def
proof (rule Least_equality)
  show "p0 \<le> q \<and> (length (settled_order st u) \<le> q \<or> \<not> settled st s (settled_order st u ! q))"
    using assms(1,2,4) by (cases "q < length (settled_order st u)") auto
next
  fix y assume y: "p0 \<le> y \<and> (length (settled_order st u) \<le> y \<or> \<not> settled st s (settled_order st u ! y))"
  show "q \<le> y"
  proof (rule ccontr)
    assume "\<not> q \<le> y"
    then have "y < q" by simp
    then have "settled st s (settled_order st u ! y)" "y < length (settled_order st u)" using assms(2,3) y by auto
    then show False using y by auto
  qed
qed

lemma es_nth_V: "e < m \<Longrightarrow> fst (es!e) < n \<and> snd (es!e) < n"
  using E_V[of "fst (es!e)" "snd (es!e)"] nth_mem[of e es] by auto

lemma L_V: "inv_settled_order k st u \<Longrightarrow> u < n \<Longrightarrow> z \<in> set (settled_order st u) \<Longrightarrow> z < n"
  using reachable_set_sub by (auto simp: inv_settled_order_def)

lemma H_V: "inv_stack st u \<Longrightarrow> z \<in> set (stack st u) \<Longrightarrow> z < n"
  by (auto simp: inv_stack_def)

text \<open>Initial Report for one edge preserves the invariant and discharges the
  obligation of the edge's source if it is the first edge of the selected path.\<close>
lemma initial_report_edge_inv:
  assumes I: "inv_report k j st" and j: "j < m" and k: "k \<ge> 1"
  shows "inv_report k (Suc j) (initial_report_edge j st)"
proof -
  define s where "s = fst (es!j)"
  define u where "u = snd (es!j)"
  have esj: "es!j = (s,u)" by (simp add: s_def u_def)
  have sn: "s < n" and un: "u < n" using es_nth_V[OF j] by (auto simp: s_def u_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_settled_order k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_distance st y"
    and Hall: "\<And>y. y < n \<Longrightarrow> inv_stack st y"
    using I by (auto simp: inv_report_def)
  have P0: "edge_pointer st j \<le> length (settled_order st u)" "\<And>i. i < edge_pointer st j \<Longrightarrow> settled st s (settled_order st u ! i)"
    using I j by (auto simp: inv_report_def inv_edge_pointer_def s_def u_def)
  define p where "p = skip_settled st s u (edge_pointer st j)"
  note SK = skip_settled_props[where s=s, OF P0(1), folded p_def]
  define st1 where "st1 = st\<lparr>edge_pointer := (edge_pointer st)(j := p)\<rparr>"
  have res: "initial_report_edge j st = (if p < length (settled_order st u) then offer s (settled_order st u ! p) st1
      else if stack st u \<noteq> [] then offer s (hd (stack st u)) st1 else st1)"
    by (simp add: initial_report_edge_def Let_def s_def u_def p_def st1_def)
  have M1: "mono_step st st1" unfolding st1_def by (rule mono_step_ptr)
  have M: "mono_step st (initial_report_edge j st)"
    unfolding res by (auto intro: mono_step_trans[OF M1] mono_step_offer)
  have st1_simps[simp]: "settled_order st1 = settled_order st" "settled st1 = settled st" "stack st1 = stack st" "queue st1 = queue st"
    "distance st1 = distance st" "stack_key st1 = stack_key st"
    by (simp_all add: st1_def)
  \<comment> \<open>frozen and data structure invariants\<close>
  have tgtn: "settled_order st u ! p < n" if "p < length (settled_order st u)" using L_V[OF Lall[OF un] un] that by simp
  have hdn: "hd (stack st u) < n" if "stack st u \<noteq> []" using H_V[OF Hall[OF un]] that by simp
  have Hs: "inv_stack (initial_report_edge j st) y" if "y < n" for y
  proof -
    have "inv_stack st1 y" using Hall[OF that] by (simp add: inv_stack_def)
    then show ?thesis unfolding res using tgtn hdn by (auto intro: offer_inv_stack)
  qed
  have Qs: "inv_queue (initial_report_edge j st)"
  proof -
    have "inv_queue st1" using I by (simp add: inv_report_def inv_queue_def)
    then show ?thesis unfolding res using sn by (auto intro: offer_inv_queue)
  qed
  have ptr_res: "edge_pointer (initial_report_edge j st) = (edge_pointer st)(j := p)"
    unfolding res by (simp add: st1_def)
  have Ps: "inv_edge_pointer (initial_report_edge j st)"
  proof -
    have old: "\<forall>e<m. edge_pointer st e \<le> length (settled_order st (snd (es!e)))
       \<and> (\<forall>i<edge_pointer st e. settled st (fst (es!e)) (settled_order st (snd (es!e)) ! i))"
      using I by (simp add: inv_report_def inv_edge_pointer_def)
    have "edge_pointer st j \<le> i \<Longrightarrow> i < p \<Longrightarrow> settled st s (settled_order st u ! i)" for i using SK(3) by simp
    then have "\<forall>i<p. settled st s (settled_order st u ! i)" using P0(2) by (metis not_le)
    then show ?thesis using old SK(2) M unfolding inv_edge_pointer_def ptr_res
      by (auto simp: mono_step_def s_def u_def)
  qed
  \<comment> \<open>obligations\<close>
  have IRs: "inv_initial_report (Suc j) (initial_report_edge j st)"
    unfolding inv_initial_report_def
  proof (intro allI impI)
    fix e v
    assume e: "e < Suc j" and v: "v < n" and ne': "unsettled (initial_report_edge j st) v \<noteq> {}"
      and ee': "es!e = (v, tree_first_hop v (next_target (initial_report_edge j st) v))"
    have tg: "next_target (initial_report_edge j st) = next_target st" "unsettled (initial_report_edge j st) = unsettled st"
      using mono_step_next_target[OF M] by auto
    have ne: "unsettled st v \<noteq> {}" and ee: "es!e = (v, tree_first_hop v (next_target st v))" using ne' ee' tg by auto
    show "obligation (initial_report_edge j st) v"
    proof (cases "e < j")
      case True
      then have "obligation st v" using I v ne ee by (auto simp: inv_report_def inv_initial_report_def)
      then show ?thesis using mono_step_obligation[OF M] by blast
    next
      case False
      then have [simp]: "e = j" using e by simp
      have [simp]: "s = v" and uu: "u = tree_first_hop v (next_target st v)" using ee esj by auto
      define t where "t = next_target st v"
      note TE = next_target_exact[OF Lall[OF v] k DSall[OF v] ne t_def]
      have tv: "t \<noteq> v" "reachable v t" "t \<notin> set (settled_order st v)" using TE by auto
      note SP = tree_first_hop_props[OF tv(2) tv(1)]
      have on_tree_path: "on_tree_path v t u" using SP(1) uu t_def by simp
      have uv: "u \<noteq> v" using SP(3) uu t_def by simp
      have Dt: "distance st v t = Some (the (\<delta> v t))" using TE(3) tv(2) reachable_delta by fastforce
      have unv: "\<not> settled st v t" using tv(3) inv_settled_order_settled[OF Lall[OF v]] by simp
      have goal_from_offer: "top_le_target (offer v t st1) v"
      proof -
        have "key_le (top_key (offer v t st1) v) (Some (the (distance st v t), t))"
          using offer_top_key_le[of st1 v t] unv Dt by simp
        moreover have "mono_step st (offer v t st1)" by (rule mono_step_trans[OF M1 mono_step_offer])
        ultimately show ?thesis using top_le_target_of_offer_next_target[OF Lall[OF v] k DSall[OF v] ne] t_def by simp
      qed
      show ?thesis
      proof (cases "t \<in> set (settled_order st u)")
        case True
        obtain i where i: "i < length (settled_order st u)" "settled_order st u ! i = t" using True by (auto simp: in_set_conv_nth)
        have before: "settled st v (settled_order st u ! i')" if "i' < i" for i'
        proof -
          have "\<kappa> u (settled_order st u ! i') < \<kappa> u (settled_order st u ! i)"
            using Lall[OF un] that i(1) by (auto simp: inv_settled_order_def sorted_wrt_iff_nth_less)
          moreover have "reachable u (settled_order st u ! i')"
          proof -
            have "settled_order st u ! i' \<in> set (settled_order st u)" using that i(1) by simp
            then show ?thesis using Lall[OF un] by (auto simp: inv_settled_order_def reachable_set_def)
          qed
          ultimately have "reachable v (settled_order st u ! i') \<and> \<kappa> v (settled_order st u ! i') < \<kappa> v t"
            using kappa_on_tree_path[OF on_tree_path] i(2) by auto
          then show ?thesis using next_target_props(2)[OF ne, of "settled_order st u ! i'"] t_def
            by (auto simp: unsettled'_def not_le[symmetric])
        qed
        have pi: "edge_pointer st j \<le> i" using P0(2)[of i] i unv \<open>s = v\<close> by (metis not_le)
        have "p = i" unfolding p_def
          by (rule skip_settled_eq) (use pi i before unv in auto)
        then have "initial_report_edge j st = offer v t st1" using res i by simp
        then show ?thesis using goal_from_offer True uu t_def by (simp add: obligation_def Let_def tg)
      next
        case False
        note PP = path_prop[OF Lall k v ne t_def un on_tree_path False]
        have allset: "settled st v (settled_order st u ! i)" if "i < length (settled_order st u)" for i
          using that PP(1) inv_settled_order_settled[OF Lall[OF v]] by (metis nth_mem)
        have "p = length (settled_order st u)" unfolding p_def
          by (rule skip_settled_eq) (use P0(1) allset in auto)
        then have res': "initial_report_edge j st = (if stack st u \<noteq> [] then offer v (hd (stack st u)) st1 else st1)"
          using res by simp
        have "top_le_target (initial_report_edge j st) v \<or> \<not> top_le_target (initial_report_edge j st) u"
        proof (cases "top_le_target st u")
          case True
          note GH = top_le_target_hd[OF Lall[OF un] DSall[OF un] Hall[OF un] True]
          have "hd (stack st u) = t" using GH(3) PP(3) by simp
          then show ?thesis using res' GH(1) goal_from_offer by simp
        next
          case False
          have "top_key (initial_report_edge j st) u = top_key st1 u"
            unfolding res' using uv by (simp add: offer_top_key_other)
          also have "\<dots> = top_key st u" by (simp add: st1_def top_key_def split: list.splits)
          finally have "\<not> top_le_target (initial_report_edge j st) u" using False tg by (simp add: top_le_target_iff)
          then show ?thesis by simp
        qed
        then show ?thesis using False uu t_def by (auto simp: obligation_def Let_def tg)
      qed
    qed
  qed
  have fr: "settled_order (initial_report_edge j st) = settled_order st" "settled (initial_report_edge j st) = settled st"
    "distance (initial_report_edge j st) = distance st" "parent (initial_report_edge j st) = parent st" "first_hop (initial_report_edge j st) = first_hop st"
    "sources_via (initial_report_edge j st) = sources_via st"
    by simp_all
  have Ls: "inv_settled_order k (initial_report_edge j st) y \<and> inv_distance (initial_report_edge j st) y" if "y < n" for y
    using Lall[OF that] DSall[OF that] unfolding inv_settled_order_def inv_distance_def fr by (rule conjI)
  have Os: "inv_outside (initial_report_edge j st)"
  proof -
    have "inv_outside st" using I by (simp add: inv_report_def)
    moreover have "stack (initial_report_edge j st) y = stack st y" if "y \<ge> n" for y
      unfolding res using sn that by (auto simp: offer_def st1_def split: option.splits)
    ultimately show ?thesis by (simp add: inv_outside_def)
  qed
  have Cs: "inv_sources_via (initial_report_edge j st)" using I by (simp add: inv_report_def inv_sources_via_def)
  show ?thesis using Ls Hs Cs Ps Os Qs IRs by (simp add: inv_report_def)
qed

lemma fold_ireport_inv:
  assumes "inv_round k st" "k \<ge> 1"
  shows "inv_report k m (fold initial_report_edge [0..<m] st)"
proof -
  have "inv_report k j (fold initial_report_edge [0..<j] st)" if "j \<le> m" for j
    using that
  proof (induction j)
    case 0 then show ?case using inv_round_rep[OF assms(1)] by simp
  next
    case (Suc j) then show ?case using initial_report_edge_inv assms(2) by simp
  qed
  then show ?thesis by simp
qed

text \<open>One iteration of Additional Report (with Lemma 7, correctness of pruning).\<close>
lemma additional_report_step_inv:
  assumes I: "inv_report k m st" and Q: "queue st \<noteq> []" and k: "k \<ge> 1"
  shows "inv_report k m (additional_report_step st)"
proof -
  define u where "u = hd (queue st)"
  define st1 where "st1 = st\<lparr>queue := tl (queue st)\<rparr>"
  define t where "t = hd (stack st u)"
  define x where "x = parent st u t"
  have res: "additional_report_step st = fold (\<lambda>s. offer s t) (sources_via st x u) st1"
    by (simp add: additional_report_step_def Let_def u_def st1_def t_def x_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_settled_order k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_distance st y"
    and Hall: "\<And>y. y < n \<Longrightarrow> inv_stack st y" and IQ: "inv_queue st" and IC: "inv_sources_via st"
    using I by (auto simp: inv_report_def)
  have Qd: "queue st = u # tl (queue st)" "distinct (queue st)" using Q IQ by (auto simp: u_def inv_queue_def)
  have uQ: "u \<in> set (queue st)" using Qd(1) by (metis list.set_intros(1))
  have un: "u < n" "stack st u \<noteq> []" using IQ uQ by (auto simp: inv_queue_def)
  have tn: "t < n" using H_V[OF Hall[OF un(1)]] un(2) by (simp add: t_def)
  have st1_simps[simp]: "settled_order st1 = settled_order st" "settled st1 = settled st" "stack st1 = stack st" "queue st1 = tl (queue st)"
    "distance st1 = distance st" "stack_key st1 = stack_key st" "parent st1 = parent st" "first_hop st1 = first_hop st" "sources_via st1 = sources_via st"
    "edge_pointer st1 = edge_pointer st"
    by (simp_all add: st1_def)
  have topk1: "top_key st1 = top_key st" by (simp add: top_key_def fun_eq_iff split: list.splits)
  have M2: "mono_step st1 (additional_report_step st)" unfolding res by (rule mono_step_fold_offer)
  have Csub: "set (sources_via st x u) \<subseteq> {..<n}" using IC by (auto simp: inv_sources_via_def)
  have Hs: "inv_stack (additional_report_step st) y" if "y < n" for y
  proof -
    have "inv_stack st1 y" using Hall[OF that] by (simp add: inv_stack_def)
    then show ?thesis unfolding res using tn by (rule fold_offer_inv_stack)
  qed
  have Qs: "inv_queue (additional_report_step st)"
  proof -
    have tlsub: "set (tl (queue st)) \<subseteq> set (queue st)" by (cases "queue st") auto
    have "inv_queue st1" using IQ Qd(2) tlsub by (auto simp: inv_queue_def distinct_tl)
    then show ?thesis unfolding res using Csub by (rule fold_offer_inv_queue)
  qed
  have tg: "next_target (additional_report_step st) = next_target st" "unsettled (additional_report_step st) = unsettled st" by simp_all
  have IRs: "inv_initial_report m (additional_report_step st)"
    unfolding inv_initial_report_def
  proof (intro allI impI)
    fix e v
    assume e: "e < m" and v: "v < n" and ne': "unsettled (additional_report_step st) v \<noteq> {}"
      and ee': "es!e = (v, tree_first_hop v (next_target (additional_report_step st) v))"
    have ne: "unsettled st v \<noteq> {}" and ee: "es!e = (v, tree_first_hop v (next_target st v))" using ne' ee' tg by auto
    have O: "obligation st v" using I e v ne ee by (auto simp: inv_report_def inv_initial_report_def)
    define tv where "tv = next_target st v"
    define uv where "uv = tree_first_hop v tv"
    have top_le_target_mono: "top_le_target st z \<Longrightarrow> top_le_target (additional_report_step st) z" for z
      using mono_step_top_le_target[OF M2] by (simp add: top_le_target_iff topk1)
    have ng: "\<not> top_le_target st z \<Longrightarrow> \<not> top_le_target (additional_report_step st) z \<or> z \<in> set (queue (additional_report_step st))" for z
    proof -
      assume ngz: "\<not> top_le_target st z"
      then have "\<not> top_le_target st1 z" by (simp add: top_le_target_iff topk1)
      show ?thesis
      proof (cases "top_key (additional_report_step st) z = top_key st1 z")
        case True then show ?thesis using \<open>\<not> top_le_target st1 z\<close> mono_step_next_target[OF M2] by (simp add: top_le_target_iff)
      next
        case False then show ?thesis using M2 by (auto simp: mono_step_def)
      qed
    qed
    have Qm: "set (tl (queue st)) \<subseteq> set (queue (additional_report_step st))"
      using M2 by (simp add: mono_step_def)
    show "obligation (additional_report_step st) v"
    proof (cases "tv \<in> set (settled_order st uv)")
      case True
      then have "top_le_target st v" using O by (simp add: obligation_def Let_def tv_def uv_def)
      then show ?thesis using top_le_target_mono True by (simp add: obligation_def Let_def tv_def uv_def)
    next
      case False
      have disj: "top_le_target st v \<or> \<not> top_le_target st uv \<or> uv \<in> set (queue st)"
        using O False by (simp add: obligation_def Let_def tv_def uv_def)
      have "top_le_target (additional_report_step st) v \<or> \<not> top_le_target (additional_report_step st) uv \<or> uv \<in> set (queue (additional_report_step st))"
      proof -
        { assume "top_le_target st v" then have ?thesis using top_le_target_mono by blast }
        moreover
        { assume "\<not> top_le_target st uv" then have ?thesis using ng by blast }
        moreover
        { assume inQ: "uv \<in> set (queue st)" and gu: "top_le_target st uv"
          have ?thesis
          proof (cases "uv = u")
            case False
            then have "uv \<in> set (tl (queue st))" using inQ Qd(1) by (metis set_ConsD)
            then show ?thesis using Qm by blast
          next
            case True
            \<comment> \<open>Lemma 7: the notification of \<open>tv\<close> from \<open>u\<close> to \<open>v\<close> is not pruned\<close>
            note TE = next_target_exact[OF Lall[OF v] k DSall[OF v] ne tv_def]
            have tvv: "tv \<noteq> v" "reachable v tv" using TE by auto
            note SP = tree_first_hop_props[OF tvv(2) tvv(1)]
            have on_tree_path: "on_tree_path v tv uv" using SP(1) uv_def by simp
            have uvn: "uv < n" using tree_first_hop_edge[OF tvv(2) tvv(1)] E_V uv_def by auto
            note PP = path_prop[OF Lall k v ne tv_def uvn on_tree_path False]
            note GH = top_le_target_hd[OF Lall[OF uvn] DSall[OF uvn] Hall[OF uvn] gu]
            have ttv: "t = tv" using GH(3) PP(3) True t_def by simp
            have ne_u: "unsettled st u \<noteq> {}" using PP(2) True by simp
            have "parent st u tv = tree_parent u tv"
              using next_target_exact(4)[OF Lall[OF un(1)] k DSall[OF un(1)] ne_u] PP(3) True by simp
            then have xx: "x = tree_parent u tv" using x_def ttv by simp
            have uvt: "u \<noteq> tv" using GH(1) PP(3) True next_target_exact(1)[OF Lall[OF un(1)] k DSall[OF un(1)] ne_u]
              by simp
            note PK = pruning_key[OF tvv(2) tvv(1) uv_def[folded True] uvt[folded True]]
            have xv: "x = tree_parent v tv" "x \<noteq> v" "tree_first_hop v x = u"
              using PK True xx by auto
            have xL: "x \<in> set (settled_order st v)"
            proof (rule ccontr)
              assume "x \<notin> set (settled_order st v)"
              then have "x \<in> unsettled st v" using PK(4) xv(1) inv_settled_order_unsettled[OF Lall[OF v]] by simp
              moreover have "\<kappa> v x < \<kappa> v tv" using PK(5) xv(1) by (simp add: kappa_def key_less_iff)
              ultimately show False using next_target_props(2)[OF ne] tv_def by (simp add: not_le[symmetric])
            qed
            have vC: "v \<in> set (sources_via st x u)" using IC v xv xL by (auto simp: inv_sources_via_def)
            have Dt: "distance st1 v t = Some (the (distance st v tv))"
              using TE(3) tvv(2) reachable_delta ttv by fastforce
            have unv: "\<not> settled st1 v t" using TE(6) inv_settled_order_settled[OF Lall[OF v]] ttv by simp
            have "key_le (top_key (additional_report_step st) v) (Some (the (distance st v tv), tv))"
              unfolding res using fold_offer_top_le_target[OF vC unv Dt] ttv by simp
            moreover have "next_target (additional_report_step st) v = next_target st v"
              using mono_step_next_target[OF M2] by simp
            ultimately have "top_le_target (additional_report_step st) v"
              using top_le_target_of_offer_next_target'[OF Lall[OF v] k DSall[OF v] ne] tv_def by simp
            then show ?thesis by simp
          qed }
        ultimately show ?thesis using disj by blast
      qed
      then show ?thesis using False by (simp add: obligation_def Let_def tv_def uv_def tg)
    qed
  qed
  have fr: "settled_order (additional_report_step st) = settled_order st" "settled (additional_report_step st) = settled st"
    "distance (additional_report_step st) = distance st" "parent (additional_report_step st) = parent st" "first_hop (additional_report_step st) = first_hop st"
    "sources_via (additional_report_step st) = sources_via st" "edge_pointer (additional_report_step st) = edge_pointer st"
    by simp_all
  have Ls: "inv_settled_order k (additional_report_step st) y \<and> inv_distance (additional_report_step st) y" if "y < n" for y
    using Lall[OF that] DSall[OF that] unfolding inv_settled_order_def inv_distance_def fr by (rule conjI)
  have Os: "inv_outside (additional_report_step st)"
  proof -
    have "inv_outside st" using I by (simp add: inv_report_def)
    moreover have "stack (additional_report_step st) y = stack st y" if "y \<ge> n" for y
    proof -
      have "stack (fold (\<lambda>s. offer s t) ss st1) y = stack st1 y" if "set ss \<subseteq> {..<n}" for ss
        using that \<open>y \<ge> n\<close> by (induction ss arbitrary: st1) (auto simp: offer_def split: option.splits)
      then show ?thesis unfolding res using Csub by simp
    qed
    ultimately show ?thesis by (simp add: inv_outside_def)
  qed
  have Cs: "inv_sources_via (additional_report_step st)" using IC by (simp add: inv_sources_via_def)
  have Ps: "inv_edge_pointer (additional_report_step st)" using I by (simp add: inv_report_def inv_edge_pointer_def)
  show ?thesis using Ls Hs Cs Ps Os Qs IRs by (simp add: inv_report_def)
qed

text \<open>Lemma 4/7: when \<open>Q\<close> is empty, every source with an unsettled reachable
  vertex has its target at the top of its stack.\<close>
lemma report_end_top_le_target:
  assumes I: "inv_report k m st" and Q: "queue st = []" and k: "k \<ge> 1"
  shows "v < n \<Longrightarrow> unsettled st v \<noteq> {} \<Longrightarrow> top_le_target st v"
proof (induction "edge_count v (next_target st v)" arbitrary: v rule: less_induct)
  case less
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_settled_order k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_distance st y"
    using I by (auto simp: inv_report_def)
  define t where "t = next_target st v"
  define u where "u = tree_first_hop v t"
  note TE = next_target_exact[OF Lall[OF less.prems(1)] k DSall[OF less.prems(1)] less.prems(2) t_def]
  have tv: "t \<noteq> v" "reachable v t" using TE by auto
  note SE = tree_first_hop_edge[OF tv(2) tv(1)]
  obtain e where e: "e < m" "es!e = (v,u)" using SE(1) u_def by (auto simp: in_set_conv_nth)
  have O: "obligation st v" using I e less.prems by (auto simp: inv_report_def inv_initial_report_def u_def t_def)
  show ?case
  proof (cases "t \<in> set (settled_order st u)")
    case True then show ?thesis using O by (simp add: obligation_def Let_def t_def u_def)
  next
    case False
    have disj: "top_le_target st v \<or> \<not> top_le_target st u" using O False Q by (simp add: obligation_def Let_def t_def u_def)
    have un: "u < n" using SE(1) E_V u_def by auto
    have on_tree_path: "on_tree_path v t u" using tree_first_hop_props(1)[OF tv(2) tv(1)] u_def by simp
    note PP = path_prop[OF Lall k less.prems(1,2) t_def un on_tree_path False]
    have "edge_count u t < edge_count v t"
    proof -
      have "the (\<delta> v t) = the (\<delta> v u) \<oplus> the (\<delta> u t)" using on_tree_path_split[OF on_tree_path] by simp
      then show ?thesis using SE(2) u_def by (simp add: edge_count_def edge_dist_pair_def dist_pair_add_def)
    qed
    then have "top_le_target st u" using less.hyps[OF _ un PP(2)] PP(3) t_def by simp
    then show ?thesis using disj by simp
  qed
qed

lemma report_end:
  assumes I: "inv_report k m st" and Q: "queue st = []" and k: "k \<ge> 1" and v: "v < n"
  shows "unsettled st v \<noteq> {} \<Longrightarrow> stack st v \<noteq> [] \<and> hd (stack st v) = next_target st v"
    "unsettled st v = {} \<Longrightarrow> stack st v = []"
proof -
  have L: "inv_settled_order k st v" and DS: "inv_distance st v" and H: "inv_stack st v" using I v by (auto simp: inv_report_def)
  show "unsettled st v \<noteq> {} \<Longrightarrow> stack st v \<noteq> [] \<and> hd (stack st v) = next_target st v"
    using top_le_target_hd[OF L DS H report_end_top_le_target[OF I Q k v]] by simp
  show "unsettled st v = {} \<Longrightarrow> stack st v = []"
    using top_lower(3)[OF L DS H] by blast
qed


subsection \<open>The Run phase\<close>

subsubsection \<open>Relaxing all outgoing edges\<close>

lemma distinct_out_neighbors: "distinct (out_neighbors x)"
proof -
  have "distinct (filter (\<lambda>e. fst e = x) es)" using es_distinct by simp
  moreover have "inj_on snd (set (filter (\<lambda>e. fst e = x) es))" by (auto simp: inj_on_def)
  ultimately show ?thesis by (simp add: out_neighbors_def distinct_map)
qed

definition relaxed_entry :: "'w prr_state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w dist_pair option \<times> nat \<times> nat" where
  "relaxed_entry st v x z = (if settled st v z then (distance st v z, parent st v z, first_hop st v z) else
     (let d = the (distance st v x) \<oplus> edge_dist_pair x z in
      if distance st v z = None \<or> (d, x) < (the (distance st v z), parent st v z)
      then (Some d, x, if v = x then z else first_hop st v x)
      else (distance st v z, parent st v z, first_hop st v z)))"

abbreviation "entry st v z \<equiv> (distance st v z, parent st v z, first_hop st v z)"

lemma relax_entry_same: "entry (relax v x z st) v z = relaxed_entry st v x z"
  by (auto simp: relax_def relaxed_entry_def Let_def)

lemma relax_entry_other: "z \<noteq> t \<Longrightarrow> entry (relax s x t st) v z = entry st v z"
  by (auto simp: relax_def Let_def)

lemma relax_noop_settled: "settled st s t \<Longrightarrow> relax s x t st = st"
  by (simp add: relax_def)

lemma fold_relax_entry:
  assumes "distinct ts" "settled st v x"
  shows "entry (fold (relax v x) ts st) v z = (if z \<in> set ts then relaxed_entry st v x z else entry st v z)"
  using assms
proof (induction ts arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons a ts)
  let ?st' = "relax v x a st"
  have ss: "settled ?st' v x" using Cons.prems by simp
  have IH: "entry (fold (relax v x) ts ?st') v z = (if z \<in> set ts then relaxed_entry ?st' v x z else entry ?st' v z)"
    using Cons.IH[OF _ ss] Cons.prems by simp
  have relaxed_entry_eq: "relaxed_entry ?st' v x z = relaxed_entry st v x z" if "z \<noteq> a" for z
  proof (cases "a = x")
    case True then show ?thesis using relax_noop_settled[OF Cons.prems(2)] by simp
  next
    case False
    have e1: "entry ?st' v z = entry st v z" by (rule relax_entry_other[OF that])
    have e2: "entry ?st' v x = entry st v x" by (rule relax_entry_other) (use False in auto)
    from e1 e2 have eqs: "distance ?st' v z = distance st v z" "parent ?st' v z = parent st v z" "first_hop ?st' v z = first_hop st v z"
      "distance ?st' v x = distance st v x" "first_hop ?st' v x = first_hop st v x" by simp_all
    have ss': "settled ?st' = settled st" by simp
    show ?thesis unfolding relaxed_entry_def eqs ss' by (rule HOL.refl)
  qed
  show ?case
  proof (cases "z \<in> set ts")
    case True
    then have "z \<noteq> a" using Cons.prems by auto
    then show ?thesis using IH True relaxed_entry_eq by simp
  next
    case False
    then show ?thesis using IH relax_entry_same[of v x a st] relax_entry_other[of z a v x st v]
      by (cases "z = a") auto
  qed
qed

lemma relax_all_entry:
  assumes "settled st v x"
  shows "entry (relax_all v x st) v z = (if (x,z) \<in> set es then relaxed_entry st v x z else entry st v z)"
  unfolding relax_all_def using fold_relax_entry[OF distinct_out_neighbors assms] in_out_neighbors_iff by simp

lemma relax_min_snoc:
  "relax_min (Lv @ [t]) v z = (if (t,z) \<in> set es then
     (case relax_min Lv v z of None \<Rightarrow> Some (the (\<delta> v t) \<oplus> edge_dist_pair t z, t)
        | Some a \<Rightarrow> Some (min a (the (\<delta> v t) \<oplus> edge_dist_pair t z, t)))
     else relax_min Lv v z)"
proof -
  have RC: "relax_candidates (Lv @ [t]) v z = relax_candidates Lv v z \<union> (if (t,z) \<in> set es then {(the (\<delta> v t) \<oplus> edge_dist_pair t z, t)} else {})"
    by (auto simp: relax_candidates_def)
  show ?thesis
  proof (cases "(t,z) \<in> set es")
    case True
    show ?thesis
    proof (cases "relax_candidates Lv v z = {}")
      case True' : True
      then show ?thesis using True RC by (simp add: relax_min_def)
    next
      case False
      then show ?thesis using True RC
        by (simp add: relax_min_def Min_insert min.commute)
    qed
  next
    case False then show ?thesis using RC by (simp add: relax_min_def)
  qed
qed

subsubsection \<open>Rows\<close>

definition same_row :: "'w prr_state \<Rightarrow> 'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "same_row st st' v \<longleftrightarrow> settled_order st' v = settled_order st v \<and> settled st' v = settled st v \<and> distance st' v = distance st v
     \<and> parent st' v = parent st v \<and> first_hop st' v = first_hop st v \<and> stack st' v = stack st v \<and> stack_key st' v = stack_key st v"

lemma same_row_inv:
  assumes "same_row st st' v"
  shows "inv_settled_order k st' v = inv_settled_order k st v" "inv_distance st' v = inv_distance st v" "inv_stack st' v = inv_stack st v"
    "unsettled st' v = unsettled st v" "next_target st' v = next_target st v"
  using assms by (simp_all add: same_row_def inv_settled_order_def inv_distance_def inv_stack_def unsettled'_def next_target'_def)

lemma settle_row_other: "v' \<noteq> v \<Longrightarrow> same_row st (settle v x st) v'"
  by (simp add: same_row_def settle_def pop_settled_def settle_mark_def relax_all_other)

lemma settle_simps:
  "settled_order (settle v x st) = (settled_order st)(v := settled_order st v @ [x])"
  "settled (settle v x st) = update2 (settled st) v x True"
  "sources_via (settle v x st) = (if v \<noteq> x then update2 (sources_via st) x (first_hop st v x) (v # sources_via st x (first_hop st v x)) else sources_via st)"
  "edge_pointer (settle v x st) = edge_pointer st" "queue (settle v x st) = queue st"
  "stack_key (settle v x st) = stack_key st"
  "stack (settle v x st) = (stack st)(v := dropWhile (update2 (settled st) v x True v) (stack st v))"
  by (simp_all add: settle_def pop_settled_def settle_mark_def)

lemma settle_entry:
  "entry (settle v x st) v z = (if (x,z) \<in> set es then relaxed_entry (settle_mark v x st) v x z else entry st v z)"
proof -
  have "settled (settle_mark v x st) v x" by (simp add: settle_mark_def)
  then show ?thesis unfolding settle_def using relax_all_entry by simp
qed

lemma settle_inv_edge_pointer: "inv_edge_pointer st \<Longrightarrow> inv_edge_pointer (settle v x st)"
  unfolding inv_edge_pointer_def settle_simps by (auto simp: nth_append)

lemma settle_inv_outside: "v < n \<Longrightarrow> inv_outside st \<Longrightarrow> inv_outside (settle v x st)"
  unfolding inv_outside_def settle_simps by auto

subsubsection \<open>Settling the target\<close>

context
  fixes k st v
  assumes L: "inv_settled_order k st v" and DS: "inv_distance st v" and H: "inv_stack st v" and k: "k \<ge> 1"
    and ne: "unsettled st v \<noteq> {}" and hdt: "stack st v \<noteq> []" "hd (stack st v) = next_target st v"
begin

private abbreviation "t \<equiv> next_target st v"
private abbreviation "st' \<equiv> settle v t st"

private lemma TE: "t \<noteq> v" "relax_min (settled_order st v) v t = Some (the (\<delta> v t), tree_parent v t)"
    "distance st v t = \<delta> v t" "parent st v t = tree_parent v t" "reachable v t" "t \<notin> set (settled_order st v)"
  using next_target_exact[OF L k DS ne HOL.refl] by auto

private lemma St: "first_hop st v t = tree_first_hop v t"
proof -
  have "first_hop st v t = (if parent st v t = v then t else tree_first_hop v (parent st v t))"
    using DS TE by (auto simp: inv_distance_def)
  then show ?thesis using tree_first_hop_unfold[OF TE(5) TE(1)] TE(4) by simp
qed

private lemma Dt: "distance st v t = Some (the (\<delta> v t))"
  using TE(3) TE(5) reachable_delta by fastforce

lemma settle_next_target_inv_settled_order: "inv_settled_order (Suc k) st' v"
proof -
  have Lv: "distinct (settled_order st v)" "sorted_wrt (\<lambda>a b. \<kappa> v a < \<kappa> v b) (settled_order st v)"
    "set (settled_order st v) \<subseteq> reachable_set v" "length (settled_order st v) = min k (card (reachable_set v))"
    "\<forall>y\<in>set (settled_order st v). \<forall>z. reachable v z \<and> \<kappa> v z < \<kappa> v y \<longrightarrow> z \<in> set (settled_order st v)"
    using L by (auto simp: inv_settled_order_def)
  have lt: "\<kappa> v a < \<kappa> v t" if "a \<in> set (settled_order st v)" for a
  proof -
    have "a \<noteq> t" using that TE(6) by auto
    then have "\<kappa> v a \<noteq> \<kappa> v t" by (auto dest: kappa_inj)
    moreover have "\<not> \<kappa> v t < \<kappa> v a" using Lv(5) that TE(5,6) by blast
    ultimately show ?thesis by auto
  qed
  have len: "length (settled_order st v) = k" using inv_settled_order_len_k[OF L ne] .
  have "card (set (settled_order st v)) < card (reachable_set v)"
  proof -
    have "set (settled_order st v) \<subset> reachable_set v" using Lv(3) TE(5,6) by auto
    then show ?thesis by (simp add: psubset_card_mono)
  qed
  then have lenR: "k < card (reachable_set v)" using inv_settled_order_card[OF L] len by simp
  have dc: "z \<in> set (settled_order st v @ [t])" if "y \<in> set (settled_order st v @ [t])" "reachable v z" "\<kappa> v z < \<kappa> v y" for y z
  proof (cases "y = t")
    case True
    then have "z \<notin> unsettled st v" using next_target_props(2)[OF ne, of z] that by (auto simp: not_le[symmetric])
    then show ?thesis using that(2) inv_settled_order_unsettled[OF L] by auto
  next
    case False then show ?thesis using that Lv(5) by auto
  qed
  show ?thesis unfolding inv_settled_order_def settle_simps
    using Lv TE(5,6) lt lenR len dc inv_settled_order_settled[OF L]
    by (auto simp: sorted_wrt_append)
qed

lemma settle_next_target_inv_distance: "inv_distance st' v"
proof -
  have Lt: "settled_order st' v = settled_order st v @ [t]" by (simp add: settle_simps)
  have sm: "settled (settle_mark v t st) v z \<longleftrightarrow> z \<in> set (settled_order st v @ [t])" for z
    using inv_settled_order_settled[OF L] by (auto simp: settle_mark_def)
  have smD: "distance (settle_mark v t st) = distance st" "parent (settle_mark v t st) = parent st" "first_hop (settle_mark v t st) = first_hop st"
    by simp_all
  have E: "entry st' v z = (if (t,z) \<in> set es then relaxed_entry (settle_mark v t st) v t z else entry st v z)" for z
    by (rule settle_entry)
  have relaxed_entry_settled: "relaxed_entry (settle_mark v t st) v t z = entry st v z" if "z \<in> set (settled_order st v @ [t])" for z
    using that sm[of z] by (simp add: relaxed_entry_def)
  have old_in: "z \<in> set (settled_order st v) \<Longrightarrow> distance st v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> parent st v z = tree_parent v z \<and> first_hop st v z = tree_first_hop v z)"
    for z using DS by (auto simp: inv_distance_def)
  have old_out: "z \<notin> set (settled_order st v) \<Longrightarrow> distance st v z = map_option fst (relax_min (settled_order st v) v z)
        \<and> (relax_min (settled_order st v) v z \<noteq> None \<longrightarrow> parent st v z = snd (the (relax_min (settled_order st v) v z))
              \<and> first_hop st v z = (if parent st v z = v then z else tree_first_hop v (parent st v z)))" for z
    using DS by (auto simp: inv_distance_def)
  have part1: "distance st' v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> parent st' v z = tree_parent v z \<and> first_hop st' v z = tree_first_hop v z)"
    if "z \<in> set (settled_order st' v)" for z
  proof -
    have "entry st' v z = entry st v z" using E[of z] relaxed_entry_settled[of z] that Lt by auto
    moreover have "distance st v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> parent st v z = tree_parent v z \<and> first_hop st v z = tree_first_hop v z)"
    proof (cases "z = t")
      case True then show ?thesis using TE St by simp
    next
      case False then show ?thesis using that Lt old_in by simp
    qed
    ultimately show ?thesis by simp
  qed
  have part2: "distance st' v z = map_option fst (relax_min (settled_order st' v) v z)
        \<and> (relax_min (settled_order st' v) v z \<noteq> None \<longrightarrow> parent st' v z = snd (the (relax_min (settled_order st' v) v z))
              \<and> first_hop st' v z = (if parent st' v z = v then z else tree_first_hop v (parent st' v z)))"
    if zn: "z \<notin> set (settled_order st' v)" for z
  proof -
    have zL: "z \<notin> set (settled_order st v)" "z \<noteq> t" using zn Lt by auto
    note OO = old_out[OF zL(1)]
    show ?thesis
    proof (cases "(t,z) \<in> set es")
      case False
      then show ?thesis using E[of z] OO Lt relax_min_snoc[of "settled_order st v" t v z] by simp
    next
      case True
      define c where "c = the (\<delta> v t) \<oplus> edge_dist_pair t z"
      have unz: "\<not> settled (settle_mark v t st) v z" using sm[of z] zL by simp
      have RV: "relaxed_entry (settle_mark v t st) v t z = (if distance st v z = None \<or> (c, t) < (the (distance st v z), parent st v z)
          then (Some c, t, tree_first_hop v t) else entry st v z)"
        using unz Dt TE(1) St by (simp add: relaxed_entry_def c_def Let_def)
      have RM: "relax_min (settled_order st v @ [t]) v z = (case relax_min (settled_order st v) v z of None \<Rightarrow> Some (c, t)
          | Some a \<Rightarrow> Some (min a (c, t)))"
        unfolding c_def using relax_min_snoc[of "settled_order st v" t v z] True by simp
      show ?thesis
      proof (cases "relax_min (settled_order st v) v z")
        case None
        then show ?thesis using E[of z] True RV RM OO Lt TE(1) by simp
      next
        case (Some a)
        obtain d0 x0 where a: "a = (d0,x0)" by (cases a)
        have x0L: "x0 \<in> set (settled_order st v)" using relax_min_SomeD(1)[OF Some[unfolded a]] .
        have neq: "(d0,x0) \<noteq> (c,t)" using x0L TE(6) by auto
        have old: "distance st v z = Some d0" "parent st v z = x0" "first_hop st v z = (if x0 = v then z else tree_first_hop v x0)"
          using OO Some a by auto
        show ?thesis
        proof (cases "(c,t) < (d0,x0)")
          case True
          then have "min (d0,x0) (c,t) = (c,t)" using min_absorb2[OF less_imp_le[OF True]] by simp
          then show ?thesis using E[of z] \<open>(t,z) \<in> set es\<close> RV RM Some a old True Lt TE(1) by simp
        next
          case False
          then have "(d0,x0) < (c,t)" using neq by auto
          then have "min (d0,x0) (c,t) = (d0,x0)" by (rule min_absorb1[OF less_imp_le])
          then show ?thesis using E[of z] \<open>(t,z) \<in> set es\<close> RV RM Some a old False Lt by (auto split: if_splits)
        qed
      qed
    qed
  qed
  show ?thesis unfolding inv_distance_def using part1 part2 by blast
qed

lemma settle_next_target_D_mono: "distance st v z \<noteq> None \<Longrightarrow> distance st' v z \<noteq> None \<and> the (distance st' v z) \<le> the (distance st v z)"
proof -
  assume nn: "distance st v z \<noteq> None"
  have E: "entry st' v z = (if (t,z) \<in> set es then relaxed_entry (settle_mark v t st) v t z else entry st v z)"
    by (rule settle_entry)
  then show ?thesis using nn by (auto simp: relaxed_entry_def Let_def key_less_iff le_less split: if_splits)
qed

lemma settle_next_target_inv_stack: "inv_stack st' v"
proof -
  let ?P = "update2 (settled st) v t True v"
  have Hs: "stack st' v = dropWhile ?P (stack st v)" by (simp add: settle_simps)
  have Hv: "distinct (stack st v)" "sorted_wrt (\<lambda>a b. (stack_key st v a, a) < (stack_key st v b, b)) (stack st v)"
    "\<forall>z\<in>set (stack st v). z < n \<and> (\<not> settled st v z \<longrightarrow> distance st v z \<noteq> None \<and> the (distance st v z) \<le> stack_key st v z)"
    using H by (auto simp: inv_stack_def)
  have dw: "dropWhile ?P (stack st v) = drop (length (takeWhile ?P (stack st v))) (stack st v)"
    by (metis append_eq_conv_conj takeWhile_dropWhile_id)
  have 1: "distinct (stack st' v)" using Hv(1) Hs dw by (simp add: distinct_drop)
  have 2: "sorted_wrt (\<lambda>a b. (stack_key st' v a, a) < (stack_key st' v b, b)) (stack st' v)"
    using Hv(2) Hs dw by (simp add: settle_simps sorted_wrt_drop)
  have 3: "z < n \<and> (\<not> settled st' v z \<longrightarrow> distance st' v z \<noteq> None \<and> the (distance st' v z) \<le> stack_key st' v z)"
    if "z \<in> set (stack st' v)" for z
  proof -
    have zH: "z \<in> set (stack st v)" using that Hs set_dropWhileD by fastforce
    have "\<not> settled st' v z \<Longrightarrow> \<not> settled st v z" by (simp add: settle_simps split: if_splits)
    moreover have "\<not> settled st v z \<Longrightarrow> distance st' v z \<noteq> None \<and> the (distance st' v z) \<le> stack_key st v z"
      using Hv(3) zH settle_next_target_D_mono[of z] by (meson order_trans)
    ultimately show ?thesis using Hv(3) zH by (simp add: settle_simps)
  qed
  have 4: "\<not> settled st' v (hd (stack st' v))" if "stack st' v \<noteq> []"
    using that Hs hd_dropWhile[of ?P "stack st v"] by (simp add: settle_simps)
  show ?thesis unfolding inv_stack_def using 1 2 3 4 by blast
qed

lemma settle_next_target_inv_sources_via: "inv_sources_via st \<Longrightarrow> v < n \<Longrightarrow> inv_sources_via st'"
proof -
  assume C: "inv_sources_via st" and vn: "v < n"
  have Csim: "sources_via st' = update2 (sources_via st) t (tree_first_hop v t) (v # sources_via st t (tree_first_hop v t))"
    using TE(1) St by (simp add: settle_simps)
  have Lsim: "settled_order st' = (settled_order st)(v := settled_order st v @ [t])" by (simp add: settle_simps)
  have vnotin: "v \<notin> set (sources_via st t (tree_first_hop v t))" using C TE(6) by (auto simp: inv_sources_via_def)
  show ?thesis unfolding inv_sources_via_def Csim Lsim
  proof (intro allI)
    fix x u
    show "distinct (update2 (sources_via st) t (tree_first_hop v t) (v # sources_via st t (tree_first_hop v t)) x u) \<and>
         set (update2 (sources_via st) t (tree_first_hop v t) (v # sources_via st t (tree_first_hop v t)) x u) =
         {s. s < n \<and> s \<noteq> x \<and> x \<in> set (((settled_order st)(v := settled_order st v @ [t])) s) \<and> tree_first_hop s x = u}"
    proof (cases "x = t \<and> u = tree_first_hop v t")
      case True
      then show ?thesis using C vnotin vn TE(1) by (auto simp: inv_sources_via_def)
    next
      case False
      then show ?thesis using C by (auto simp: inv_sources_via_def)
    qed
  qed
qed

end

lemma inv_settled_order_Suc_full:
  assumes "inv_settled_order k st v" "unsettled st v = {}"
  shows "inv_settled_order (Suc k) st v"
proof -
  have "set (settled_order st v) = reachable_set v" using inv_settled_order_full_iff[OF assms(1)] assms(2) by simp
  then have "length (settled_order st v) = card (reachable_set v)" using inv_settled_order_card[OF assms(1)] by simp
  then have "card (reachable_set v) \<le> k" using assms(1) unfolding inv_settled_order_def by (metis min.cobounded1)
  then show ?thesis using assms(1) by (simp add: inv_settled_order_def)
qed

definition inv_run :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "inv_run k i st \<longleftrightarrow> (\<forall>v<n. if v < i then inv_settled_order (Suc k) st v \<and> inv_distance st v \<and> inv_stack st v
       else inv_settled_order k st v \<and> inv_distance st v \<and> inv_stack st v
         \<and> (unsettled st v \<noteq> {} \<longrightarrow> stack st v \<noteq> [] \<and> hd (stack st v) = next_target st v)
         \<and> (unsettled st v = {} \<longrightarrow> stack st v = []))
    \<and> inv_sources_via st \<and> inv_edge_pointer st \<and> inv_outside st \<and> queue st = []"

lemma report_end_run:
  assumes I: "inv_report k m st" and Q: "queue st = []" and k: "k \<ge> 1"
  shows "inv_run k 0 st"
  using I Q report_end[OF I Q k] by (auto simp: inv_run_def inv_report_def)

lemma run_source_inv:
  assumes I: "inv_run k i st" and i: "i < n" and k: "k \<ge> 1"
  shows "inv_run k (Suc i) (run_source i st)"
proof -
  have R: "inv_settled_order k st i" "inv_distance st i" "inv_stack st i"
    "unsettled st i \<noteq> {} \<longrightarrow> stack st i \<noteq> [] \<and> hd (stack st i) = next_target st i" "unsettled st i = {} \<longrightarrow> stack st i = []"
    using I i by (auto simp: inv_run_def)
  have C: "inv_sources_via st" "inv_edge_pointer st" "inv_outside st" "queue st = []" using I by (auto simp: inv_run_def)
  show ?thesis
  proof (cases "unsettled st i = {}")
    case True
    then have [simp]: "run_source i st = st" using R(5) by (simp add: run_source_def)
    show ?thesis using I inv_settled_order_Suc_full[OF R(1) True]
      by (auto simp: inv_run_def less_Suc_eq)
  next
    case False
    then have hd: "stack st i \<noteq> []" "hd (stack st i) = next_target st i" using R(4) by auto
    then have rs: "run_source i st = settle i (next_target st i) st" by (simp add: run_source_def)
    note row = settle_row_other[of _ i st "next_target st i"]
    have new: "inv_settled_order (Suc k) (run_source i st) i \<and> inv_distance (run_source i st) i \<and> inv_stack (run_source i st) i"
      unfolding rs using settle_next_target_inv_settled_order[OF R(1-3) k False hd] settle_next_target_inv_distance[OF R(1-3) k False hd]
        settle_next_target_inv_stack[OF R(1-3) k False hd] by simp
    have others: "(if v < Suc i then inv_settled_order (Suc k) (run_source i st) v \<and> inv_distance (run_source i st) v \<and> inv_stack (run_source i st) v
       else inv_settled_order k (run_source i st) v \<and> inv_distance (run_source i st) v \<and> inv_stack (run_source i st) v
         \<and> (unsettled (run_source i st) v \<noteq> {} \<longrightarrow> stack (run_source i st) v \<noteq> [] \<and> hd (stack (run_source i st) v) = next_target (run_source i st) v)
         \<and> (unsettled (run_source i st) v = {} \<longrightarrow> stack (run_source i st) v = []))" if "v < n" for v
    proof (cases "v = i")
      case True then show ?thesis using new by simp
    next
      case False
      have re: "same_row st (run_source i st) v" unfolding rs using row[OF False] .
      have stack_eq: "stack (run_source i st) v = stack st v" using re by (simp add: same_row_def)
      show ?thesis using I that False same_row_inv[OF re] stack_eq by (auto simp: inv_run_def less_Suc_eq)
    qed
    have Cs: "inv_sources_via (run_source i st)" unfolding rs by (rule settle_next_target_inv_sources_via[OF R(1-3) k False hd C(1) i])
    have Ps: "inv_edge_pointer (run_source i st)" unfolding rs by (rule settle_inv_edge_pointer[OF C(2)])
    have Os: "inv_outside (run_source i st)" unfolding rs by (rule settle_inv_outside[OF i C(3)])
    have Qs: "queue (run_source i st) = []" unfolding rs using C(4) by (simp add: settle_simps)
    show ?thesis unfolding inv_run_def using others Cs Ps Os Qs by blast
  qed
qed

lemma fold_run_inv:
  assumes "inv_run k 0 st" "k \<ge> 1"
  shows "inv_round (Suc k) (fold run_source [0..<n] st)"
proof -
  have "inv_run k i (fold run_source [0..<i] st)" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0 then show ?case using assms by simp
  next
    case (Suc i) then show ?case using run_source_inv assms(2) by simp
  qed
  then have "inv_run k n (fold run_source [0..<n] st)" by simp
  then show ?thesis by (auto simp: inv_run_def inv_round_def)
qed

subsection \<open>Initialization\<close>

definition inv_init :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "inv_init i st \<longleftrightarrow> (\<forall>v<n. if v < i then inv_settled_order 1 st v \<and> inv_distance st v \<and> inv_stack st v
       else settled_order st v = [] \<and> (\<forall>z. \<not> settled st v z) \<and> stack st v = [] \<and> (\<forall>z. distance st v z = None))
    \<and> (\<forall>x u. sources_via st x u = []) \<and> (\<forall>e. edge_pointer st e = 0) \<and> inv_outside st \<and> queue st = []"

lemma inv_init_0: "inv_init 0 initial_state"
  by (simp add: inv_init_def initial_state_def inv_outside_def)

lemma init_source_inv:
  assumes I: "inv_init i st" and i: "i < n"
  shows "inv_init (Suc i) (init_source i st)"
proof -
  define st0 where "st0 = st\<lparr>distance := update2 (distance st) i i (Some (0,0))\<rparr>"
  have res: "init_source i st = settle i i st0" by (simp add: init_source_def st0_def)
  have row: "settled_order st i = []" "\<forall>z. \<not> settled st i z" "stack st i = []" "\<forall>z. distance st i z = None"
    using I i by (auto simp: inv_init_def)
  have st0s[simp]: "settled_order st0 = settled_order st" "settled st0 = settled st" "stack st0 = stack st" "sources_via st0 = sources_via st"
    "edge_pointer st0 = edge_pointer st" "queue st0 = queue st" "parent st0 = parent st" "first_hop st0 = first_hop st"
    by (simp_all add: st0_def)
  have D0: "distance st0 i z = (if z = i then Some (0,0) else None)" for z using row by (simp add: st0_def)
  let ?st' = "init_source i st"
  have Ls: "settled_order ?st' i = [i]" "settled ?st' i z \<longleftrightarrow> z = i" "stack ?st' i = []" for z
    unfolding res using row by (simp_all add: settle_simps)
  have E: "entry ?st' i z = (if (i,z) \<in> set es then relaxed_entry (settle_mark i i st0) i i z else entry st0 i z)" for z
    unfolding res by (rule settle_entry)
  have smset: "settled (settle_mark i i st0) i z \<longleftrightarrow> z = i" for z using row by (simp add: settle_mark_def)
  have rvz: "relaxed_entry (settle_mark i i st0) i i z = (if z = i then entry st0 i z else (Some (edge_dist_pair i z), i, z))" for z
    using smset D0 by (simp add: relaxed_entry_def)
  have invL: "inv_settled_order 1 ?st' i"
  proof -
    have "\<not> \<kappa> i z < \<kappa> i i" if "reachable i z" for z
    proof
      assume "\<kappa> i z < \<kappa> i i"
      then have lt: "the (\<delta> i z) < (0,0) \<or> (the (\<delta> i z) = (0,0) \<and> z < i)"
        by (simp add: kappa_def key_less_iff) (auto simp: le_less)
      obtain d where d: "\<delta> i z = Some d" using \<open>reachable i z\<close> reachable_delta by blast
      show False
      proof (cases "z = i")
        case True then show False using lt by simp
      next
        case False
        have "(0,0) < d" using delta_pos[OF d False] .
        then show False using lt d by auto
      qed
    qed
    then show ?thesis using Ls card_reachable_set_pos[of i]
      by (auto simp: inv_settled_order_def Suc_le_eq)
  qed
  have invDS: "inv_distance ?st' i"
  proof -
    have a: "distance ?st' i i = Some (0,0)" using E[of i] rvz[of i] D0[of i] by (auto split: if_splits)
    have b: "entry ?st' i z = (if (i,z) \<in> set es then (Some (edge_dist_pair i z), i, z) else (None, parent st i z, first_hop st i z))"
      if "z \<noteq> i" for z
      using E[of z] rvz[of z] that D0[of z] by simp
    have rm: "relax_min [i] i z = (if (i,z) \<in> set es then Some (edge_dist_pair i z, i) else None)" for z
      using relax_min_snoc[of "[]" i i z] by (simp add: relax_min_def relax_candidates_def)
    have b1: "distance ?st' i z = Some (edge_dist_pair i z) \<and> parent ?st' i z = i \<and> first_hop ?st' i z = z" if "z \<noteq> i" "(i,z) \<in> set es" for z
      using b[OF that(1)] that(2) by simp
    have b2: "distance ?st' i z = None" if "z \<noteq> i" "(i,z) \<notin> set es" for z
      using b[OF that(1)] that(2) by simp
    show ?thesis unfolding inv_distance_def Ls(1) using a b1 b2 rm by auto
  qed
  have invH: "inv_stack ?st' i" using Ls(3) by (simp add: inv_stack_def)
  have others: "same_row st ?st' v" if "v \<noteq> i" for v
  proof -
    have "same_row st0 (settle i i st0) v" by (rule settle_row_other[OF that])
    moreover have "same_row st st0 v" using that by (simp add: same_row_def st0_def)
    ultimately show ?thesis unfolding res by (simp add: same_row_def)
  qed
  have Cs: "sources_via ?st' = sources_via st" "edge_pointer ?st' = edge_pointer st" "queue ?st' = queue st" unfolding res by (simp_all add: settle_simps)
  have Os: "inv_outside ?st'" unfolding res
    using settle_inv_outside[OF i] I by (simp add: inv_init_def inv_outside_def)
  show ?thesis unfolding inv_init_def
  proof (intro conjI allI impI)
    fix v assume v: "v < n"
    show "if v < Suc i then inv_settled_order 1 ?st' v \<and> inv_distance ?st' v \<and> inv_stack ?st' v
       else settled_order ?st' v = [] \<and> (\<forall>z. \<not> settled ?st' v z) \<and> stack ?st' v = [] \<and> (\<forall>z. distance ?st' v z = None)"
    proof (cases "v = i")
      case True then show ?thesis using invL invDS invH by simp
    next
      case False
      note re = others[OF False]
      have "settled_order ?st' v = settled_order st v" "settled ?st' v = settled st v" "stack ?st' v = stack st v" "distance ?st' v = distance st v"
        using re by (auto simp: same_row_def)
      then show ?thesis using I v False same_row_inv[OF re] by (auto simp: inv_init_def less_Suc_eq)
    qed
  qed (use I Cs Os in \<open>auto simp: inv_init_def\<close>)
qed

lemma init_inv: "inv_round 1 (fold init_source [0..<n] initial_state)"
proof -
  have "inv_init i (fold init_source [0..<i] initial_state)" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0 then show ?case using inv_init_0 by simp
  next
    case (Suc i) then show ?case using init_source_inv by simp
  qed
  then have I: "inv_init n (fold init_source [0..<n] initial_state)" by simp
  have L1: "x = v" if "v < n" "x \<in> set (settled_order (fold init_source [0..<n] initial_state) v)" for v x
    using I that inv_settled_order_one by (auto simp: inv_init_def)
  show ?thesis using I L1
    by (auto simp: inv_init_def inv_round_def inv_sources_via_def inv_edge_pointer_def dest: inv_settled_order_settled)
qed

subsection \<open>Correctness of the final state\<close>

theorem final_correct:
  assumes I: "inv_round k st" and k: "k \<ge> n" and v: "v < n"
  shows "set (settled_order st v) = reachable_set v" "distance st v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent st v z = tree_parent v z"
proof -
  have L: "inv_settled_order k st v" and DS: "inv_distance st v" using I v by (auto simp: inv_round_def)
  have "card (reachable_set v) \<le> k" using card_reachable_set_le[OF v] k by simp
  then have len: "length (settled_order st v) = card (reachable_set v)" using L by (simp add: inv_settled_order_def)
  have sub: "set (settled_order st v) \<subseteq> reachable_set v" using L by (simp add: inv_settled_order_def)
  show eq: "set (settled_order st v) = reachable_set v"
    using card_subset_eq[OF finite_reachable_set sub] len inv_settled_order_card[OF L] by simp
  show "distance st v z = \<delta> v z"
  proof (cases "reachable v z")
    case True then show ?thesis using DS eq by (auto simp: inv_distance_def)
  next
    case False
    then have "z \<notin> set (settled_order st v)" using eq by simp
    moreover have "relax_min (settled_order st v) v z = None"
      using False sub reachable_edge by (fastforce simp: relax_min_None_iff)
    moreover have "\<delta> v z = None" using False by (simp add: delta_None_iff)
    ultimately show ?thesis using DS by (simp add: inv_distance_def)
  qed
  show "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent st v z = tree_parent v z" using DS eq by (auto simp: inv_distance_def)
qed


section \<open>Potentials for the Amortized Running Time\<close>

text \<open>Lemma 9 of the paper (each pair \<open>(u,e)\<close> triggers at most one scan of
  \<open>C[x,u]\<close>) is captured without ghost state: \<open>available st u (x,t)\<close> holds while the
  pair \<open>(u,(x,t))\<close> may still trigger a scan; it only ever becomes false.\<close>
definition available :: "'w prr_state \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "available st u xt \<longleftrightarrow> (let x = fst xt; t = snd xt; k = (the (\<delta> u x) \<oplus> edge_dist_pair x t, t) in
     \<not> settled st u t \<and> reachable u x \<and>
     (t \<notin> set (stack st u) \<or> k < (stack_key st u t, t) \<or>
       ((stack_key st u t, t) = k \<and> u \<in> set (queue st) \<and> stack st u \<noteq> [] \<and> hd (stack st u) = t)))"

definition Phi_scan :: "'w prr_state \<Rightarrow> nat" where
  "Phi_scan st = (\<Sum>u<n. \<Sum>e<m. if available st u (es!e) then Suc (length (sources_via st (fst (es!e)) u)) else 0)"

definition Phi_settle :: "'w prr_state \<Rightarrow> nat" where
  "Phi_settle st = (\<Sum>s<n. \<Sum>x<n. if settled st s x then 0 else Suc (out_degree x))"

definition Phi_stack :: "'w prr_state \<Rightarrow> nat" where
  "Phi_stack st = (\<Sum>s<n. length (stack st s))"

definition Phi_pointer :: "'w prr_state \<Rightarrow> nat" where
  "Phi_pointer st = (\<Sum>e<m. n - edge_pointer st e)"

subsection \<open>Auxiliary facts\<close>

lemma sum_length_filter_fst:
  "set xs \<subseteq> {..<n} \<times> UNIV \<Longrightarrow> (\<Sum>x<n. length (filter (\<lambda>e. fst e = x) xs)) = length xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have an: "fst a < n" using Cons.prems by (cases a) auto
  have "(\<Sum>x<n. length (filter (\<lambda>e. fst e = x) (a # xs)))
      = (\<Sum>x<n. (if fst a = x then 1 else 0) + length (filter (\<lambda>e. fst e = x) xs))"
    by (rule sum.cong) auto
  also have "\<dots> = (\<Sum>x<n. if fst a = x then 1 else 0) + (\<Sum>x<n. length (filter (\<lambda>e. fst e = x) xs))"
    by (simp add: sum.distrib)
  also have "(\<Sum>x<n. if fst a = x then 1 else 0) = (1::nat)" using an by (simp add: sum.delta)
  finally show ?case using Cons by simp
qed

lemma sum_out_degree: "(\<Sum>x<n. out_degree x) = m"
proof -
  have "set es \<subseteq> {..<n} \<times> UNIV" using E_sub by auto
  then show ?thesis unfolding out_neighbors_def by (simp add: sum_length_filter_fst)
qed

lemma count_source_out_degree: "(\<Sum>e<m. if fst (es!e) = x then 1 else 0) = out_degree x"
proof -
  have "(\<Sum>e<m. if fst (es!e) = x then 1 else 0) = card {e \<in> {..<m}. fst (es!e) = x}"
    by (simp add: sum.If_cases lessThan_def Collect_conj_eq)
  also have "\<dots> = length (filter (\<lambda>e. fst e = x) es)"
    by (simp add: length_filter_conv_card lessThan_def Collect_conj_eq[symmetric])
  finally show ?thesis by (simp add: out_neighbors_def)
qed

lemma sum_lessThan_point:
  fixes f g :: "nat \<Rightarrow> nat"
  assumes "i < N" "\<And>j. j < N \<Longrightarrow> j \<noteq> i \<Longrightarrow> f j \<le> g j" "f i + c \<le> g i"
  shows "(\<Sum>j<N. f j) + c \<le> (\<Sum>j<N. g j)"
proof -
  have "(\<Sum>j<N. f j) = f i + (\<Sum>j\<in>{..<N}-{i}. f j)" using assms(1) by (simp add: sum.remove)
  moreover have "(\<Sum>j<N. g j) = g i + (\<Sum>j\<in>{..<N}-{i}. g j)" using assms(1) by (simp add: sum.remove)
  moreover have "(\<Sum>j\<in>{..<N}-{i}. f j) \<le> (\<Sum>j\<in>{..<N}-{i}. g j)" using assms(2) by (intro sum_mono) auto
  ultimately show ?thesis using assms(3) by simp
qed

lemma sum_lessThan_point_eq:
  fixes f g :: "nat \<Rightarrow> nat"
  assumes "i < N" "\<And>j. j < N \<Longrightarrow> j \<noteq> i \<Longrightarrow> f j = g j" "f i + c = g i"
  shows "(\<Sum>j<N. f j) + c = (\<Sum>j<N. g j)"
proof -
  have "(\<Sum>j<N. f j) = f i + (\<Sum>j\<in>{..<N}-{i}. f j)" using assms(1) by (simp add: sum.remove)
  moreover have "(\<Sum>j<N. g j) = g i + (\<Sum>j\<in>{..<N}-{i}. g j)" using assms(1) by (simp add: sum.remove)
  moreover have "(\<Sum>j\<in>{..<N}-{i}. f j) = (\<Sum>j\<in>{..<N}-{i}. g j)" using assms(2) by (intro sum.cong) auto
  ultimately show ?thesis using assms(3) by simp
qed

lemma hd_key_le:
  assumes "inv_stack st s" "y \<in> set (stack st s)"
  shows "(stack_key st s (hd (stack st s)), hd (stack st s)) \<le> (stack_key st s y, y)"
proof -
  obtain h hs where hh: "stack st s = h # hs" using assms(2) by (cases "stack st s") auto
  then show ?thesis using assms by (auto simp: inv_stack_def less_imp_le)
qed

subsection \<open>Offer\<close>

lemma available_offer:
  assumes H: "inv_stack st s" and A: "available (offer s t st) u xt"
  shows "available st u xt"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using A by simp
next
  case (push d)
  obtain x t' where xt: "xt = (x,t')" by (cases xt)
  show ?thesis
  proof (cases "u = s")
    case False
    then show ?thesis using A push(4) by (auto simp: available_def xt Let_def split: if_splits)
  next
    case [simp]: True
    show ?thesis
    proof (cases "t' = t")
      case [simp]: True
      have key_le: "(the (\<delta> s x) \<oplus> edge_dist_pair x t, t) \<le> (d,t)" and base: "\<not> settled st s t" "reachable s x"
        using A push(4) by (auto simp: available_def xt Let_def)
      show ?thesis
      proof (cases "t \<in> set (stack st s)")
        case False then show ?thesis using base by (simp add: available_def xt Let_def)
      next
        case tin: True
        have "(d,t) < (stack_key st s (hd (stack st s)), hd (stack st s))"
          using push(3) tin by (cases "stack st s") (auto simp: top_key_def)
        also have "\<dots> \<le> (stack_key st s t, t)" using hd_key_le[OF H tin] .
        finally show ?thesis using key_le base by (simp add: available_def xt Let_def) (meson le_less_trans less_trans)
      qed
    next
      case False
      then show ?thesis using A push(4) by (auto simp: available_def xt Let_def)
    qed
  qed
qed

lemma Phi_scan_mono:
  assumes "\<And>u xt. u < n \<Longrightarrow> available st' u xt \<Longrightarrow> available st u xt" "sources_via st' = sources_via st"
  shows "Phi_scan st' \<le> Phi_scan st"
  unfolding Phi_scan_def using assms by (intro sum_mono) auto

lemma Phi_scan_offer: "inv_stack st s \<Longrightarrow> Phi_scan (offer s t st) \<le> Phi_scan st"
  by (rule Phi_scan_mono) (auto intro: available_offer)

lemma Phi_stack_offer: "s < n \<Longrightarrow> Phi_stack (offer s t st) \<le> Suc (Phi_stack st)"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis by simp
next
  case (push d)
  assume sn: "s < n"
  have "(\<Sum>j<n. length (stack (offer s t st) j)) + 0 \<le> (\<Sum>j<n. (if j = s then Suc (length (stack st j)) else length (stack st j)))"
    by (rule sum_lessThan_point[OF sn]) (use push(4) in \<open>auto simp: length_removeAll_less_eq\<close>)
  also have "\<dots> = Suc (\<Sum>j<n. length (stack st j))"
    using sn by (simp add: sum.distrib[symmetric] if_distrib sum.If_cases Int_absorb1)
      (metis Diff_eq finite_lessThan lessThan_iff sum.remove)
  finally show ?thesis by (simp add: Phi_stack_def)
qed

lemma offer_Phi_other[simp]:
  "Phi_settle (offer s t st) = Phi_settle st" "Phi_pointer (offer s t st) = Phi_pointer st"
  by (simp_all add: Phi_settle_def Phi_pointer_def)

lemma fold_offer_Phi:
  assumes "\<And>y. y < n \<Longrightarrow> inv_stack st y" "t < n" "set ss \<subseteq> {..<n}"
  shows "Phi_scan (fold (\<lambda>s. offer s t) ss st) \<le> Phi_scan st"
    "Phi_stack (fold (\<lambda>s. offer s t) ss st) \<le> Phi_stack st + length ss"
    "Phi_settle (fold (\<lambda>s. offer s t) ss st) = Phi_settle st"
    "Phi_pointer (fold (\<lambda>s. offer s t) ss st) = Phi_pointer st"
  using assms
proof (induction ss arbitrary: st)
  case Nil
  { case 1 then show ?case by simp }
  { case 2 then show ?case by simp }
  { case 3 then show ?case by simp }
  { case 4 then show ?case by simp }
next
  case (Cons a ss)
  { case 1
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_stack (offer a t st) y" using 1 offer_inv_stack by blast
    have "Phi_scan (offer a t st) \<le> Phi_scan st" using Phi_scan_offer 1 by auto
    then show ?case using Cons.IH(1)[OF Ha] 1 by (auto intro: order_trans) }
  { case 2
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_stack (offer a t st) y" using 2 offer_inv_stack by blast
    have "Phi_stack (offer a t st) \<le> Suc (Phi_stack st)" using Phi_stack_offer 2 by auto
    then show ?case using Cons.IH(2)[OF Ha] 2 by auto }
  { case 3
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_stack (offer a t st) y" using 3 offer_inv_stack by blast
    then show ?case using Cons.IH(3)[OF Ha] 3 by simp }
  { case 4
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_stack (offer a t st) y" using 4 offer_inv_stack by blast
    then show ?case using Cons.IH(4)[OF Ha] 4 by simp }
qed

subsection \<open>Initial Report\<close>

lemma initial_report_edge_Phi:
  assumes I: "inv_report k j st" and j: "j < m"
  defines "p0 \<equiv> edge_pointer st j" and "p \<equiv> skip_settled st (fst (es!j)) (snd (es!j)) (edge_pointer st j)"
  shows "Phi_pointer (initial_report_edge j st) + (p - p0) = Phi_pointer st"
    "Phi_scan (initial_report_edge j st) \<le> Phi_scan st"
    "Phi_stack (initial_report_edge j st) \<le> Suc (Phi_stack st)"
    "Phi_settle (initial_report_edge j st) = Phi_settle st"
    "p0 \<le> p" "p \<le> n"
proof -
  define s where "s = fst (es!j)"
  define u where "u = snd (es!j)"
  have sn: "s < n" and un: "u < n" using es_nth_V[OF j] by (auto simp: s_def u_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_settled_order k st y" and Hall: "\<And>y. y < n \<Longrightarrow> inv_stack st y"
    using I by (auto simp: inv_report_def)
  have P0: "p0 \<le> length (settled_order st u)" using I j by (auto simp: inv_report_def inv_edge_pointer_def p0_def u_def)
  note SK = skip_settled_props[OF P0, of s, folded p0_def]
  have pp: "p = skip_settled st s u p0" by (simp add: p_def p0_def s_def u_def)
  have lenu: "length (settled_order st u) \<le> n"
  proof -
    have "length (settled_order st u) = card (set (settled_order st u))" using inv_settled_order_card[OF Lall[OF un]] by simp
    also have "\<dots> \<le> card {..<n}"
      by (rule card_mono) (use L_V[OF Lall[OF un] un] in auto)
    finally show ?thesis by simp
  qed
  show "p0 \<le> p" "p \<le> n" using SK(1,2) lenu pp by auto
  define st1 where "st1 = st\<lparr>edge_pointer := (edge_pointer st)(j := p)\<rparr>"
  have res: "initial_report_edge j st = (if p < length (settled_order st u) then offer s (settled_order st u ! p) st1
      else if stack st u \<noteq> [] then offer s (hd (stack st u)) st1 else st1)"
    by (simp add: initial_report_edge_def Let_def s_def u_def p_def st1_def)
  have ptr: "edge_pointer (initial_report_edge j st) = (edge_pointer st)(j := p)" unfolding res by (simp add: st1_def)
  show "Phi_pointer (initial_report_edge j st) + (p - p0) = Phi_pointer st"
    unfolding Phi_pointer_def ptr
    by (rule sum_lessThan_point_eq[OF j]) (use SK(1,2) lenu pp p0_def in auto)
  have H1: "inv_stack st1 s" using Hall[OF sn] by (simp add: st1_def inv_stack_def)
  have sc1: "Phi_scan st1 = Phi_scan st"
    by (simp add: st1_def Phi_scan_def available_def cong: if_cong)
  show "Phi_scan (initial_report_edge j st) \<le> Phi_scan st"
    unfolding res using Phi_scan_offer[OF H1] sc1 by auto
  have h1: "Phi_stack st1 = Phi_stack st" by (simp add: st1_def Phi_stack_def)
  show "Phi_stack (initial_report_edge j st) \<le> Suc (Phi_stack st)"
    unfolding res using Phi_stack_offer[OF sn, of _ st1] h1 by auto
  show "Phi_settle (initial_report_edge j st) = Phi_settle st"
    unfolding res by (simp add: st1_def Phi_settle_def)
qed

subsection \<open>Additional Report\<close>

lemma additional_report_step_Phi:
  assumes I: "inv_report k m st" and Q: "queue st \<noteq> []"
  defines "u \<equiv> hd (queue st)"
  defines "x \<equiv> parent st u (hd (stack st u))"
  shows "Phi_scan (additional_report_step st) + Suc (length (sources_via st x u)) \<le> Phi_scan st"
    "Phi_stack (additional_report_step st) \<le> Phi_stack st + length (sources_via st x u)"
    "Phi_settle (additional_report_step st) = Phi_settle st" "Phi_pointer (additional_report_step st) = Phi_pointer st"
    "set (sources_via st x u) \<subseteq> {..<n}"
proof -
  define t where "t = hd (stack st u)"
  define st1 where "st1 = st\<lparr>queue := tl (queue st)\<rparr>"
  have res: "additional_report_step st = fold (\<lambda>s. offer s t) (sources_via st x u) st1"
    by (simp add: additional_report_step_def Let_def u_def st1_def t_def x_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_settled_order k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_distance st y"
    and Hall: "\<And>y. y < n \<Longrightarrow> inv_stack st y" and IQ: "inv_queue st" and IC: "inv_sources_via st"
    using I by (auto simp: inv_report_def)
  have Qd: "queue st = u # tl (queue st)" "distinct (queue st)" using Q IQ by (auto simp: u_def inv_queue_def)
  have un: "u < n" "stack st u \<noteq> []" "distance st u t = Some (stack_key st u t)"
    using IQ Qd(1) list.set_intros(1)[of u "tl (queue st)"] by (auto simp: inv_queue_def t_def)
  have tn: "t < n" using H_V[OF Hall[OF un(1)]] un(2) by (simp add: t_def)
  have unsettled_t: "\<not> settled st u t" using Hall[OF un(1)] un(2) by (simp add: inv_stack_def t_def)
  have tL: "t \<notin> set (settled_order st u)" using unsettled_t inv_settled_order_settled[OF Lall[OF un(1)]] by simp
  have Dt: "distance st u t = map_option fst (relax_min (settled_order st u) u t)" "relax_min (settled_order st u) u t \<noteq> None \<longrightarrow> parent st u t = snd (the (relax_min (settled_order st u) u t))"
    using DSall[OF un(1)] tL by (auto simp: inv_distance_def)
  obtain d0 x0 where r: "relax_min (settled_order st u) u t = Some (d0,x0)" using Dt(1) un(3) by (cases "relax_min (settled_order st u) u t") auto
  have xx: "x = x0" using Dt(2) r by (simp add: x_def t_def)
  note RS = relax_min_SomeD[OF r]
  have rx: "reachable u x" using RS(1) Lall[OF un(1)] xx by (auto simp: inv_settled_order_def)
  have kk: "stack_key st u t = the (\<delta> u x) \<oplus> edge_dist_pair x t" using un(3) Dt(1) r RS(3) xx by simp
  obtain e0 where e0: "e0 < m" "es!e0 = (x,t)" using RS(2) xx by (auto simp: in_set_conv_nth)
  have av: "available st u (es!e0)" using e0 unsettled_t rx kk Qd(1) un(2) list.set_intros(1)[of u "tl (queue st)"]
    by (simp add: available_def t_def)
  have st1s[simp]: "sources_via st1 = sources_via st" "stack st1 = stack st" "stack_key st1 = stack_key st" "settled st1 = settled st"
    "queue st1 = tl (queue st)" by (simp_all add: st1_def)
  have nav: "\<not> available st1 u (es!e0)"
  proof -
    have "u \<notin> set (tl (queue st))" using Qd by (metis distinct.simps(2))
    moreover have "t \<in> set (stack st u)" using un(2) by (simp add: t_def)
    ultimately show ?thesis using e0 kk by (auto simp: available_def)
  qed
  have av1: "available st1 u' xt \<Longrightarrow> available st u' xt" for u' xt
    using Qd(1) by (auto simp: available_def Let_def dest: list.set_sel(2)) (metis list.set_intros(2))
  have "Phi_scan st1 + Suc (length (sources_via st x u)) \<le> Phi_scan st"
    unfolding Phi_scan_def
  proof (rule sum_lessThan_point[OF un(1)])
    fix j assume "j < n" "j \<noteq> u"
    show "(\<Sum>e<m. if available st1 j (es!e) then Suc (length (sources_via st1 (fst (es!e)) j)) else 0)
       \<le> (\<Sum>e<m. if available st j (es!e) then Suc (length (sources_via st (fst (es!e)) j)) else 0)"
      using av1 by (intro sum_mono) auto
  next
    show "(\<Sum>e<m. if available st1 u (es!e) then Suc (length (sources_via st1 (fst (es!e)) u)) else 0)
        + Suc (length (sources_via st x u))
       \<le> (\<Sum>e<m. if available st u (es!e) then Suc (length (sources_via st (fst (es!e)) u)) else 0)"
      by (rule sum_lessThan_point[OF e0(1)]) (use av1 av nav e0 in auto)
  qed
  moreover have H1: "\<And>y. y < n \<Longrightarrow> inv_stack st1 y" using Hall by (simp add: inv_stack_def st1_def)
  show Csub: "set (sources_via st x u) \<subseteq> {..<n}" using IC by (auto simp: inv_sources_via_def)
  note FO = fold_offer_Phi[OF H1 tn Csub]
  ultimately show "Phi_scan (additional_report_step st) + Suc (length (sources_via st x u)) \<le> Phi_scan st"
    unfolding res by (meson add_le_mono1 order_trans)
  have "Phi_stack st1 = Phi_stack st" by (simp add: Phi_stack_def)
  then show "Phi_stack (additional_report_step st) \<le> Phi_stack st + length (sources_via st x u)" unfolding res using FO(2) by simp
  show "Phi_settle (additional_report_step st) = Phi_settle st" "Phi_pointer (additional_report_step st) = Phi_pointer st"
    unfolding res using FO(3,4) by (simp_all add: st1_def Phi_settle_def Phi_pointer_def)
qed

subsection \<open>Settle\<close>

lemma in_dropWhile: "\<not> P t \<Longrightarrow> t \<in> set xs \<Longrightarrow> t \<in> set (dropWhile P xs)"
  by (induction xs) auto

lemma available_settle:
  assumes "queue st = []" "available (settle v x st) u xt"
  shows "available st u xt"
  using assms
  by (cases "u = v") (auto simp: available_def Let_def settle_simps intro: in_dropWhile split: if_splits)

lemma Phi_settle_settle:
  assumes "v < n" "x < n" "\<not> settled st v x"
  shows "Phi_settle (settle v x st) + Suc (out_degree x) = Phi_settle st"
  unfolding Phi_settle_def settle_simps
proof (rule sum_lessThan_point_eq[OF assms(1)])
  show "(\<Sum>y<n. if update2 (settled st) v x True v y then 0 else Suc (out_degree y)) + Suc (out_degree x)
      = (\<Sum>y<n. if settled st v y then 0 else Suc (out_degree y))"
    by (rule sum_lessThan_point_eq[OF assms(2)]) (use assms(3) in auto)
qed auto

lemma Phi_stack_settle:
  assumes "v < n"
  shows "Phi_stack (settle v x st) + (length (stack st v) - length (stack (settle v x st) v)) = Phi_stack st"
    "length (stack (settle v x st) v) \<le> length (stack st v)"
proof -
  show le: "length (stack (settle v x st) v) \<le> length (stack st v)"
    by (simp add: settle_simps length_dropWhile_le)
  show "Phi_stack (settle v x st) + (length (stack st v) - length (stack (settle v x st) v)) = Phi_stack st"
    unfolding Phi_stack_def
    by (rule sum_lessThan_point_eq[OF assms]) (use le in \<open>auto simp: settle_simps\<close>)
qed

lemma Phi_pointer_settle[simp]: "Phi_pointer (settle v x st) = Phi_pointer st"
  by (simp add: Phi_pointer_def settle_simps)

lemma Phi_scan_settle:
  assumes Q: "queue st = []"
  shows "Phi_scan (settle v x st) \<le> Phi_scan st + out_degree x"
proof -
  let ?u0 = "first_hop st v x"
  let ?C' = "sources_via (settle v x st)"
  have Cle: "length (?C' y u) \<le> length (sources_via st y u) + (if u = ?u0 \<and> y = x then 1 else 0)" for y u
    by (simp add: settle_simps)
  let ?f = "\<lambda>st u e. if available st u (es!e) then Suc (length (sources_via st (fst (es!e)) u)) else 0"
  have pt: "?f (settle v x st) u e \<le> ?f st u e + (if u = ?u0 \<and> fst (es!e) = x then 1 else 0)" for u e
    using available_settle[OF Q, of v x u "es!e"] Cle[of "fst (es!e)" u] by auto
  have "Phi_scan (settle v x st) \<le> (\<Sum>u<n. \<Sum>e<m. ?f st u e + (if u = ?u0 \<and> fst (es!e) = x then 1 else 0))"
    unfolding Phi_scan_def by (intro sum_mono) (rule pt)
  also have "\<dots> = Phi_scan st + (\<Sum>u<n. \<Sum>e<m. if u = ?u0 \<and> fst (es!e) = x then 1 else 0)"
    by (simp add: Phi_scan_def sum.distrib)
  also have "(\<Sum>u<n. \<Sum>e<m. if u = ?u0 \<and> fst (es!e) = x then (1::nat) else 0)
      = (\<Sum>u<n. if u = ?u0 then out_degree x else 0)"
    by (rule sum.cong) (auto simp: count_source_out_degree[symmetric] intro: sum.cong)
  also have "\<dots> \<le> out_degree x" by (simp add: sum.delta)
  finally show ?thesis by simp
qed

subsection \<open>Bounds\<close>

lemma Phi_settle_le: "Phi_settle st \<le> n * (n + m)"
proof -
  have "Phi_settle st \<le> (\<Sum>s<n. \<Sum>x<n. Suc (out_degree x))"
    unfolding Phi_settle_def by (intro sum_mono) auto
  also have "\<dots> = n * (n + m)" by (simp add: sum_Suc sum_out_degree)
  finally show ?thesis .
qed

lemma Phi_pointer_le: "Phi_pointer st \<le> m * n"
proof -
  have "Phi_pointer st \<le> (\<Sum>e<m. n)" unfolding Phi_pointer_def by (intro sum_mono) auto
  then show ?thesis by simp
qed

lemma Phi_stack_le: "(\<And>s. s < n \<Longrightarrow> inv_stack st s) \<Longrightarrow> Phi_stack st \<le> n * n"
proof -
  assume H: "\<And>s. s < n \<Longrightarrow> inv_stack st s"
  have "length (stack st s) \<le> n" if "s < n" for s
  proof -
    have "length (stack st s) = card (set (stack st s))" using H[OF that] by (simp add: inv_stack_def distinct_card)
    also have "\<dots> \<le> card {..<n}" by (rule card_mono) (use H[OF that] in \<open>auto simp: inv_stack_def\<close>)
    finally show ?thesis by simp
  qed
  then have "Phi_stack st \<le> (\<Sum>s<n. n)" unfolding Phi_stack_def by (intro sum_mono) auto
  then show ?thesis by simp
qed

lemma Phi_scan_le_empty: "(\<And>x u. sources_via st x u = []) \<Longrightarrow> Phi_scan st \<le> n * m"
proof -
  assume "\<And>x u. sources_via st x u = []"
  then have "Phi_scan st \<le> (\<Sum>u<n. \<Sum>e<m. 1)" unfolding Phi_scan_def by (intro sum_mono) auto
  then show ?thesis by simp
qed

lemma init_C_empty: "sources_via (fold init_source [0..<i] initial_state) x u = []"
proof (induction i)
  case 0 then show ?case by (simp add: initial_state_def)
next
  case (Suc i) then show ?case by (simp add: init_source_def settle_simps)
qed

end

end
