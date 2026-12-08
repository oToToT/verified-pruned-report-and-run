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
  \<^item> \<open>sD s t = None\<close> encodes \<open>D[s,t] = \<infinity>\<close>.
  \<^item> \<open>sH s\<close> is the deletable stack \<open>H[s]\<close> as a list of vertices, top first;
    \<open>sK s t\<close> is the distance pair recorded with \<open>t\<close> when it was pushed.
  \<^item> \<open>sQ\<close> is the stack \<open>Q\<close>, top first.
  \<^item> \<open>sC x u\<close> is \<open>C[x,u]\<close>; new elements are added at the front (the paper
    appends; the scan order of \<open>C[x,u]\<close> is irrelevant for the algorithm).
\<close>

record 'w prr_st =
  sD :: "nat \<Rightarrow> nat \<Rightarrow> 'w dp option"
  sP :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  sS :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  sset :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  sL :: "nat \<Rightarrow> nat list"
  sH :: "nat \<Rightarrow> nat list"
  sK :: "nat \<Rightarrow> nat \<Rightarrow> 'w dp"
  sC :: "nat \<Rightarrow> nat \<Rightarrow> nat list"
  sptr :: "nat \<Rightarrow> nat"
  sQ :: "nat list"

definition upd2 :: "('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" where
  "upd2 f a b c = f(a := (f a)(b := c))"

lemma upd2_apply[simp]: "upd2 f a b c a' b' = (if a' = a \<and> b' = b then c else f a' b')"
  by (auto simp: upd2_def)

lemma upd2_other[simp]: "a' \<noteq> a \<Longrightarrow> upd2 f a b c a' = f a'"
  by (auto simp: upd2_def)

text \<open>Keys with \<open>None\<close> as \<open>\<infinity>\<close>.\<close>
definition keylt :: "('w::weight dp \<times> nat) option \<Rightarrow> ('w dp \<times> nat) option \<Rightarrow> bool" where
  "keylt a b = (case a of None \<Rightarrow> False | Some a \<Rightarrow> (case b of None \<Rightarrow> True | Some b \<Rightarrow> a < b))"

lemma keylt_simps[simp]:
  "keylt None c = False" "keylt (Some a) None = True" "keylt (Some a) (Some b) = (a < b)"
  by (auto simp: keylt_def)

locale prr_algo = prr_graph n "set es" w
  for n :: nat and es :: "(nat \<times> nat) list" and w :: "nat \<Rightarrow> nat \<Rightarrow> 'w::weight" +
  assumes es_distinct: "distinct es"
begin

notation delta (\<open>\<delta>\<close>)
notation kappa (\<open>\<kappa>\<close>)

abbreviation "m \<equiv> length es"

definition out :: "nat \<Rightarrow> nat list" where
  "out x = map snd (filter (\<lambda>e. fst e = x) es)"

abbreviation "deg x \<equiv> length (out x)"

lemma in_out_iff: "t \<in> set (out x) \<longleftrightarrow> (x,t) \<in> set es"
  by (force simp: out_def)

lemma es_nth_E: "e < m \<Longrightarrow> es ! e \<in> set es" by simp

subsection \<open>Elementary steps\<close>

text \<open>\<open>Relax(s,x,t)\<close> with tie-breaking on the predecessor id (Algorithm 3).\<close>
definition relax :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "relax s x t st = (if sset st s t then st else
     (let d = the (sD st s x) \<oplus> edp x t in
      if sD st s t = None \<or> (d, x) < (the (sD st s t), sP st s t) then
        st\<lparr>sD := upd2 (sD st) s t (Some d), sP := upd2 (sP st) s t x,
           sS := upd2 (sS st) s t (if s = x then t else sS st s x)\<rparr>
      else st))"

text \<open>\<open>Settle(s,x)\<close>: mark, append to \<open>L[s]\<close> and \<open>C[x,S[s,x]]\<close>, relax all
  outgoing edges, then pop settled entries from the top of \<open>H[s]\<close>.\<close>
definition settle_mark :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "settle_mark s x st = st\<lparr>sset := upd2 (sset st) s x True, sL := (sL st)(s := sL st s @ [x]),
     sC := (if s \<noteq> x then upd2 (sC st) x (sS st s x) (s # sC st x (sS st s x)) else sC st)\<rparr>"

definition relax_all :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "relax_all s x st = fold (relax s x) (out x) st"

definition pop_settled :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "pop_settled s st = st\<lparr>sH := (sH st)(s := dropWhile (sset st s) (sH st s))\<rparr>"

definition settle :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "settle s x st = pop_settled s (relax_all s x (settle_mark s x st))"

definition topkey :: "'w prr_st \<Rightarrow> nat \<Rightarrow> ('w dp \<times> nat) option" where
  "topkey st s = (case sH st s of [] \<Rightarrow> None | v # _ \<Rightarrow> Some (sK st s v, v))"

text \<open>\<open>Offer[Q](s,t)\<close> with the deletable stack (Algorithm 3).\<close>
definition offer :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "offer s t st = (if sset st s t then st else
     (case sD st s t of None \<Rightarrow> st | Some d \<Rightarrow>
        if keylt (Some (d,t)) (topkey st s) then
          st\<lparr>sH := (sH st)(s := t # removeAll t (sH st s)), sK := upd2 (sK st) s t d,
             sQ := (if s \<in> set (sQ st) then sQ st else s # sQ st)\<rparr>
        else st))"

text \<open>Initial Report for edge number \<open>e\<close>: advance the pointer past vertices
  already settled from the source, then offer the next vertex of \<open>L[u]\<close>, or
  the top of \<open>H[u]\<close>.\<close>
definition skip :: "'w prr_st \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "skip st s u p = (LEAST j. p \<le> j \<and> (length (sL st u) \<le> j \<or> \<not> sset st s (sL st u ! j)))"

definition ireport_edge :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "ireport_edge e st = (let s = fst (es!e); u = snd (es!e);
     p = skip st s u (sptr st e);
     st1 = st\<lparr>sptr := (sptr st)(e := p)\<rparr> in
     if p < length (sL st u) then offer s (sL st u ! p) st1
     else if sH st u \<noteq> [] then offer s (hd (sH st u)) st1 else st1)"

text \<open>One iteration of Additional Report.\<close>
definition pop_step :: "'w prr_st \<Rightarrow> 'w prr_st" where
  "pop_step st = (let u = hd (sQ st); st1 = st\<lparr>sQ := tl (sQ st)\<rparr>;
     t = hd (sH st u); x = sP st u t in
     fold (\<lambda>s. offer s t) (sC st x u) st1)"

text \<open>Run phase.\<close>
definition run_src :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "run_src s st = (if sH st s \<noteq> [] then settle s (hd (sH st s)) st else st)"

text \<open>Initialization.\<close>
definition init_st :: "'w prr_st" where
  "init_st = \<lparr>sD = (\<lambda>_ _. None), sP = (\<lambda>_ _. 0), sS = (\<lambda>_ _. 0), sset = (\<lambda>_ _. False),
     sL = (\<lambda>_. []), sH = (\<lambda>_. []), sK = (\<lambda>_ _. (0,0)), sC = (\<lambda>_ _. []),
     sptr = (\<lambda>_. 0), sQ = []\<rparr>"

definition init_src :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> 'w prr_st" where
  "init_src s st = settle s s (st\<lparr>sD := upd2 (sD st) s s (Some (0,0))\<rparr>)"

subsection \<open>Frame lemmas\<close>

lemma relax_frame[simp]:
  "sset (relax s x t st) = sset st" "sL (relax s x t st) = sL st" "sH (relax s x t st) = sH st"
  "sK (relax s x t st) = sK st" "sC (relax s x t st) = sC st" "sptr (relax s x t st) = sptr st"
  "sQ (relax s x t st) = sQ st"
  by (auto simp: relax_def Let_def)

lemma relax_other:
  "s' \<noteq> s \<Longrightarrow> sD (relax s x t st) s' = sD st s'"
  "s' \<noteq> s \<Longrightarrow> sP (relax s x t st) s' = sP st s'"
  "s' \<noteq> s \<Longrightarrow> sS (relax s x t st) s' = sS st s'"
  by (auto simp: relax_def Let_def)

lemma fold_relax_frame[simp]:
  "sset (fold (relax s x) ts st) = sset st" "sL (fold (relax s x) ts st) = sL st"
  "sH (fold (relax s x) ts st) = sH st" "sK (fold (relax s x) ts st) = sK st"
  "sC (fold (relax s x) ts st) = sC st" "sptr (fold (relax s x) ts st) = sptr st"
  "sQ (fold (relax s x) ts st) = sQ st"
  by (induction ts arbitrary: st; simp)+

lemma relax_all_frame[simp]:
  "sset (relax_all s x st) = sset st" "sL (relax_all s x st) = sL st" "sH (relax_all s x st) = sH st"
  "sK (relax_all s x st) = sK st" "sC (relax_all s x st) = sC st"
  "sptr (relax_all s x st) = sptr st" "sQ (relax_all s x st) = sQ st"
  by (simp_all add: relax_all_def)

lemma fold_relax_other:
  "s' \<noteq> s \<Longrightarrow> sD (fold (relax s x) ts st) s' = sD st s'"
  "s' \<noteq> s \<Longrightarrow> sP (fold (relax s x) ts st) s' = sP st s'"
  "s' \<noteq> s \<Longrightarrow> sS (fold (relax s x) ts st) s' = sS st s'"
  by (induction ts arbitrary: st; simp add: relax_other)+

lemma relax_all_other:
  "s' \<noteq> s \<Longrightarrow> sD (relax_all s x st) s' = sD st s'"
  "s' \<noteq> s \<Longrightarrow> sP (relax_all s x st) s' = sP st s'"
  "s' \<noteq> s \<Longrightarrow> sS (relax_all s x st) s' = sS st s'"
  unfolding relax_all_def by (simp_all add: fold_relax_other)

lemma settle_mark_frame[simp]:
  "sD (settle_mark s x st) = sD st" "sP (settle_mark s x st) = sP st"
  "sS (settle_mark s x st) = sS st" "sH (settle_mark s x st) = sH st"
  "sK (settle_mark s x st) = sK st" "sptr (settle_mark s x st) = sptr st"
  "sQ (settle_mark s x st) = sQ st"
  by (auto simp: settle_mark_def)

lemma pop_settled_frame[simp]:
  "sD (pop_settled s st) = sD st" "sP (pop_settled s st) = sP st"
  "sS (pop_settled s st) = sS st" "sset (pop_settled s st) = sset st"
  "sL (pop_settled s st) = sL st" "sK (pop_settled s st) = sK st"
  "sC (pop_settled s st) = sC st" "sptr (pop_settled s st) = sptr st"
  "sQ (pop_settled s st) = sQ st"
  by (auto simp: pop_settled_def)

lemma offer_frame[simp]:
  "sD (offer s t st) = sD st" "sP (offer s t st) = sP st" "sS (offer s t st) = sS st"
  "sset (offer s t st) = sset st" "sL (offer s t st) = sL st" "sC (offer s t st) = sC st"
  "sptr (offer s t st) = sptr st"
  by (auto simp: offer_def split: option.splits)

lemma fold_offer_frame[simp]:
  "sD (fold (\<lambda>s. offer s t) ss st) = sD st" "sP (fold (\<lambda>s. offer s t) ss st) = sP st"
  "sS (fold (\<lambda>s. offer s t) ss st) = sS st" "sset (fold (\<lambda>s. offer s t) ss st) = sset st"
  "sL (fold (\<lambda>s. offer s t) ss st) = sL st" "sC (fold (\<lambda>s. offer s t) ss st) = sC st"
  "sptr (fold (\<lambda>s. offer s t) ss st) = sptr st"
  by (induction ss arbitrary: st; simp)+

lemma ireport_edge_frame[simp]:
  "sD (ireport_edge e st) = sD st" "sP (ireport_edge e st) = sP st" "sS (ireport_edge e st) = sS st"
  "sset (ireport_edge e st) = sset st" "sL (ireport_edge e st) = sL st" "sC (ireport_edge e st) = sC st"
  by (auto simp: ireport_edge_def Let_def)

lemma pop_step_frame[simp]:
  "sD (pop_step st) = sD st" "sP (pop_step st) = sP st" "sS (pop_step st) = sS st"
  "sset (pop_step st) = sset st" "sL (pop_step st) = sL st" "sC (pop_step st) = sC st"
  "sptr (pop_step st) = sptr st"
  by (auto simp: pop_step_def Let_def)


subsection \<open>Invariants\<close>

definition reachset :: "nat \<Rightarrow> nat set" where "reachset v = {z. reachable v z}"

lemma in_reachset[simp]: "z \<in> reachset v \<longleftrightarrow> reachable v z" by (simp add: reachset_def)

lemma reachset_sub: "v < n \<Longrightarrow> reachset v \<subseteq> {..<n}"
  using reachable_V by (auto simp: reachset_def)

lemma finite_reachset[simp, intro!]: "finite (reachset v)"
  by (rule finite_subset[of _ "insert v {..<n}"]) (auto simp: reachset_def dest: reachable_V)

lemma card_reachset_le: "v < n \<Longrightarrow> card (reachset v) \<le> n"
  using card_mono[OF _ reachset_sub] by fastforce

lemma card_reachset_pos: "card (reachset v) > 0"
  using finite_reachset[of v] reachable_refl[of v]
  by (metis card_gt_0_iff empty_iff in_reachset)

definition unset' :: "(nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat set" where
  "unset' S v = {z. reachable v z \<and> \<not> S v z}"
abbreviation "unset st \<equiv> unset' (sset st)"

lemma finite_unset[simp, intro!]: "finite (unset' S v)"
  by (rule finite_subset[OF _ finite_reachset[of v]]) (auto simp: unset'_def)

definition tgt' :: "(nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat" where
  "tgt' S v = snd (Min (\<kappa> v ` unset' S v))"
abbreviation "tgt st \<equiv> tgt' (sset st)"

lemma tgt_props:
  assumes "unset' S v \<noteq> {}"
  shows "tgt' S v \<in> unset' S v" "\<And>z. z \<in> unset' S v \<Longrightarrow> \<kappa> v (tgt' S v) \<le> \<kappa> v z"
proof -
  have "Min (\<kappa> v ` unset' S v) \<in> \<kappa> v ` unset' S v" using assms by (intro Min_in) auto
  then obtain z0 where z0: "z0 \<in> unset' S v" "Min (\<kappa> v ` unset' S v) = \<kappa> v z0" by auto
  then have T: "tgt' S v = z0" by (simp add: tgt'_def kappa_def)
  then show "tgt' S v \<in> unset' S v" using z0 by simp
  fix z assume "z \<in> unset' S v"
  then show "\<kappa> v (tgt' S v) \<le> \<kappa> v z" using T z0(2)
    by (metis Min_le finite_imageI finite_unset imageI)
qed

lemma tgt_unique:
  assumes "t \<in> unset' S v" "\<And>z. z \<in> unset' S v \<Longrightarrow> \<kappa> v t \<le> \<kappa> v z"
  shows "tgt' S v = t"
proof -
  have ne: "unset' S v \<noteq> {}" using assms by auto
  have "\<kappa> v (tgt' S v) = \<kappa> v t"
    using tgt_props[OF ne] assms by (meson antisym)
  then show ?thesis by (rule kappa_inj)
qed

text \<open>Candidates for the tentative distance of \<open>z\<close> from \<open>v\<close>: relaxations of
  edges \<open>(x,z)\<close> out of settled vertices \<open>x\<close>, compared together with the
  predecessor id (the tie-breaking rule of \<open>Relax\<close>).\<close>
definition rcands :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('w dp \<times> nat) set" where
  "rcands Lv v z = {(the (\<delta> v x) \<oplus> edp x z, x) | x. x \<in> set Lv \<and> (x,z) \<in> set es}"

definition rmin :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('w dp \<times> nat) option" where
  "rmin Lv v z = (if rcands Lv v z = {} then None else Some (Min (rcands Lv v z)))"

lemma finite_rcands[simp, intro!]: "finite (rcands Lv v z)"
proof -
  have "rcands Lv v z = (\<lambda>x. (the (\<delta> v x) \<oplus> edp x z, x)) ` {x \<in> set Lv. (x,z) \<in> set es}"
    by (auto simp: rcands_def)
  then show ?thesis by simp
qed

lemma rmin_SomeD:
  assumes "rmin Lv v z = Some (d,x)"
  shows "x \<in> set Lv" "(x,z) \<in> set es" "d = the (\<delta> v x) \<oplus> edp x z"
    "\<And>y. y \<in> set Lv \<Longrightarrow> (y,z) \<in> set es \<Longrightarrow> (d,x) \<le> (the (\<delta> v y) \<oplus> edp y z, y)"
proof -
  have ne: "rcands Lv v z \<noteq> {}" and M: "Min (rcands Lv v z) = (d,x)"
    using assms by (auto simp: rmin_def split: if_splits)
  have "(d,x) \<in> rcands Lv v z" using Min_in[OF finite_rcands ne] M by simp
  then show "x \<in> set Lv" "(x,z) \<in> set es" "d = the (\<delta> v x) \<oplus> edp x z"
    by (auto simp: rcands_def)
  fix y assume "y \<in> set Lv" "(y,z) \<in> set es"
  then have "(the (\<delta> v y) \<oplus> edp y z, y) \<in> rcands Lv v z" by (auto simp: rcands_def)
  then show "(d,x) \<le> (the (\<delta> v y) \<oplus> edp y z, y)" using M Min_le[OF finite_rcands] by metis
qed

lemma rmin_None_iff: "rmin Lv v z = None \<longleftrightarrow> (\<forall>x\<in>set Lv. (x,z) \<notin> set es)"
  by (auto simp: rmin_def rcands_def)

text \<open>Any tentative value is an upper bound of the true distance, with the
  selected predecessor as tie-breaker.\<close>
lemma rmin_lower:
  assumes "set Lv \<subseteq> reachset v" "rmin Lv v z = Some (d,x)"
  shows "reachable v z" "(the (\<delta> v z), pred v z) \<le> (d,x) \<or> z = v" "the (\<delta> v z) \<le> d"
    "the (\<delta> v z) < d \<or> (the (\<delta> v z) = d \<and> pred v z \<le> x \<and> z \<noteq> v)"
proof -
  note R = rmin_SomeD[OF assms(2)]
  have rx: "reachable v x" using R(1) assms(1) by auto
  then obtain a where a: "\<delta> v x = Some a" using reachable_delta by blast
  show rz: "reachable v z" using reachable_edge[OF rx R(2)] .
  from delta_edge[OF a R(2)] obtain c where c: "\<delta> v z = Some c" "c \<le> a \<oplus> edp x z" by blast
  have dd: "d = a \<oplus> edp x z" using R(3) a by simp
  show "the (\<delta> v z) \<le> d" using c dd by simp
  show 4: "the (\<delta> v z) < d \<or> (the (\<delta> v z) = d \<and> pred v z \<le> x \<and> z \<noteq> v)"
  proof (cases "c = d")
    case True
    then have cand: "cand v z x" unfolding cand_def using R(2) a c dd by auto
    then show ?thesis using True c pred_le[OF cand] cand_ne_src[OF cand] by simp
  next
    case False then show ?thesis using c dd by auto
  qed
  then show "(the (\<delta> v z), pred v z) \<le> (d,x) \<or> z = v"
    by (auto simp: key_le_iff)
qed

subsubsection \<open>The invariant at the start of each round\<close>

definition inv_L :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_L k st v \<longleftrightarrow> distinct (sL st v) \<and> sorted_wrt (\<lambda>a b. \<kappa> v a < \<kappa> v b) (sL st v)
    \<and> set (sL st v) \<subseteq> reachset v \<and> length (sL st v) = min k (card (reachset v))
    \<and> (\<forall>y\<in>set (sL st v). \<forall>z. reachable v z \<and> \<kappa> v z < \<kappa> v y \<longrightarrow> z \<in> set (sL st v))
    \<and> (\<forall>z. sset st v z \<longleftrightarrow> z \<in> set (sL st v))"

definition inv_DS :: "'w prr_st \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_DS st v \<longleftrightarrow>
    (\<forall>z\<in>set (sL st v). sD st v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> sP st v z = pred v z \<and> sS st v z = succ v z))
  \<and> (\<forall>z. z \<notin> set (sL st v) \<longrightarrow> sD st v z = map_option fst (rmin (sL st v) v z)
        \<and> (rmin (sL st v) v z \<noteq> None \<longrightarrow> sP st v z = snd (the (rmin (sL st v) v z))
              \<and> sS st v z = (if sP st v z = v then z else succ v (sP st v z))))"

definition inv_H :: "'w prr_st \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_H st v \<longleftrightarrow> distinct (sH st v)
    \<and> sorted_wrt (\<lambda>a b. (sK st v a, a) < (sK st v b, b)) (sH st v)
    \<and> (\<forall>z\<in>set (sH st v). z < n \<and> (\<not> sset st v z \<longrightarrow> sD st v z \<noteq> None \<and> the (sD st v z) \<le> sK st v z))
    \<and> (sH st v \<noteq> [] \<longrightarrow> \<not> sset st v (hd (sH st v)))"

definition inv_C :: "'w prr_st \<Rightarrow> bool" where
  "inv_C st \<longleftrightarrow> (\<forall>x u. distinct (sC st x u)
     \<and> set (sC st x u) = {s. s < n \<and> s \<noteq> x \<and> x \<in> set (sL st s) \<and> succ s x = u})"

definition inv_ptr :: "'w prr_st \<Rightarrow> bool" where
  "inv_ptr st \<longleftrightarrow> (\<forall>e<m. sptr st e \<le> length (sL st (snd (es!e)))
     \<and> (\<forall>j<sptr st e. sset st (fst (es!e)) (sL st (snd (es!e)) ! j)))"

definition inv_out :: "'w prr_st \<Rightarrow> bool" where
  "inv_out st \<longleftrightarrow> (\<forall>v\<ge>n. sL st v = [] \<and> sH st v = [] \<and> (\<forall>z. \<not> sset st v z))"

definition inv_round :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> bool" where
  "inv_round k st \<longleftrightarrow> (\<forall>v<n. inv_L k st v \<and> inv_DS st v \<and> inv_H st v)
     \<and> inv_C st \<and> inv_ptr st \<and> inv_out st \<and> sQ st = []"

subsubsection \<open>Consequences of the row invariants\<close>

lemma inv_L_sset: "inv_L k st v \<Longrightarrow> sset st v z \<longleftrightarrow> z \<in> set (sL st v)"
  by (simp add: inv_L_def)

lemma inv_L_unset: "inv_L k st v \<Longrightarrow> z \<in> unset st v \<longleftrightarrow> reachable v z \<and> z \<notin> set (sL st v)"
  by (simp add: inv_L_def unset'_def)

lemma inv_L_self:
  assumes "inv_L k st v" "k \<ge> 1"
  shows "v \<in> set (sL st v)"
proof -
  have "length (sL st v) \<ge> 1" using assms card_reachset_pos[of v] by (simp add: inv_L_def)
  then obtain y where y: "y \<in> set (sL st v)" by (cases "sL st v") auto
  show ?thesis
  proof (cases "y = v")
    case True then show ?thesis using y by simp
  next
    case False
    have "reachable v y" using y assms(1) by (auto simp: inv_L_def)
    then obtain d where d: "\<delta> v y = Some d" using reachable_delta by blast
    have "(0,0) < d" using delta_pos[OF d False] .
    then have "\<kappa> v v < \<kappa> v y" using d by (simp add: kappa_def key_less_iff)
    then show ?thesis using assms(1) y by (auto simp: inv_L_def)
  qed
qed

lemma inv_L_one:
  assumes "inv_L (Suc 0) st v" "x \<in> set (sL st v)"
  shows "x = v"
proof -
  have v: "v \<in> set (sL st v)" using inv_L_self[OF assms(1)] by simp
  have "length (sL st v) \<le> 1" using assms(1) by (simp add: inv_L_def)
  then show ?thesis using v assms(2) by (cases "sL st v") auto
qed

lemma inv_L_card:
  assumes "inv_L k st v"
  shows "card (set (sL st v)) = length (sL st v)"
  using assms by (simp add: inv_L_def distinct_card)

lemma inv_L_full_iff:
  assumes "inv_L k st v"
  shows "unset st v = {} \<longleftrightarrow> set (sL st v) = reachset v"
  using assms by (auto simp: inv_L_def unset'_def)

lemma inv_L_len_k:
  assumes "inv_L k st v" "unset st v \<noteq> {}"
  shows "length (sL st v) = k"
proof -
  have sub: "set (sL st v) \<subset> reachset v" using assms inv_L_full_iff[OF assms(1)]
    by (auto simp: inv_L_def)
  have "length (sL st v) < card (reachset v)"
    using psubset_card_mono[OF finite_reachset sub] inv_L_card[OF assms(1)] by simp
  then show ?thesis using assms(1) by (simp add: inv_L_def)
qed

text \<open>Lemma 3 (prefix property): along the selected path to the target
  of \<open>v\<close>, every vertex that has not settled the target has exactly the same
  settled set and the same target.\<close>
lemma path_prop:
  assumes L: "\<And>y. y < n \<Longrightarrow> inv_L k st y" and k: "k \<ge> 1"
    and v: "v < n" "unset st v \<noteq> {}" and t: "t = tgt st v"
    and z: "z < n" "onp v t z" "t \<notin> set (sL st z)"
  shows "set (sL st z) = set (sL st v)" "unset st z \<noteq> {}" "tgt st z = t"
proof -
  note Lv = L[OF v(1)] and Lz = L[OF z(1)]
  note T = tgt_props[OF v(2), folded t]
  have tz: "reachable z t" using onp_reachable_mid[OF z(2)] .
  have tun_z: "t \<in> unset st z" using tz z(3) inv_L_unset[OF Lz] by simp
  have key: "reachable v y \<and> \<kappa> v y < \<kappa> v t" if "reachable z y" "\<kappa> z y < \<kappa> z t" for y
    using kappa_onp[OF z(2) that] .
  have sub: "set (sL st z) \<subseteq> set (sL st v)"
  proof
    fix y assume y: "y \<in> set (sL st z)"
    have ry: "reachable z y" using y Lz by (auto simp: inv_L_def)
    have "y \<noteq> t" using y z(3) by auto
    then have ne: "\<kappa> z y \<noteq> \<kappa> z t" by (auto dest: kappa_inj)
    have "\<not> \<kappa> z t < \<kappa> z y" using Lz y tz z(3) by (auto simp: inv_L_def)
    then have "\<kappa> z y < \<kappa> z t" using ne by auto
    from key[OF ry this] have "reachable v y" "\<kappa> v y < \<kappa> v t" by auto
    then show "y \<in> set (sL st v)" using T(2)[of y] inv_L_unset[OF Lv] by (auto simp: not_le[symmetric])
  qed
  have "length (sL st z) = k" using inv_L_len_k[OF Lz] tun_z by blast
  moreover have "length (sL st v) = k" using inv_L_len_k[OF Lv v(2)] .
  ultimately have "card (set (sL st z)) = card (set (sL st v))"
    using inv_L_card[OF Lz] inv_L_card[OF Lv] by simp
  then show eq: "set (sL st z) = set (sL st v)" using sub by (simp add: card_subset_eq)
  show "unset st z \<noteq> {}" using tun_z by blast
  show "tgt st z = t"
  proof (rule tgt_unique[OF tun_z])
    fix y assume y: "y \<in> unset st z"
    have ry: "reachable z y" "y \<notin> set (sL st z)" using y inv_L_unset[OF Lz] by auto
    show "\<kappa> z t \<le> \<kappa> z y"
    proof (rule ccontr)
      assume "\<not> \<kappa> z t \<le> \<kappa> z y"
      then have "\<kappa> z y < \<kappa> z t" by simp
      from key[OF ry(1) this] have "reachable v y" "\<kappa> v y < \<kappa> v t" by auto
      moreover have "y \<in> unset st v" using \<open>reachable v y\<close> ry(2) eq inv_L_unset[OF Lv] by simp
      ultimately show False using T(2)[of y] by simp
    qed
  qed
qed

text \<open>At the target, the tentative distance pair and predecessor are exact.\<close>
lemma tgt_exact:
  assumes L: "inv_L k st v" and k: "k \<ge> 1" and DS: "inv_DS st v"
    and v: "unset st v \<noteq> {}" and t: "t = tgt st v"
  shows "t \<noteq> v" "rmin (sL st v) v t = Some (the (\<delta> v t), pred v t)"
    "sD st v t = \<delta> v t" "sP st v t = pred v t" "reachable v t" "t \<notin> set (sL st v)"
proof -
  note T = tgt_props[OF v, folded t]
  have tn: "reachable v t" "t \<notin> set (sL st v)" using T(1) inv_L_unset[OF L] by auto
  then show "reachable v t" "t \<notin> set (sL st v)" by auto
  show tv: "t \<noteq> v" using tn inv_L_self[OF L k] by auto
  let ?p = "pred v t"
  have C: "cand v t ?p" using pred_cand[OF tn(1) tv] .
  from C obtain a where a: "(?p,t) \<in> set es" "\<delta> v ?p = Some a" "\<delta> v t = Some (a \<oplus> edp ?p t)"
    by (rule candD)
  have "the (\<delta> v ?p) < the (\<delta> v t)" using cand_less[OF C] .
  then have kl: "\<kappa> v ?p < \<kappa> v t" by (simp add: kappa_def key_less_iff)
  have rp: "reachable v ?p" using cand_reachable[OF C] by simp
  have pin: "?p \<in> set (sL st v)"
  proof (rule ccontr)
    assume "?p \<notin> set (sL st v)"
    then have "?p \<in> unset st v" using rp inv_L_unset[OF L] by simp
    then show False using T(2)[of ?p] kl by simp
  qed
  have mem: "(the (\<delta> v t), ?p) \<in> rcands (sL st v) v t"
    using pin a unfolding rcands_def by auto
  then have ne: "rcands (sL st v) v t \<noteq> {}" by auto
  obtain d x where dx: "rmin (sL st v) v t = Some (d,x)"
    using ne by (cases "Min (rcands (sL st v) v t)") (auto simp: rmin_def)
  have "(d,x) \<le> (the (\<delta> v t), ?p)"
    using rmin_SomeD(4)[OF dx pin a(1)] a by simp
  moreover have "the (\<delta> v t) < d \<or> (the (\<delta> v t) = d \<and> ?p \<le> x \<and> t \<noteq> v)"
    using rmin_lower(4)[OF _ dx] L by (auto simp: inv_L_def)
  ultimately have "(d,x) = (the (\<delta> v t), ?p)"
    by (auto simp: key_le_iff)
  then show R: "rmin (sL st v) v t = Some (the (\<delta> v t), pred v t)" using dx by simp
  show "sD st v t = \<delta> v t" using DS tn R a by (auto simp: inv_DS_def)
  show "sP st v t = pred v t" using DS tn R by (auto simp: inv_DS_def)
qed

text \<open>Lemma 2 (lower bound): the top of a stack is an unsettled reachable vertex
  whose recorded key is at least its true key.\<close>
lemma top_lower:
  assumes L: "inv_L k st v" and DS: "inv_DS st v" and H: "inv_H st v" and ne: "sH st v \<noteq> []"
  shows "hd (sH st v) \<in> unset st v" "\<kappa> v (hd (sH st v)) \<le> (sK st v (hd (sH st v)), hd (sH st v))"
    "unset st v \<noteq> {}" "\<kappa> v (tgt st v) \<le> (sK st v (hd (sH st v)), hd (sH st v))"
proof -
  let ?h = "hd (sH st v)"
  have hin: "?h \<in> set (sH st v)" using ne by simp
  have un: "\<not> sset st v ?h" using H ne by (simp add: inv_H_def)
  then have hL: "?h \<notin> set (sL st v)" using inv_L_sset[OF L] by simp
  have D: "sD st v ?h \<noteq> None" "the (sD st v ?h) \<le> sK st v ?h"
    using H hin un by (auto simp: inv_H_def)
  have Deq: "sD st v ?h = map_option fst (rmin (sL st v) v ?h)" using DS hL by (simp add: inv_DS_def)
  obtain d x where dx: "rmin (sL st v) v ?h = Some (d,x)" using D(1) Deq by (cases "rmin (sL st v) v ?h") auto
  have sub: "set (sL st v) \<subseteq> reachset v" using L by (simp add: inv_L_def)
  have r: "reachable v ?h" using rmin_lower(1)[OF sub dx] .
  show U: "?h \<in> unset st v" using r un by (simp add: unset'_def)
  have "the (\<delta> v ?h) \<le> d" using rmin_lower(3)[OF sub dx] .
  also have "d \<le> sK st v ?h" using D(2) Deq dx by simp
  finally show K: "\<kappa> v ?h \<le> (sK st v ?h, ?h)" by (simp add: kappa_def key_le_iff le_less)
  show "unset st v \<noteq> {}" using U by blast
  have UN: "unset st v \<noteq> {}" using U by blast
  show "\<kappa> v (tgt st v) \<le> (sK st v ?h, ?h)" using order_trans[OF tgt_props(2)[OF UN U] K] .
qed


subsection \<open>The Report phase\<close>

definition inv_Q :: "'w prr_st \<Rightarrow> bool" where
  "inv_Q st \<longleftrightarrow> distinct (sQ st) \<and> (\<forall>u\<in>set (sQ st). u < n \<and> sH st u \<noteq> []
     \<and> sD st u (hd (sH st u)) = Some (sK st u (hd (sH st u))))"

text \<open>\<open>v\<close> is \<^emph>\<open>good\<close> when the top of \<open>H[v]\<close> is at most \<open>\<kappa>*_v\<close>.\<close>
definition good :: "'w prr_st \<Rightarrow> nat \<Rightarrow> bool" where
  "good st v \<longleftrightarrow> (case topkey st v of None \<Rightarrow> False | Some k \<Rightarrow> k \<le> \<kappa> v (tgt st v))"

text \<open>The obligation of source \<open>v\<close> once its edge \<open>(v,u)\<close>, \<open>u = succ v t\<close>, has been
  processed by Initial Report (this replaces the backward induction along
  \<open>\<pi>(s,t)\<close> in the proofs of Lemmas 4 and 7).\<close>
definition oblig :: "'w prr_st \<Rightarrow> nat \<Rightarrow> bool" where
  "oblig st v \<longleftrightarrow> (let t = tgt st v; u = succ v t in
     (t \<in> set (sL st u) \<longrightarrow> good st v)
     \<and> (t \<notin> set (sL st u) \<longrightarrow> good st v \<or> \<not> good st u \<or> u \<in> set (sQ st)))"

definition inv_IR :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> bool" where
  "inv_IR j st \<longleftrightarrow> (\<forall>e<j. \<forall>v<n. unset st v \<noteq> {} \<longrightarrow> es!e = (v, succ v (tgt st v)) \<longrightarrow> oblig st v)"

definition inv_rep :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_st \<Rightarrow> bool" where
  "inv_rep k j st \<longleftrightarrow> (\<forall>v<n. inv_L k st v \<and> inv_DS st v \<and> inv_H st v)
     \<and> inv_C st \<and> inv_ptr st \<and> inv_out st \<and> inv_Q st \<and> inv_IR j st"

lemma inv_round_rep: "inv_round k st \<Longrightarrow> inv_rep k 0 st"
  by (simp add: inv_round_def inv_rep_def inv_Q_def inv_IR_def)

subsubsection \<open>Comparing stack tops\<close>

text \<open>\<open>kle a b\<close>: \<open>a \<le> b\<close> on keys with \<open>None\<close> as \<open>\<infinity>\<close>.\<close>
definition kle :: "('w dp \<times> nat) option \<Rightarrow> ('w dp \<times> nat) option \<Rightarrow> bool" where
  "kle a b = (case b of None \<Rightarrow> True | Some b \<Rightarrow> (case a of None \<Rightarrow> False | Some a \<Rightarrow> a \<le> b))"

lemma kle_refl[simp]: "kle a a" by (cases a) (auto simp: kle_def)
lemma kle_trans: "kle a b \<Longrightarrow> kle b c \<Longrightarrow> kle a c"
  by (auto simp: kle_def split: option.splits)
lemma kle_None[simp]: "kle a None" "kle None b \<longleftrightarrow> b = None"
  by (auto simp: kle_def split: option.splits)
lemma kle_Some_Some[simp]: "kle (Some a) (Some b) \<longleftrightarrow> a \<le> b" by (simp add: kle_def)

lemma good_iff: "good st v \<longleftrightarrow> kle (topkey st v) (Some (\<kappa> v (tgt st v)))"
  by (auto simp: good_def kle_def split: option.splits)

lemma topkey_None_iff: "topkey st v = None \<longleftrightarrow> sH st v = []"
  by (auto simp: topkey_def split: list.splits)

lemma topkey_Cons: "sH st v = h # hs \<Longrightarrow> topkey st v = Some (sK st v h, h)"
  by (simp add: topkey_def)

lemma topkey_hd: "sH st v \<noteq> [] \<Longrightarrow> topkey st v = Some (sK st v (hd (sH st v)), hd (sH st v))"
  by (cases "sH st v") (auto simp: topkey_def)

subsubsection \<open>Offer\<close>

lemma offer_cases:
  obtains (nop) "offer s t st = st"
  | (push) d where "\<not> sset st s t" "sD st s t = Some d" "keylt (Some (d,t)) (topkey st s)"
      "offer s t st = st\<lparr>sH := (sH st)(s := t # removeAll t (sH st s)), sK := upd2 (sK st) s t d,
             sQ := (if s \<in> set (sQ st) then sQ st else s # sQ st)\<rparr>"
proof (cases "\<not> sset st s t \<and> sD st s t \<noteq> None \<and> keylt (Some (the (sD st s t), t)) (topkey st s)")
  case True
  then obtain d where d: "sD st s t = Some d" by auto
  show thesis by (rule that(2)[of d]) (use True d in \<open>auto simp: offer_def\<close>)
next
  case False
  show thesis by (rule that(1)) (use False in \<open>auto simp: offer_def split: option.splits\<close>)
qed

lemma offer_inv_H:
  assumes H: "inv_H st v" and t: "t < n"
  shows "inv_H (offer s t st) v"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using H by simp
next
  case (push d)
  show ?thesis
  proof (cases "v = s")
    case False then show ?thesis using H push(4) by (simp add: inv_H_def)
  next
    case [simp]: True
    let ?H = "sH st s" and ?K = "sK st s" and ?K' = "(sK st s)(t := d)"
    have Hs: "distinct ?H" "sorted_wrt (\<lambda>a b. (?K a, a) < (?K b, b)) ?H"
      "\<forall>z\<in>set ?H. z < n \<and> (\<not> sset st s z \<longrightarrow> sD st s z \<noteq> None \<and> the (sD st s z) \<le> ?K z)"
      using H by (auto simp: inv_H_def)
    have below: "(d,t) < (?K y, y)" if yin: "y \<in> set ?H" for y
    proof -
      obtain h hs where hh: "?H = h # hs" using yin by (cases ?H) auto
      have "(d,t) < (?K h, h)" using push(3) hh by (simp add: topkey_def)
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
      by (auto simp: inv_H_def distinct_removeAll)
  qed
qed

lemma offer_inv_Q:
  assumes Q: "inv_Q st" and s: "s < n"
  shows "inv_Q (offer s t st)"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using Q by simp
next
  case (push d)
  show ?thesis using Q s push(2,4) by (auto simp: inv_Q_def)
qed

lemma offer_Q_mono: "set (sQ st) \<subseteq> set (sQ (offer s t st))"
  by (cases rule: offer_cases[of s t st]) auto

lemma offer_topkey_mono: "kle (topkey (offer s t st) v) (topkey st v)"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis by simp
next
  case (push d)
  then show ?thesis
    by (cases "topkey st s") (auto simp: topkey_def kle_def split: list.splits if_splits)
qed

lemma offer_topkey_changed:
  assumes ch: "topkey (offer s t st) v \<noteq> topkey st v"
  shows "v \<in> set (sQ (offer s t st))"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using ch by simp
next
  case (push d)
  show ?thesis
  proof (cases "v = s")
    case True then show ?thesis using push(4) by simp
  next
    case False
    then have "topkey (offer s t st) v = topkey st v" using push(4) by (simp add: topkey_def split: list.splits)
    then show ?thesis using ch by simp
  qed
qed

lemma offer_topkey_other: "u \<noteq> s \<Longrightarrow> topkey (offer s t st) u = topkey st u"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis by simp
next
  case (push d)
  assume "u \<noteq> s"
  then show ?thesis using push(4) by (simp add: topkey_def split: list.splits)
qed

lemma offer_topkey_le:
  assumes "\<not> sset st s t" "sD st s t = Some d"
  shows "kle (topkey (offer s t st) s) (Some (d,t))"
  using assms by (cases "topkey st s") (auto simp: offer_def topkey_def kle_def split: list.splits)

text \<open>A sequence of offers only lowers stack tops, only adds to \<open>Q\<close>, and every
  source whose top changed is in \<open>Q\<close> afterwards.\<close>
definition mono_step :: "'w prr_st \<Rightarrow> 'w prr_st \<Rightarrow> bool" where
  "mono_step st st' \<longleftrightarrow> sset st' = sset st \<and> sL st' = sL st \<and> sD st' = sD st \<and> sP st' = sP st
     \<and> sC st' = sC st
     \<and> (\<forall>v. kle (topkey st' v) (topkey st v)) \<and> set (sQ st) \<subseteq> set (sQ st')
     \<and> (\<forall>v. topkey st' v \<noteq> topkey st v \<longrightarrow> v \<in> set (sQ st'))"

lemma mono_step_refl[simp]: "mono_step st st"
  by (simp add: mono_step_def)

lemma mono_step_trans: "mono_step st1 st2 \<Longrightarrow> mono_step st2 st3 \<Longrightarrow> mono_step st1 st3"
  unfolding mono_step_def by (metis (no_types, lifting) kle_trans subset_trans subsetD)

lemma mono_step_offer: "mono_step st (offer s t st)"
  unfolding mono_step_def
  using offer_topkey_mono offer_Q_mono offer_topkey_changed by auto

lemma mono_step_fold_offer: "mono_step st (fold (\<lambda>s. offer s t) ss st)"
proof (induction ss arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  then show ?case using mono_step_trans[OF mono_step_offer[of st a t] Cons.IH[of "offer a t st"]] by simp
qed

lemma mono_step_ptr: "mono_step st (st\<lparr>sptr := p\<rparr>)"
  by (simp add: mono_step_def topkey_def split: list.splits)

lemma mono_step_tgt: "mono_step st st' \<Longrightarrow> tgt st' = tgt st \<and> unset st' = unset st"
  by (simp add: mono_step_def)

lemma mono_step_good: "mono_step st st' \<Longrightarrow> good st v \<Longrightarrow> good st' v"
  unfolding good_iff mono_step_def by (metis kle_trans)

lemma mono_step_oblig:
  assumes M: "mono_step st st'" and O: "oblig st v"
  shows "oblig st' v"
proof -
  have eq: "tgt st' = tgt st" "sL st' = sL st" using M by (auto simp: mono_step_def)
  have Q: "set (sQ st) \<subseteq> set (sQ st')" using M by (simp add: mono_step_def)
  have G: "good st z \<Longrightarrow> good st' z" for z using mono_step_good[OF M] .
  have NG: "\<not> good st z \<Longrightarrow> \<not> good st' z \<or> z \<in> set (sQ st')" for z
  proof -
    assume "\<not> good st z"
    then show ?thesis
    proof (cases "topkey st' z = topkey st z")
      case True then show ?thesis using \<open>\<not> good st z\<close> eq by (simp add: good_def split: option.splits)
    next
      case False then show ?thesis using M by (auto simp: mono_step_def)
    qed
  qed
  show ?thesis using O unfolding oblig_def Let_def eq
    using G NG Q by blast
qed

lemma mono_step_inv_IR: "mono_step st st' \<Longrightarrow> inv_IR j st \<Longrightarrow> inv_IR j st'"
  unfolding inv_IR_def using mono_step_tgt mono_step_oblig by metis

lemma fold_offer_good:
  assumes "v \<in> set ss" "\<not> sset st v t" "sD st v t = Some d"
  shows "kle (topkey (fold (\<lambda>s. offer s t) ss st) v) (Some (d,t))"
  using assms
proof (induction ss arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  show ?case
  proof (cases "a = v")
    case True
    have 1: "kle (topkey (offer v t st) v) (Some (d,t))" using offer_topkey_le Cons.prems by blast
    have "mono_step (offer v t st) (fold (\<lambda>s. offer s t) ss (offer v t st))"
      by (rule mono_step_fold_offer)
    then have "kle (topkey (fold (\<lambda>s. offer s t) ss (offer v t st)) v) (topkey (offer v t st) v)"
      by (simp add: mono_step_def)
    then show ?thesis using 1 True by (auto intro: kle_trans)
  next
    case False
    then have "v \<in> set ss" using Cons.prems by simp
    then show ?thesis using Cons.IH[of "offer a t st"] Cons.prems by simp
  qed
qed

lemma fold_offer_inv_H:
  assumes "inv_H st v" "t < n"
  shows "inv_H (fold (\<lambda>s. offer s t) ss st) v"
  using assms by (induction ss arbitrary: st) (auto intro: offer_inv_H)

lemma fold_offer_inv_Q:
  assumes "inv_Q st" "set ss \<subseteq> {..<n}"
  shows "inv_Q (fold (\<lambda>s. offer s t) ss st)"
  using assms by (induction ss arbitrary: st) (auto intro: offer_inv_Q)

subsubsection \<open>Facts about good sources\<close>

lemma good_hd:
  assumes L: "inv_L k st u" and DS: "inv_DS st u" and H: "inv_H st u" and G: "good st u"
  shows "sH st u \<noteq> []" "unset st u \<noteq> {}" "hd (sH st u) = tgt st u"
    "sK st u (hd (sH st u)) = the (\<delta> u (tgt st u))"
proof -
  show ne: "sH st u \<noteq> []" using G by (auto simp: good_def topkey_def)
  note TL = top_lower[OF L DS H ne]
  show "unset st u \<noteq> {}" by (fact TL(3))
  have "(sK st u (hd (sH st u)), hd (sH st u)) \<le> \<kappa> u (tgt st u)"
    using G topkey_hd[OF ne] by (simp add: good_def)
  then have eq: "(sK st u (hd (sH st u)), hd (sH st u)) = \<kappa> u (tgt st u)" using TL(4) by simp
  then show "hd (sH st u) = tgt st u" by (simp add: kappa_def)
  show "sK st u (hd (sH st u)) = the (\<delta> u (tgt st u))" using arg_cong[OF eq, of fst] by (simp add: kappa_def)
qed

lemma good_of_offer_tgt:
  assumes L: "inv_L k st v" "k \<ge> 1" and DS: "inv_DS st v" and ne: "unset st v \<noteq> {}"
    and M: "mono_step st st'" and K: "kle (topkey st' v) (Some (the (sD st v (tgt st v)), tgt st v))"
  shows "good st' v"
proof -
  have "sD st v (tgt st v) = \<delta> v (tgt st v)" using tgt_exact(3)[OF L DS ne HOL.refl] .
  then have "the (sD st v (tgt st v)) = the (\<delta> v (tgt st v))" by simp
  then show ?thesis using K mono_step_tgt[OF M] by (simp add: good_iff kappa_def)
qed

lemma good_of_offer_tgt':
  assumes L: "inv_L k st v" "k \<ge> 1" and DS: "inv_DS st v" and ne: "unset st v \<noteq> {}"
    and T: "tgt st' v = tgt st v" and K: "kle (topkey st' v) (Some (the (sD st v (tgt st v)), tgt st v))"
  shows "good st' v"
proof -
  have "sD st v (tgt st v) = \<delta> v (tgt st v)" using tgt_exact(3)[OF L DS ne HOL.refl] .
  then have "the (sD st v (tgt st v)) = the (\<delta> v (tgt st v))" by simp
  then show ?thesis using K T by (simp add: good_iff kappa_def)
qed

lemma skip_props:
  fixes s :: nat
  assumes "p0 \<le> length (sL st u)"
  defines "p \<equiv> skip st s u p0"
  shows "p0 \<le> p" "p \<le> length (sL st u)" "\<And>j. p0 \<le> j \<Longrightarrow> j < p \<Longrightarrow> sset st s (sL st u ! j)"
    "p < length (sL st u) \<Longrightarrow> \<not> sset st s (sL st u ! p)"
proof -
  let ?Pr = "\<lambda>j. p0 \<le> j \<and> (length (sL st u) \<le> j \<or> \<not> sset st s (sL st u ! j))"
  have ex: "?Pr (length (sL st u))" using assms(1) by simp
  have Pp: "?Pr p" unfolding p_def skip_def by (rule LeastI[of ?Pr, OF ex])
  then show "p0 \<le> p" "p < length (sL st u) \<Longrightarrow> \<not> sset st s (sL st u ! p)" by auto
  show "p \<le> length (sL st u)" unfolding p_def skip_def by (rule Least_le[of ?Pr, OF ex])
  fix j assume "p0 \<le> j" "j < p"
  then show "sset st s (sL st u ! j)"
    using not_less_Least[of j ?Pr] unfolding p_def skip_def by (auto simp: not_le)
qed

lemma skip_eq:
  assumes "p0 \<le> q" "q \<le> length (sL st u)" "\<And>j. p0 \<le> j \<Longrightarrow> j < q \<Longrightarrow> sset st s (sL st u ! j)"
    "q < length (sL st u) \<Longrightarrow> \<not> sset st s (sL st u ! q)"
  shows "skip st s u p0 = q"
  unfolding skip_def
proof (rule Least_equality)
  show "p0 \<le> q \<and> (length (sL st u) \<le> q \<or> \<not> sset st s (sL st u ! q))"
    using assms(1,2,4) by (cases "q < length (sL st u)") auto
next
  fix y assume y: "p0 \<le> y \<and> (length (sL st u) \<le> y \<or> \<not> sset st s (sL st u ! y))"
  show "q \<le> y"
  proof (rule ccontr)
    assume "\<not> q \<le> y"
    then have "y < q" by simp
    then have "sset st s (sL st u ! y)" "y < length (sL st u)" using assms(2,3) y by auto
    then show False using y by auto
  qed
qed

lemma es_nth_V: "e < m \<Longrightarrow> fst (es!e) < n \<and> snd (es!e) < n"
  using E_V[of "fst (es!e)" "snd (es!e)"] nth_mem[of e es] by auto

lemma L_V: "inv_L k st u \<Longrightarrow> u < n \<Longrightarrow> z \<in> set (sL st u) \<Longrightarrow> z < n"
  using reachset_sub by (auto simp: inv_L_def)

lemma H_V: "inv_H st u \<Longrightarrow> z \<in> set (sH st u) \<Longrightarrow> z < n"
  by (auto simp: inv_H_def)

text \<open>Initial Report for one edge preserves the invariant and discharges the
  obligation of the edge's source if it is the first edge of the selected path.\<close>
lemma ireport_edge_inv:
  assumes I: "inv_rep k j st" and j: "j < m" and k: "k \<ge> 1"
  shows "inv_rep k (Suc j) (ireport_edge j st)"
proof -
  define s where "s = fst (es!j)"
  define u where "u = snd (es!j)"
  have esj: "es!j = (s,u)" by (simp add: s_def u_def)
  have sn: "s < n" and un: "u < n" using es_nth_V[OF j] by (auto simp: s_def u_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_L k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_DS st y"
    and Hall: "\<And>y. y < n \<Longrightarrow> inv_H st y"
    using I by (auto simp: inv_rep_def)
  have P0: "sptr st j \<le> length (sL st u)" "\<And>i. i < sptr st j \<Longrightarrow> sset st s (sL st u ! i)"
    using I j by (auto simp: inv_rep_def inv_ptr_def s_def u_def)
  define p where "p = skip st s u (sptr st j)"
  note SK = skip_props[where s=s, OF P0(1), folded p_def]
  define st1 where "st1 = st\<lparr>sptr := (sptr st)(j := p)\<rparr>"
  have res: "ireport_edge j st = (if p < length (sL st u) then offer s (sL st u ! p) st1
      else if sH st u \<noteq> [] then offer s (hd (sH st u)) st1 else st1)"
    by (simp add: ireport_edge_def Let_def s_def u_def p_def st1_def)
  have M1: "mono_step st st1" unfolding st1_def by (rule mono_step_ptr)
  have M: "mono_step st (ireport_edge j st)"
    unfolding res by (auto intro: mono_step_trans[OF M1] mono_step_offer)
  have st1_simps[simp]: "sL st1 = sL st" "sset st1 = sset st" "sH st1 = sH st" "sQ st1 = sQ st"
    "sD st1 = sD st" "sK st1 = sK st"
    by (simp_all add: st1_def)
  \<comment> \<open>frozen and data structure invariants\<close>
  have tgtn: "sL st u ! p < n" if "p < length (sL st u)" using L_V[OF Lall[OF un] un] that by simp
  have hdn: "hd (sH st u) < n" if "sH st u \<noteq> []" using H_V[OF Hall[OF un]] that by simp
  have Hs: "inv_H (ireport_edge j st) y" if "y < n" for y
  proof -
    have "inv_H st1 y" using Hall[OF that] by (simp add: inv_H_def)
    then show ?thesis unfolding res using tgtn hdn by (auto intro: offer_inv_H)
  qed
  have Qs: "inv_Q (ireport_edge j st)"
  proof -
    have "inv_Q st1" using I by (simp add: inv_rep_def inv_Q_def)
    then show ?thesis unfolding res using sn by (auto intro: offer_inv_Q)
  qed
  have ptr_res: "sptr (ireport_edge j st) = (sptr st)(j := p)"
    unfolding res by (simp add: st1_def)
  have Ps: "inv_ptr (ireport_edge j st)"
  proof -
    have old: "\<forall>e<m. sptr st e \<le> length (sL st (snd (es!e)))
       \<and> (\<forall>i<sptr st e. sset st (fst (es!e)) (sL st (snd (es!e)) ! i))"
      using I by (simp add: inv_rep_def inv_ptr_def)
    have "sptr st j \<le> i \<Longrightarrow> i < p \<Longrightarrow> sset st s (sL st u ! i)" for i using SK(3) by simp
    then have "\<forall>i<p. sset st s (sL st u ! i)" using P0(2) by (metis not_le)
    then show ?thesis using old SK(2) M unfolding inv_ptr_def ptr_res
      by (auto simp: mono_step_def s_def u_def)
  qed
  \<comment> \<open>obligations\<close>
  have IRs: "inv_IR (Suc j) (ireport_edge j st)"
    unfolding inv_IR_def
  proof (intro allI impI)
    fix e v
    assume e: "e < Suc j" and v: "v < n" and ne': "unset (ireport_edge j st) v \<noteq> {}"
      and ee': "es!e = (v, succ v (tgt (ireport_edge j st) v))"
    have tg: "tgt (ireport_edge j st) = tgt st" "unset (ireport_edge j st) = unset st"
      using mono_step_tgt[OF M] by auto
    have ne: "unset st v \<noteq> {}" and ee: "es!e = (v, succ v (tgt st v))" using ne' ee' tg by auto
    show "oblig (ireport_edge j st) v"
    proof (cases "e < j")
      case True
      then have "oblig st v" using I v ne ee by (auto simp: inv_rep_def inv_IR_def)
      then show ?thesis using mono_step_oblig[OF M] by blast
    next
      case False
      then have [simp]: "e = j" using e by simp
      have [simp]: "s = v" and uu: "u = succ v (tgt st v)" using ee esj by auto
      define t where "t = tgt st v"
      note TE = tgt_exact[OF Lall[OF v] k DSall[OF v] ne t_def]
      have tv: "t \<noteq> v" "reachable v t" "t \<notin> set (sL st v)" using TE by auto
      note SP = succ_props[OF tv(2) tv(1)]
      have onp: "onp v t u" using SP(1) uu t_def by simp
      have uv: "u \<noteq> v" using SP(3) uu t_def by simp
      have Dt: "sD st v t = Some (the (\<delta> v t))" using TE(3) tv(2) reachable_delta by fastforce
      have unv: "\<not> sset st v t" using tv(3) inv_L_sset[OF Lall[OF v]] by simp
      have goal_from_offer: "good (offer v t st1) v"
      proof -
        have "kle (topkey (offer v t st1) v) (Some (the (sD st v t), t))"
          using offer_topkey_le[of st1 v t] unv Dt by simp
        moreover have "mono_step st (offer v t st1)" by (rule mono_step_trans[OF M1 mono_step_offer])
        ultimately show ?thesis using good_of_offer_tgt[OF Lall[OF v] k DSall[OF v] ne] t_def by simp
      qed
      show ?thesis
      proof (cases "t \<in> set (sL st u)")
        case True
        obtain i where i: "i < length (sL st u)" "sL st u ! i = t" using True by (auto simp: in_set_conv_nth)
        have before: "sset st v (sL st u ! i')" if "i' < i" for i'
        proof -
          have "\<kappa> u (sL st u ! i') < \<kappa> u (sL st u ! i)"
            using Lall[OF un] that i(1) by (auto simp: inv_L_def sorted_wrt_iff_nth_less)
          moreover have "reachable u (sL st u ! i')"
          proof -
            have "sL st u ! i' \<in> set (sL st u)" using that i(1) by simp
            then show ?thesis using Lall[OF un] by (auto simp: inv_L_def reachset_def)
          qed
          ultimately have "reachable v (sL st u ! i') \<and> \<kappa> v (sL st u ! i') < \<kappa> v t"
            using kappa_onp[OF onp] i(2) by auto
          then show ?thesis using tgt_props(2)[OF ne, of "sL st u ! i'"] t_def
            by (auto simp: unset'_def not_le[symmetric])
        qed
        have pi: "sptr st j \<le> i" using P0(2)[of i] i unv \<open>s = v\<close> by (metis not_le)
        have "p = i" unfolding p_def
          by (rule skip_eq) (use pi i before unv in auto)
        then have "ireport_edge j st = offer v t st1" using res i by simp
        then show ?thesis using goal_from_offer True uu t_def by (simp add: oblig_def Let_def tg)
      next
        case False
        note PP = path_prop[OF Lall k v ne t_def un onp False]
        have allset: "sset st v (sL st u ! i)" if "i < length (sL st u)" for i
          using that PP(1) inv_L_sset[OF Lall[OF v]] by (metis nth_mem)
        have "p = length (sL st u)" unfolding p_def
          by (rule skip_eq) (use P0(1) allset in auto)
        then have res': "ireport_edge j st = (if sH st u \<noteq> [] then offer v (hd (sH st u)) st1 else st1)"
          using res by simp
        have "good (ireport_edge j st) v \<or> \<not> good (ireport_edge j st) u"
        proof (cases "good st u")
          case True
          note GH = good_hd[OF Lall[OF un] DSall[OF un] Hall[OF un] True]
          have "hd (sH st u) = t" using GH(3) PP(3) by simp
          then show ?thesis using res' GH(1) goal_from_offer by simp
        next
          case False
          have "topkey (ireport_edge j st) u = topkey st1 u"
            unfolding res' using uv by (simp add: offer_topkey_other)
          also have "\<dots> = topkey st u" by (simp add: st1_def topkey_def split: list.splits)
          finally have "\<not> good (ireport_edge j st) u" using False tg by (simp add: good_iff)
          then show ?thesis by simp
        qed
        then show ?thesis using False uu t_def by (auto simp: oblig_def Let_def tg)
      qed
    qed
  qed
  have fr: "sL (ireport_edge j st) = sL st" "sset (ireport_edge j st) = sset st"
    "sD (ireport_edge j st) = sD st" "sP (ireport_edge j st) = sP st" "sS (ireport_edge j st) = sS st"
    "sC (ireport_edge j st) = sC st"
    by simp_all
  have Ls: "inv_L k (ireport_edge j st) y \<and> inv_DS (ireport_edge j st) y" if "y < n" for y
    using Lall[OF that] DSall[OF that] unfolding inv_L_def inv_DS_def fr by (rule conjI)
  have Os: "inv_out (ireport_edge j st)"
  proof -
    have "inv_out st" using I by (simp add: inv_rep_def)
    moreover have "sH (ireport_edge j st) y = sH st y" if "y \<ge> n" for y
      unfolding res using sn that by (auto simp: offer_def st1_def split: option.splits)
    ultimately show ?thesis by (simp add: inv_out_def)
  qed
  have Cs: "inv_C (ireport_edge j st)" using I by (simp add: inv_rep_def inv_C_def)
  show ?thesis using Ls Hs Cs Ps Os Qs IRs by (simp add: inv_rep_def)
qed

lemma fold_ireport_inv:
  assumes "inv_round k st" "k \<ge> 1"
  shows "inv_rep k m (fold ireport_edge [0..<m] st)"
proof -
  have "inv_rep k j (fold ireport_edge [0..<j] st)" if "j \<le> m" for j
    using that
  proof (induction j)
    case 0 then show ?case using inv_round_rep[OF assms(1)] by simp
  next
    case (Suc j) then show ?case using ireport_edge_inv assms(2) by simp
  qed
  then show ?thesis by simp
qed

text \<open>One iteration of Additional Report (with Lemma 7, correctness of pruning).\<close>
lemma pop_step_inv:
  assumes I: "inv_rep k m st" and Q: "sQ st \<noteq> []" and k: "k \<ge> 1"
  shows "inv_rep k m (pop_step st)"
proof -
  define u where "u = hd (sQ st)"
  define st1 where "st1 = st\<lparr>sQ := tl (sQ st)\<rparr>"
  define t where "t = hd (sH st u)"
  define x where "x = sP st u t"
  have res: "pop_step st = fold (\<lambda>s. offer s t) (sC st x u) st1"
    by (simp add: pop_step_def Let_def u_def st1_def t_def x_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_L k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_DS st y"
    and Hall: "\<And>y. y < n \<Longrightarrow> inv_H st y" and IQ: "inv_Q st" and IC: "inv_C st"
    using I by (auto simp: inv_rep_def)
  have Qd: "sQ st = u # tl (sQ st)" "distinct (sQ st)" using Q IQ by (auto simp: u_def inv_Q_def)
  have uQ: "u \<in> set (sQ st)" using Qd(1) by (metis list.set_intros(1))
  have un: "u < n" "sH st u \<noteq> []" using IQ uQ by (auto simp: inv_Q_def)
  have tn: "t < n" using H_V[OF Hall[OF un(1)]] un(2) by (simp add: t_def)
  have st1_simps[simp]: "sL st1 = sL st" "sset st1 = sset st" "sH st1 = sH st" "sQ st1 = tl (sQ st)"
    "sD st1 = sD st" "sK st1 = sK st" "sP st1 = sP st" "sS st1 = sS st" "sC st1 = sC st"
    "sptr st1 = sptr st"
    by (simp_all add: st1_def)
  have topk1: "topkey st1 = topkey st" by (simp add: topkey_def fun_eq_iff split: list.splits)
  have M2: "mono_step st1 (pop_step st)" unfolding res by (rule mono_step_fold_offer)
  have Csub: "set (sC st x u) \<subseteq> {..<n}" using IC by (auto simp: inv_C_def)
  have Hs: "inv_H (pop_step st) y" if "y < n" for y
  proof -
    have "inv_H st1 y" using Hall[OF that] by (simp add: inv_H_def)
    then show ?thesis unfolding res using tn by (rule fold_offer_inv_H)
  qed
  have Qs: "inv_Q (pop_step st)"
  proof -
    have tlsub: "set (tl (sQ st)) \<subseteq> set (sQ st)" by (cases "sQ st") auto
    have "inv_Q st1" using IQ Qd(2) tlsub by (auto simp: inv_Q_def distinct_tl)
    then show ?thesis unfolding res using Csub by (rule fold_offer_inv_Q)
  qed
  have tg: "tgt (pop_step st) = tgt st" "unset (pop_step st) = unset st" by simp_all
  have IRs: "inv_IR m (pop_step st)"
    unfolding inv_IR_def
  proof (intro allI impI)
    fix e v
    assume e: "e < m" and v: "v < n" and ne': "unset (pop_step st) v \<noteq> {}"
      and ee': "es!e = (v, succ v (tgt (pop_step st) v))"
    have ne: "unset st v \<noteq> {}" and ee: "es!e = (v, succ v (tgt st v))" using ne' ee' tg by auto
    have O: "oblig st v" using I e v ne ee by (auto simp: inv_rep_def inv_IR_def)
    define tv where "tv = tgt st v"
    define uv where "uv = succ v tv"
    have good_mono: "good st z \<Longrightarrow> good (pop_step st) z" for z
      using mono_step_good[OF M2] by (simp add: good_iff topk1)
    have ng: "\<not> good st z \<Longrightarrow> \<not> good (pop_step st) z \<or> z \<in> set (sQ (pop_step st))" for z
    proof -
      assume ngz: "\<not> good st z"
      then have "\<not> good st1 z" by (simp add: good_iff topk1)
      show ?thesis
      proof (cases "topkey (pop_step st) z = topkey st1 z")
        case True then show ?thesis using \<open>\<not> good st1 z\<close> mono_step_tgt[OF M2] by (simp add: good_iff)
      next
        case False then show ?thesis using M2 by (auto simp: mono_step_def)
      qed
    qed
    have Qm: "set (tl (sQ st)) \<subseteq> set (sQ (pop_step st))"
      using M2 by (simp add: mono_step_def)
    show "oblig (pop_step st) v"
    proof (cases "tv \<in> set (sL st uv)")
      case True
      then have "good st v" using O by (simp add: oblig_def Let_def tv_def uv_def)
      then show ?thesis using good_mono True by (simp add: oblig_def Let_def tv_def uv_def)
    next
      case False
      have disj: "good st v \<or> \<not> good st uv \<or> uv \<in> set (sQ st)"
        using O False by (simp add: oblig_def Let_def tv_def uv_def)
      have "good (pop_step st) v \<or> \<not> good (pop_step st) uv \<or> uv \<in> set (sQ (pop_step st))"
      proof -
        { assume "good st v" then have ?thesis using good_mono by blast }
        moreover
        { assume "\<not> good st uv" then have ?thesis using ng by blast }
        moreover
        { assume inQ: "uv \<in> set (sQ st)" and gu: "good st uv"
          have ?thesis
          proof (cases "uv = u")
            case False
            then have "uv \<in> set (tl (sQ st))" using inQ Qd(1) by (metis set_ConsD)
            then show ?thesis using Qm by blast
          next
            case True
            \<comment> \<open>Lemma 7: the notification of \<open>tv\<close> from \<open>u\<close> to \<open>v\<close> is not pruned\<close>
            note TE = tgt_exact[OF Lall[OF v] k DSall[OF v] ne tv_def]
            have tvv: "tv \<noteq> v" "reachable v tv" using TE by auto
            note SP = succ_props[OF tvv(2) tvv(1)]
            have onp: "onp v tv uv" using SP(1) uv_def by simp
            have uvn: "uv < n" using succ_edge[OF tvv(2) tvv(1)] E_V uv_def by auto
            note PP = path_prop[OF Lall k v ne tv_def uvn onp False]
            note GH = good_hd[OF Lall[OF uvn] DSall[OF uvn] Hall[OF uvn] gu]
            have ttv: "t = tv" using GH(3) PP(3) True t_def by simp
            have ne_u: "unset st u \<noteq> {}" using PP(2) True by simp
            have "sP st u tv = pred u tv"
              using tgt_exact(4)[OF Lall[OF un(1)] k DSall[OF un(1)] ne_u] PP(3) True by simp
            then have xx: "x = pred u tv" using x_def ttv by simp
            have uvt: "u \<noteq> tv" using GH(1) PP(3) True tgt_exact(1)[OF Lall[OF un(1)] k DSall[OF un(1)] ne_u]
              by simp
            note PK = pruning_key[OF tvv(2) tvv(1) uv_def[folded True] uvt[folded True]]
            have xv: "x = pred v tv" "x \<noteq> v" "succ v x = u"
              using PK True xx by auto
            have xL: "x \<in> set (sL st v)"
            proof (rule ccontr)
              assume "x \<notin> set (sL st v)"
              then have "x \<in> unset st v" using PK(4) xv(1) inv_L_unset[OF Lall[OF v]] by simp
              moreover have "\<kappa> v x < \<kappa> v tv" using PK(5) xv(1) by (simp add: kappa_def key_less_iff)
              ultimately show False using tgt_props(2)[OF ne] tv_def by (simp add: not_le[symmetric])
            qed
            have vC: "v \<in> set (sC st x u)" using IC v xv xL by (auto simp: inv_C_def)
            have Dt: "sD st1 v t = Some (the (sD st v tv))"
              using TE(3) tvv(2) reachable_delta ttv by fastforce
            have unv: "\<not> sset st1 v t" using TE(6) inv_L_sset[OF Lall[OF v]] ttv by simp
            have "kle (topkey (pop_step st) v) (Some (the (sD st v tv), tv))"
              unfolding res using fold_offer_good[OF vC unv Dt] ttv by simp
            moreover have "tgt (pop_step st) v = tgt st v"
              using mono_step_tgt[OF M2] by simp
            ultimately have "good (pop_step st) v"
              using good_of_offer_tgt'[OF Lall[OF v] k DSall[OF v] ne] tv_def by simp
            then show ?thesis by simp
          qed }
        ultimately show ?thesis using disj by blast
      qed
      then show ?thesis using False by (simp add: oblig_def Let_def tv_def uv_def tg)
    qed
  qed
  have fr: "sL (pop_step st) = sL st" "sset (pop_step st) = sset st"
    "sD (pop_step st) = sD st" "sP (pop_step st) = sP st" "sS (pop_step st) = sS st"
    "sC (pop_step st) = sC st" "sptr (pop_step st) = sptr st"
    by simp_all
  have Ls: "inv_L k (pop_step st) y \<and> inv_DS (pop_step st) y" if "y < n" for y
    using Lall[OF that] DSall[OF that] unfolding inv_L_def inv_DS_def fr by (rule conjI)
  have Os: "inv_out (pop_step st)"
  proof -
    have "inv_out st" using I by (simp add: inv_rep_def)
    moreover have "sH (pop_step st) y = sH st y" if "y \<ge> n" for y
    proof -
      have "sH (fold (\<lambda>s. offer s t) ss st1) y = sH st1 y" if "set ss \<subseteq> {..<n}" for ss
        using that \<open>y \<ge> n\<close> by (induction ss arbitrary: st1) (auto simp: offer_def split: option.splits)
      then show ?thesis unfolding res using Csub by simp
    qed
    ultimately show ?thesis by (simp add: inv_out_def)
  qed
  have Cs: "inv_C (pop_step st)" using IC by (simp add: inv_C_def)
  have Ps: "inv_ptr (pop_step st)" using I by (simp add: inv_rep_def inv_ptr_def)
  show ?thesis using Ls Hs Cs Ps Os Qs IRs by (simp add: inv_rep_def)
qed

text \<open>Lemma 4/7: when \<open>Q\<close> is empty, every source with an unsettled reachable
  vertex has its target at the top of its stack.\<close>
lemma report_end_good:
  assumes I: "inv_rep k m st" and Q: "sQ st = []" and k: "k \<ge> 1"
  shows "v < n \<Longrightarrow> unset st v \<noteq> {} \<Longrightarrow> good st v"
proof (induction "hop v (tgt st v)" arbitrary: v rule: less_induct)
  case less
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_L k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_DS st y"
    using I by (auto simp: inv_rep_def)
  define t where "t = tgt st v"
  define u where "u = succ v t"
  note TE = tgt_exact[OF Lall[OF less.prems(1)] k DSall[OF less.prems(1)] less.prems(2) t_def]
  have tv: "t \<noteq> v" "reachable v t" using TE by auto
  note SE = succ_edge[OF tv(2) tv(1)]
  obtain e where e: "e < m" "es!e = (v,u)" using SE(1) u_def by (auto simp: in_set_conv_nth)
  have O: "oblig st v" using I e less.prems by (auto simp: inv_rep_def inv_IR_def u_def t_def)
  show ?case
  proof (cases "t \<in> set (sL st u)")
    case True then show ?thesis using O by (simp add: oblig_def Let_def t_def u_def)
  next
    case False
    have disj: "good st v \<or> \<not> good st u" using O False Q by (simp add: oblig_def Let_def t_def u_def)
    have un: "u < n" using SE(1) E_V u_def by auto
    have onp: "onp v t u" using succ_props(1)[OF tv(2) tv(1)] u_def by simp
    note PP = path_prop[OF Lall k less.prems(1,2) t_def un onp False]
    have "hop u t < hop v t"
    proof -
      have "the (\<delta> v t) = the (\<delta> v u) \<oplus> the (\<delta> u t)" using onp_split[OF onp] by simp
      then show ?thesis using SE(2) u_def by (simp add: hop_def edp_def dpadd_def)
    qed
    then have "good st u" using less.hyps[OF _ un PP(2)] PP(3) t_def by simp
    then show ?thesis using disj by simp
  qed
qed

lemma report_end:
  assumes I: "inv_rep k m st" and Q: "sQ st = []" and k: "k \<ge> 1" and v: "v < n"
  shows "unset st v \<noteq> {} \<Longrightarrow> sH st v \<noteq> [] \<and> hd (sH st v) = tgt st v"
    "unset st v = {} \<Longrightarrow> sH st v = []"
proof -
  have L: "inv_L k st v" and DS: "inv_DS st v" and H: "inv_H st v" using I v by (auto simp: inv_rep_def)
  show "unset st v \<noteq> {} \<Longrightarrow> sH st v \<noteq> [] \<and> hd (sH st v) = tgt st v"
    using good_hd[OF L DS H report_end_good[OF I Q k v]] by simp
  show "unset st v = {} \<Longrightarrow> sH st v = []"
    using top_lower(3)[OF L DS H] by blast
qed


subsection \<open>The Run phase\<close>

subsubsection \<open>Relaxing all outgoing edges\<close>

lemma distinct_out: "distinct (out x)"
proof -
  have "distinct (filter (\<lambda>e. fst e = x) es)" using es_distinct by simp
  moreover have "inj_on snd (set (filter (\<lambda>e. fst e = x) es))" by (auto simp: inj_on_def)
  ultimately show ?thesis by (simp add: out_def distinct_map)
qed

definition rv :: "'w prr_st \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w dp option \<times> nat \<times> nat" where
  "rv st v x z = (if sset st v z then (sD st v z, sP st v z, sS st v z) else
     (let d = the (sD st v x) \<oplus> edp x z in
      if sD st v z = None \<or> (d, x) < (the (sD st v z), sP st v z)
      then (Some d, x, if v = x then z else sS st v x)
      else (sD st v z, sP st v z, sS st v z)))"

abbreviation "entry st v z \<equiv> (sD st v z, sP st v z, sS st v z)"

lemma relax_entry_same: "entry (relax v x z st) v z = rv st v x z"
  by (auto simp: relax_def rv_def Let_def)

lemma relax_entry_other: "z \<noteq> t \<Longrightarrow> entry (relax s x t st) v z = entry st v z"
  by (auto simp: relax_def Let_def)

lemma relax_noop_settled: "sset st s t \<Longrightarrow> relax s x t st = st"
  by (simp add: relax_def)

lemma fold_relax_entry:
  assumes "distinct ts" "sset st v x"
  shows "entry (fold (relax v x) ts st) v z = (if z \<in> set ts then rv st v x z else entry st v z)"
  using assms
proof (induction ts arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons a ts)
  let ?st' = "relax v x a st"
  have ss: "sset ?st' v x" using Cons.prems by simp
  have IH: "entry (fold (relax v x) ts ?st') v z = (if z \<in> set ts then rv ?st' v x z else entry ?st' v z)"
    using Cons.IH[OF _ ss] Cons.prems by simp
  have rv_eq: "rv ?st' v x z = rv st v x z" if "z \<noteq> a" for z
  proof (cases "a = x")
    case True then show ?thesis using relax_noop_settled[OF Cons.prems(2)] by simp
  next
    case False
    have e1: "entry ?st' v z = entry st v z" by (rule relax_entry_other[OF that])
    have e2: "entry ?st' v x = entry st v x" by (rule relax_entry_other) (use False in auto)
    from e1 e2 have eqs: "sD ?st' v z = sD st v z" "sP ?st' v z = sP st v z" "sS ?st' v z = sS st v z"
      "sD ?st' v x = sD st v x" "sS ?st' v x = sS st v x" by simp_all
    have ss': "sset ?st' = sset st" by simp
    show ?thesis unfolding rv_def eqs ss' by (rule HOL.refl)
  qed
  show ?case
  proof (cases "z \<in> set ts")
    case True
    then have "z \<noteq> a" using Cons.prems by auto
    then show ?thesis using IH True rv_eq by simp
  next
    case False
    then show ?thesis using IH relax_entry_same[of v x a st] relax_entry_other[of z a v x st v]
      by (cases "z = a") auto
  qed
qed

lemma relax_all_entry:
  assumes "sset st v x"
  shows "entry (relax_all v x st) v z = (if (x,z) \<in> set es then rv st v x z else entry st v z)"
  unfolding relax_all_def using fold_relax_entry[OF distinct_out assms] in_out_iff by simp

lemma rmin_snoc:
  "rmin (Lv @ [t]) v z = (if (t,z) \<in> set es then
     (case rmin Lv v z of None \<Rightarrow> Some (the (\<delta> v t) \<oplus> edp t z, t)
        | Some a \<Rightarrow> Some (min a (the (\<delta> v t) \<oplus> edp t z, t)))
     else rmin Lv v z)"
proof -
  have RC: "rcands (Lv @ [t]) v z = rcands Lv v z \<union> (if (t,z) \<in> set es then {(the (\<delta> v t) \<oplus> edp t z, t)} else {})"
    by (auto simp: rcands_def)
  show ?thesis
  proof (cases "(t,z) \<in> set es")
    case True
    show ?thesis
    proof (cases "rcands Lv v z = {}")
      case True' : True
      then show ?thesis using True RC by (simp add: rmin_def)
    next
      case False
      then show ?thesis using True RC
        by (simp add: rmin_def Min_insert min.commute)
    qed
  next
    case False then show ?thesis using RC by (simp add: rmin_def)
  qed
qed

subsubsection \<open>Rows\<close>

definition row_eq :: "'w prr_st \<Rightarrow> 'w prr_st \<Rightarrow> nat \<Rightarrow> bool" where
  "row_eq st st' v \<longleftrightarrow> sL st' v = sL st v \<and> sset st' v = sset st v \<and> sD st' v = sD st v
     \<and> sP st' v = sP st v \<and> sS st' v = sS st v \<and> sH st' v = sH st v \<and> sK st' v = sK st v"

lemma row_eq_inv:
  assumes "row_eq st st' v"
  shows "inv_L k st' v = inv_L k st v" "inv_DS st' v = inv_DS st v" "inv_H st' v = inv_H st v"
    "unset st' v = unset st v" "tgt st' v = tgt st v"
  using assms by (simp_all add: row_eq_def inv_L_def inv_DS_def inv_H_def unset'_def tgt'_def)

lemma settle_row_other: "v' \<noteq> v \<Longrightarrow> row_eq st (settle v x st) v'"
  by (simp add: row_eq_def settle_def pop_settled_def settle_mark_def relax_all_other)

lemma settle_simps:
  "sL (settle v x st) = (sL st)(v := sL st v @ [x])"
  "sset (settle v x st) = upd2 (sset st) v x True"
  "sC (settle v x st) = (if v \<noteq> x then upd2 (sC st) x (sS st v x) (v # sC st x (sS st v x)) else sC st)"
  "sptr (settle v x st) = sptr st" "sQ (settle v x st) = sQ st"
  "sK (settle v x st) = sK st"
  "sH (settle v x st) = (sH st)(v := dropWhile (upd2 (sset st) v x True v) (sH st v))"
  by (simp_all add: settle_def pop_settled_def settle_mark_def)

lemma settle_entry:
  "entry (settle v x st) v z = (if (x,z) \<in> set es then rv (settle_mark v x st) v x z else entry st v z)"
proof -
  have "sset (settle_mark v x st) v x" by (simp add: settle_mark_def)
  then show ?thesis unfolding settle_def using relax_all_entry by simp
qed

lemma settle_inv_ptr: "inv_ptr st \<Longrightarrow> inv_ptr (settle v x st)"
  unfolding inv_ptr_def settle_simps by (auto simp: nth_append)

lemma settle_inv_out: "v < n \<Longrightarrow> inv_out st \<Longrightarrow> inv_out (settle v x st)"
  unfolding inv_out_def settle_simps by auto

subsubsection \<open>Settling the target\<close>

context
  fixes k st v
  assumes L: "inv_L k st v" and DS: "inv_DS st v" and H: "inv_H st v" and k: "k \<ge> 1"
    and ne: "unset st v \<noteq> {}" and hdt: "sH st v \<noteq> []" "hd (sH st v) = tgt st v"
begin

private abbreviation "t \<equiv> tgt st v"
private abbreviation "st' \<equiv> settle v t st"

private lemma TE: "t \<noteq> v" "rmin (sL st v) v t = Some (the (\<delta> v t), pred v t)"
    "sD st v t = \<delta> v t" "sP st v t = pred v t" "reachable v t" "t \<notin> set (sL st v)"
  using tgt_exact[OF L k DS ne HOL.refl] by auto

private lemma St: "sS st v t = succ v t"
proof -
  have "sS st v t = (if sP st v t = v then t else succ v (sP st v t))"
    using DS TE by (auto simp: inv_DS_def)
  then show ?thesis using succ_unfold[OF TE(5) TE(1)] TE(4) by simp
qed

private lemma Dt: "sD st v t = Some (the (\<delta> v t))"
  using TE(3) TE(5) reachable_delta by fastforce

lemma settle_tgt_inv_L: "inv_L (Suc k) st' v"
proof -
  have Lv: "distinct (sL st v)" "sorted_wrt (\<lambda>a b. \<kappa> v a < \<kappa> v b) (sL st v)"
    "set (sL st v) \<subseteq> reachset v" "length (sL st v) = min k (card (reachset v))"
    "\<forall>y\<in>set (sL st v). \<forall>z. reachable v z \<and> \<kappa> v z < \<kappa> v y \<longrightarrow> z \<in> set (sL st v)"
    using L by (auto simp: inv_L_def)
  have lt: "\<kappa> v a < \<kappa> v t" if "a \<in> set (sL st v)" for a
  proof -
    have "a \<noteq> t" using that TE(6) by auto
    then have "\<kappa> v a \<noteq> \<kappa> v t" by (auto dest: kappa_inj)
    moreover have "\<not> \<kappa> v t < \<kappa> v a" using Lv(5) that TE(5,6) by blast
    ultimately show ?thesis by auto
  qed
  have len: "length (sL st v) = k" using inv_L_len_k[OF L ne] .
  have "card (set (sL st v)) < card (reachset v)"
  proof -
    have "set (sL st v) \<subset> reachset v" using Lv(3) TE(5,6) by auto
    then show ?thesis by (simp add: psubset_card_mono)
  qed
  then have lenR: "k < card (reachset v)" using inv_L_card[OF L] len by simp
  have dc: "z \<in> set (sL st v @ [t])" if "y \<in> set (sL st v @ [t])" "reachable v z" "\<kappa> v z < \<kappa> v y" for y z
  proof (cases "y = t")
    case True
    then have "z \<notin> unset st v" using tgt_props(2)[OF ne, of z] that by (auto simp: not_le[symmetric])
    then show ?thesis using that(2) inv_L_unset[OF L] by auto
  next
    case False then show ?thesis using that Lv(5) by auto
  qed
  show ?thesis unfolding inv_L_def settle_simps
    using Lv TE(5,6) lt lenR len dc inv_L_sset[OF L]
    by (auto simp: sorted_wrt_append)
qed

lemma settle_tgt_inv_DS: "inv_DS st' v"
proof -
  have Lt: "sL st' v = sL st v @ [t]" by (simp add: settle_simps)
  have sm: "sset (settle_mark v t st) v z \<longleftrightarrow> z \<in> set (sL st v @ [t])" for z
    using inv_L_sset[OF L] by (auto simp: settle_mark_def)
  have smD: "sD (settle_mark v t st) = sD st" "sP (settle_mark v t st) = sP st" "sS (settle_mark v t st) = sS st"
    by simp_all
  have E: "entry st' v z = (if (t,z) \<in> set es then rv (settle_mark v t st) v t z else entry st v z)" for z
    by (rule settle_entry)
  have rv_settled: "rv (settle_mark v t st) v t z = entry st v z" if "z \<in> set (sL st v @ [t])" for z
    using that sm[of z] by (simp add: rv_def)
  have old_in: "z \<in> set (sL st v) \<Longrightarrow> sD st v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> sP st v z = pred v z \<and> sS st v z = succ v z)"
    for z using DS by (auto simp: inv_DS_def)
  have old_out: "z \<notin> set (sL st v) \<Longrightarrow> sD st v z = map_option fst (rmin (sL st v) v z)
        \<and> (rmin (sL st v) v z \<noteq> None \<longrightarrow> sP st v z = snd (the (rmin (sL st v) v z))
              \<and> sS st v z = (if sP st v z = v then z else succ v (sP st v z)))" for z
    using DS by (auto simp: inv_DS_def)
  have part1: "sD st' v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> sP st' v z = pred v z \<and> sS st' v z = succ v z)"
    if "z \<in> set (sL st' v)" for z
  proof -
    have "entry st' v z = entry st v z" using E[of z] rv_settled[of z] that Lt by auto
    moreover have "sD st v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> sP st v z = pred v z \<and> sS st v z = succ v z)"
    proof (cases "z = t")
      case True then show ?thesis using TE St by simp
    next
      case False then show ?thesis using that Lt old_in by simp
    qed
    ultimately show ?thesis by simp
  qed
  have part2: "sD st' v z = map_option fst (rmin (sL st' v) v z)
        \<and> (rmin (sL st' v) v z \<noteq> None \<longrightarrow> sP st' v z = snd (the (rmin (sL st' v) v z))
              \<and> sS st' v z = (if sP st' v z = v then z else succ v (sP st' v z)))"
    if zn: "z \<notin> set (sL st' v)" for z
  proof -
    have zL: "z \<notin> set (sL st v)" "z \<noteq> t" using zn Lt by auto
    note OO = old_out[OF zL(1)]
    show ?thesis
    proof (cases "(t,z) \<in> set es")
      case False
      then show ?thesis using E[of z] OO Lt rmin_snoc[of "sL st v" t v z] by simp
    next
      case True
      define c where "c = the (\<delta> v t) \<oplus> edp t z"
      have unz: "\<not> sset (settle_mark v t st) v z" using sm[of z] zL by simp
      have RV: "rv (settle_mark v t st) v t z = (if sD st v z = None \<or> (c, t) < (the (sD st v z), sP st v z)
          then (Some c, t, succ v t) else entry st v z)"
        using unz Dt TE(1) St by (simp add: rv_def c_def Let_def)
      have RM: "rmin (sL st v @ [t]) v z = (case rmin (sL st v) v z of None \<Rightarrow> Some (c, t)
          | Some a \<Rightarrow> Some (min a (c, t)))"
        unfolding c_def using rmin_snoc[of "sL st v" t v z] True by simp
      show ?thesis
      proof (cases "rmin (sL st v) v z")
        case None
        then show ?thesis using E[of z] True RV RM OO Lt TE(1) by simp
      next
        case (Some a)
        obtain d0 x0 where a: "a = (d0,x0)" by (cases a)
        have x0L: "x0 \<in> set (sL st v)" using rmin_SomeD(1)[OF Some[unfolded a]] .
        have neq: "(d0,x0) \<noteq> (c,t)" using x0L TE(6) by auto
        have old: "sD st v z = Some d0" "sP st v z = x0" "sS st v z = (if x0 = v then z else succ v x0)"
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
  show ?thesis unfolding inv_DS_def using part1 part2 by blast
qed

lemma settle_tgt_D_mono: "sD st v z \<noteq> None \<Longrightarrow> sD st' v z \<noteq> None \<and> the (sD st' v z) \<le> the (sD st v z)"
proof -
  assume nn: "sD st v z \<noteq> None"
  have E: "entry st' v z = (if (t,z) \<in> set es then rv (settle_mark v t st) v t z else entry st v z)"
    by (rule settle_entry)
  then show ?thesis using nn by (auto simp: rv_def Let_def key_less_iff le_less split: if_splits)
qed

lemma settle_tgt_inv_H: "inv_H st' v"
proof -
  let ?P = "upd2 (sset st) v t True v"
  have Hs: "sH st' v = dropWhile ?P (sH st v)" by (simp add: settle_simps)
  have Hv: "distinct (sH st v)" "sorted_wrt (\<lambda>a b. (sK st v a, a) < (sK st v b, b)) (sH st v)"
    "\<forall>z\<in>set (sH st v). z < n \<and> (\<not> sset st v z \<longrightarrow> sD st v z \<noteq> None \<and> the (sD st v z) \<le> sK st v z)"
    using H by (auto simp: inv_H_def)
  have dw: "dropWhile ?P (sH st v) = drop (length (takeWhile ?P (sH st v))) (sH st v)"
    by (metis append_eq_conv_conj takeWhile_dropWhile_id)
  have 1: "distinct (sH st' v)" using Hv(1) Hs dw by (simp add: distinct_drop)
  have 2: "sorted_wrt (\<lambda>a b. (sK st' v a, a) < (sK st' v b, b)) (sH st' v)"
    using Hv(2) Hs dw by (simp add: settle_simps sorted_wrt_drop)
  have 3: "z < n \<and> (\<not> sset st' v z \<longrightarrow> sD st' v z \<noteq> None \<and> the (sD st' v z) \<le> sK st' v z)"
    if "z \<in> set (sH st' v)" for z
  proof -
    have zH: "z \<in> set (sH st v)" using that Hs set_dropWhileD by fastforce
    have "\<not> sset st' v z \<Longrightarrow> \<not> sset st v z" by (simp add: settle_simps split: if_splits)
    moreover have "\<not> sset st v z \<Longrightarrow> sD st' v z \<noteq> None \<and> the (sD st' v z) \<le> sK st v z"
      using Hv(3) zH settle_tgt_D_mono[of z] by (meson order_trans)
    ultimately show ?thesis using Hv(3) zH by (simp add: settle_simps)
  qed
  have 4: "\<not> sset st' v (hd (sH st' v))" if "sH st' v \<noteq> []"
    using that Hs hd_dropWhile[of ?P "sH st v"] by (simp add: settle_simps)
  show ?thesis unfolding inv_H_def using 1 2 3 4 by blast
qed

lemma settle_tgt_inv_C: "inv_C st \<Longrightarrow> v < n \<Longrightarrow> inv_C st'"
proof -
  assume C: "inv_C st" and vn: "v < n"
  have Csim: "sC st' = upd2 (sC st) t (succ v t) (v # sC st t (succ v t))"
    using TE(1) St by (simp add: settle_simps)
  have Lsim: "sL st' = (sL st)(v := sL st v @ [t])" by (simp add: settle_simps)
  have vnotin: "v \<notin> set (sC st t (succ v t))" using C TE(6) by (auto simp: inv_C_def)
  show ?thesis unfolding inv_C_def Csim Lsim
  proof (intro allI)
    fix x u
    show "distinct (upd2 (sC st) t (succ v t) (v # sC st t (succ v t)) x u) \<and>
         set (upd2 (sC st) t (succ v t) (v # sC st t (succ v t)) x u) =
         {s. s < n \<and> s \<noteq> x \<and> x \<in> set (((sL st)(v := sL st v @ [t])) s) \<and> succ s x = u}"
    proof (cases "x = t \<and> u = succ v t")
      case True
      then show ?thesis using C vnotin vn TE(1) by (auto simp: inv_C_def)
    next
      case False
      then show ?thesis using C by (auto simp: inv_C_def)
    qed
  qed
qed

end

lemma inv_L_Suc_full:
  assumes "inv_L k st v" "unset st v = {}"
  shows "inv_L (Suc k) st v"
proof -
  have "set (sL st v) = reachset v" using inv_L_full_iff[OF assms(1)] assms(2) by simp
  then have "length (sL st v) = card (reachset v)" using inv_L_card[OF assms(1)] by simp
  then have "card (reachset v) \<le> k" using assms(1) unfolding inv_L_def by (metis min.cobounded1)
  then show ?thesis using assms(1) by (simp add: inv_L_def)
qed

definition inv_run :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_st \<Rightarrow> bool" where
  "inv_run k i st \<longleftrightarrow> (\<forall>v<n. if v < i then inv_L (Suc k) st v \<and> inv_DS st v \<and> inv_H st v
       else inv_L k st v \<and> inv_DS st v \<and> inv_H st v
         \<and> (unset st v \<noteq> {} \<longrightarrow> sH st v \<noteq> [] \<and> hd (sH st v) = tgt st v)
         \<and> (unset st v = {} \<longrightarrow> sH st v = []))
    \<and> inv_C st \<and> inv_ptr st \<and> inv_out st \<and> sQ st = []"

lemma report_end_run:
  assumes I: "inv_rep k m st" and Q: "sQ st = []" and k: "k \<ge> 1"
  shows "inv_run k 0 st"
  using I Q report_end[OF I Q k] by (auto simp: inv_run_def inv_rep_def)

lemma run_src_inv:
  assumes I: "inv_run k i st" and i: "i < n" and k: "k \<ge> 1"
  shows "inv_run k (Suc i) (run_src i st)"
proof -
  have R: "inv_L k st i" "inv_DS st i" "inv_H st i"
    "unset st i \<noteq> {} \<longrightarrow> sH st i \<noteq> [] \<and> hd (sH st i) = tgt st i" "unset st i = {} \<longrightarrow> sH st i = []"
    using I i by (auto simp: inv_run_def)
  have C: "inv_C st" "inv_ptr st" "inv_out st" "sQ st = []" using I by (auto simp: inv_run_def)
  show ?thesis
  proof (cases "unset st i = {}")
    case True
    then have [simp]: "run_src i st = st" using R(5) by (simp add: run_src_def)
    show ?thesis using I inv_L_Suc_full[OF R(1) True]
      by (auto simp: inv_run_def less_Suc_eq)
  next
    case False
    then have hd: "sH st i \<noteq> []" "hd (sH st i) = tgt st i" using R(4) by auto
    then have rs: "run_src i st = settle i (tgt st i) st" by (simp add: run_src_def)
    note row = settle_row_other[of _ i st "tgt st i"]
    have new: "inv_L (Suc k) (run_src i st) i \<and> inv_DS (run_src i st) i \<and> inv_H (run_src i st) i"
      unfolding rs using settle_tgt_inv_L[OF R(1-3) k False hd] settle_tgt_inv_DS[OF R(1-3) k False hd]
        settle_tgt_inv_H[OF R(1-3) k False hd] by simp
    have others: "(if v < Suc i then inv_L (Suc k) (run_src i st) v \<and> inv_DS (run_src i st) v \<and> inv_H (run_src i st) v
       else inv_L k (run_src i st) v \<and> inv_DS (run_src i st) v \<and> inv_H (run_src i st) v
         \<and> (unset (run_src i st) v \<noteq> {} \<longrightarrow> sH (run_src i st) v \<noteq> [] \<and> hd (sH (run_src i st) v) = tgt (run_src i st) v)
         \<and> (unset (run_src i st) v = {} \<longrightarrow> sH (run_src i st) v = []))" if "v < n" for v
    proof (cases "v = i")
      case True then show ?thesis using new by simp
    next
      case False
      have re: "row_eq st (run_src i st) v" unfolding rs using row[OF False] .
      have sH_eq: "sH (run_src i st) v = sH st v" using re by (simp add: row_eq_def)
      show ?thesis using I that False row_eq_inv[OF re] sH_eq by (auto simp: inv_run_def less_Suc_eq)
    qed
    have Cs: "inv_C (run_src i st)" unfolding rs by (rule settle_tgt_inv_C[OF R(1-3) k False hd C(1) i])
    have Ps: "inv_ptr (run_src i st)" unfolding rs by (rule settle_inv_ptr[OF C(2)])
    have Os: "inv_out (run_src i st)" unfolding rs by (rule settle_inv_out[OF i C(3)])
    have Qs: "sQ (run_src i st) = []" unfolding rs using C(4) by (simp add: settle_simps)
    show ?thesis unfolding inv_run_def using others Cs Ps Os Qs by blast
  qed
qed

lemma fold_run_inv:
  assumes "inv_run k 0 st" "k \<ge> 1"
  shows "inv_round (Suc k) (fold run_src [0..<n] st)"
proof -
  have "inv_run k i (fold run_src [0..<i] st)" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0 then show ?case using assms by simp
  next
    case (Suc i) then show ?case using run_src_inv assms(2) by simp
  qed
  then have "inv_run k n (fold run_src [0..<n] st)" by simp
  then show ?thesis by (auto simp: inv_run_def inv_round_def)
qed

subsection \<open>Initialization\<close>

definition inv_init :: "nat \<Rightarrow> 'w prr_st \<Rightarrow> bool" where
  "inv_init i st \<longleftrightarrow> (\<forall>v<n. if v < i then inv_L 1 st v \<and> inv_DS st v \<and> inv_H st v
       else sL st v = [] \<and> (\<forall>z. \<not> sset st v z) \<and> sH st v = [] \<and> (\<forall>z. sD st v z = None))
    \<and> (\<forall>x u. sC st x u = []) \<and> (\<forall>e. sptr st e = 0) \<and> inv_out st \<and> sQ st = []"

lemma inv_init_0: "inv_init 0 init_st"
  by (simp add: inv_init_def init_st_def inv_out_def)

lemma init_src_inv:
  assumes I: "inv_init i st" and i: "i < n"
  shows "inv_init (Suc i) (init_src i st)"
proof -
  define st0 where "st0 = st\<lparr>sD := upd2 (sD st) i i (Some (0,0))\<rparr>"
  have res: "init_src i st = settle i i st0" by (simp add: init_src_def st0_def)
  have row: "sL st i = []" "\<forall>z. \<not> sset st i z" "sH st i = []" "\<forall>z. sD st i z = None"
    using I i by (auto simp: inv_init_def)
  have st0s[simp]: "sL st0 = sL st" "sset st0 = sset st" "sH st0 = sH st" "sC st0 = sC st"
    "sptr st0 = sptr st" "sQ st0 = sQ st" "sP st0 = sP st" "sS st0 = sS st"
    by (simp_all add: st0_def)
  have D0: "sD st0 i z = (if z = i then Some (0,0) else None)" for z using row by (simp add: st0_def)
  let ?st' = "init_src i st"
  have Ls: "sL ?st' i = [i]" "sset ?st' i z \<longleftrightarrow> z = i" "sH ?st' i = []" for z
    unfolding res using row by (simp_all add: settle_simps)
  have E: "entry ?st' i z = (if (i,z) \<in> set es then rv (settle_mark i i st0) i i z else entry st0 i z)" for z
    unfolding res by (rule settle_entry)
  have smset: "sset (settle_mark i i st0) i z \<longleftrightarrow> z = i" for z using row by (simp add: settle_mark_def)
  have rvz: "rv (settle_mark i i st0) i i z = (if z = i then entry st0 i z else (Some (edp i z), i, z))" for z
    using smset D0 by (simp add: rv_def)
  have invL: "inv_L 1 ?st' i"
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
    then show ?thesis using Ls card_reachset_pos[of i]
      by (auto simp: inv_L_def Suc_le_eq)
  qed
  have invDS: "inv_DS ?st' i"
  proof -
    have a: "sD ?st' i i = Some (0,0)" using E[of i] rvz[of i] D0[of i] by (auto split: if_splits)
    have b: "entry ?st' i z = (if (i,z) \<in> set es then (Some (edp i z), i, z) else (None, sP st i z, sS st i z))"
      if "z \<noteq> i" for z
      using E[of z] rvz[of z] that D0[of z] by simp
    have rm: "rmin [i] i z = (if (i,z) \<in> set es then Some (edp i z, i) else None)" for z
      using rmin_snoc[of "[]" i i z] by (simp add: rmin_def rcands_def)
    have b1: "sD ?st' i z = Some (edp i z) \<and> sP ?st' i z = i \<and> sS ?st' i z = z" if "z \<noteq> i" "(i,z) \<in> set es" for z
      using b[OF that(1)] that(2) by simp
    have b2: "sD ?st' i z = None" if "z \<noteq> i" "(i,z) \<notin> set es" for z
      using b[OF that(1)] that(2) by simp
    show ?thesis unfolding inv_DS_def Ls(1) using a b1 b2 rm by auto
  qed
  have invH: "inv_H ?st' i" using Ls(3) by (simp add: inv_H_def)
  have others: "row_eq st ?st' v" if "v \<noteq> i" for v
  proof -
    have "row_eq st0 (settle i i st0) v" by (rule settle_row_other[OF that])
    moreover have "row_eq st st0 v" using that by (simp add: row_eq_def st0_def)
    ultimately show ?thesis unfolding res by (simp add: row_eq_def)
  qed
  have Cs: "sC ?st' = sC st" "sptr ?st' = sptr st" "sQ ?st' = sQ st" unfolding res by (simp_all add: settle_simps)
  have Os: "inv_out ?st'" unfolding res
    using settle_inv_out[OF i] I by (simp add: inv_init_def inv_out_def)
  show ?thesis unfolding inv_init_def
  proof (intro conjI allI impI)
    fix v assume v: "v < n"
    show "if v < Suc i then inv_L 1 ?st' v \<and> inv_DS ?st' v \<and> inv_H ?st' v
       else sL ?st' v = [] \<and> (\<forall>z. \<not> sset ?st' v z) \<and> sH ?st' v = [] \<and> (\<forall>z. sD ?st' v z = None)"
    proof (cases "v = i")
      case True then show ?thesis using invL invDS invH by simp
    next
      case False
      note re = others[OF False]
      have "sL ?st' v = sL st v" "sset ?st' v = sset st v" "sH ?st' v = sH st v" "sD ?st' v = sD st v"
        using re by (auto simp: row_eq_def)
      then show ?thesis using I v False row_eq_inv[OF re] by (auto simp: inv_init_def less_Suc_eq)
    qed
  qed (use I Cs Os in \<open>auto simp: inv_init_def\<close>)
qed

lemma init_inv: "inv_round 1 (fold init_src [0..<n] init_st)"
proof -
  have "inv_init i (fold init_src [0..<i] init_st)" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0 then show ?case using inv_init_0 by simp
  next
    case (Suc i) then show ?case using init_src_inv by simp
  qed
  then have I: "inv_init n (fold init_src [0..<n] init_st)" by simp
  have L1: "x = v" if "v < n" "x \<in> set (sL (fold init_src [0..<n] init_st) v)" for v x
    using I that inv_L_one by (auto simp: inv_init_def)
  show ?thesis using I L1
    by (auto simp: inv_init_def inv_round_def inv_C_def inv_ptr_def dest: inv_L_sset)
qed

subsection \<open>Correctness of the final state\<close>

theorem final_correct:
  assumes I: "inv_round k st" and k: "k \<ge> n" and v: "v < n"
  shows "set (sL st v) = reachset v" "sD st v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> sP st v z = pred v z"
proof -
  have L: "inv_L k st v" and DS: "inv_DS st v" using I v by (auto simp: inv_round_def)
  have "card (reachset v) \<le> k" using card_reachset_le[OF v] k by simp
  then have len: "length (sL st v) = card (reachset v)" using L by (simp add: inv_L_def)
  have sub: "set (sL st v) \<subseteq> reachset v" using L by (simp add: inv_L_def)
  show eq: "set (sL st v) = reachset v"
    using card_subset_eq[OF finite_reachset sub] len inv_L_card[OF L] by simp
  show "sD st v z = \<delta> v z"
  proof (cases "reachable v z")
    case True then show ?thesis using DS eq by (auto simp: inv_DS_def)
  next
    case False
    then have "z \<notin> set (sL st v)" using eq by simp
    moreover have "rmin (sL st v) v z = None"
      using False sub reachable_edge by (fastforce simp: rmin_None_iff)
    moreover have "\<delta> v z = None" using False by (simp add: delta_None_iff)
    ultimately show ?thesis using DS by (simp add: inv_DS_def)
  qed
  show "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> sP st v z = pred v z" using DS eq by (auto simp: inv_DS_def)
qed


section \<open>Potentials for the Amortized Running Time\<close>

text \<open>Lemma 9 of the paper (each pair \<open>(u,e)\<close> triggers at most one scan of
  \<open>C[x,u]\<close>) is captured without ghost state: \<open>avail st u (x,t)\<close> holds while the
  pair \<open>(u,(x,t))\<close> may still trigger a scan; it only ever becomes false.\<close>
definition avail :: "'w prr_st \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "avail st u xt \<longleftrightarrow> (let x = fst xt; t = snd xt; k = (the (\<delta> u x) \<oplus> edp x t, t) in
     \<not> sset st u t \<and> reachable u x \<and>
     (t \<notin> set (sH st u) \<or> k < (sK st u t, t) \<or>
       ((sK st u t, t) = k \<and> u \<in> set (sQ st) \<and> sH st u \<noteq> [] \<and> hd (sH st u) = t)))"

definition Phi_scan :: "'w prr_st \<Rightarrow> nat" where
  "Phi_scan st = (\<Sum>u<n. \<Sum>e<m. if avail st u (es!e) then Suc (length (sC st (fst (es!e)) u)) else 0)"

definition Phi_settle :: "'w prr_st \<Rightarrow> nat" where
  "Phi_settle st = (\<Sum>s<n. \<Sum>x<n. if sset st s x then 0 else Suc (deg x))"

definition Phi_H :: "'w prr_st \<Rightarrow> nat" where
  "Phi_H st = (\<Sum>s<n. length (sH st s))"

definition Phi_ptr :: "'w prr_st \<Rightarrow> nat" where
  "Phi_ptr st = (\<Sum>e<m. n - sptr st e)"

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

lemma sum_deg: "(\<Sum>x<n. deg x) = m"
proof -
  have "set es \<subseteq> {..<n} \<times> UNIV" using E_sub by auto
  then show ?thesis unfolding out_def by (simp add: sum_length_filter_fst)
qed

lemma count_src_deg: "(\<Sum>e<m. if fst (es!e) = x then 1 else 0) = deg x"
proof -
  have "(\<Sum>e<m. if fst (es!e) = x then 1 else 0) = card {e \<in> {..<m}. fst (es!e) = x}"
    by (simp add: sum.If_cases lessThan_def Collect_conj_eq)
  also have "\<dots> = length (filter (\<lambda>e. fst e = x) es)"
    by (simp add: length_filter_conv_card lessThan_def Collect_conj_eq[symmetric])
  finally show ?thesis by (simp add: out_def)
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
  assumes "inv_H st s" "y \<in> set (sH st s)"
  shows "(sK st s (hd (sH st s)), hd (sH st s)) \<le> (sK st s y, y)"
proof -
  obtain h hs where hh: "sH st s = h # hs" using assms(2) by (cases "sH st s") auto
  then show ?thesis using assms by (auto simp: inv_H_def less_imp_le)
qed

subsection \<open>Offer\<close>

lemma avail_offer:
  assumes H: "inv_H st s" and A: "avail (offer s t st) u xt"
  shows "avail st u xt"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis using A by simp
next
  case (push d)
  obtain x t' where xt: "xt = (x,t')" by (cases xt)
  show ?thesis
  proof (cases "u = s")
    case False
    then show ?thesis using A push(4) by (auto simp: avail_def xt Let_def split: if_splits)
  next
    case [simp]: True
    show ?thesis
    proof (cases "t' = t")
      case [simp]: True
      have kle: "(the (\<delta> s x) \<oplus> edp x t, t) \<le> (d,t)" and base: "\<not> sset st s t" "reachable s x"
        using A push(4) by (auto simp: avail_def xt Let_def)
      show ?thesis
      proof (cases "t \<in> set (sH st s)")
        case False then show ?thesis using base by (simp add: avail_def xt Let_def)
      next
        case tin: True
        have "(d,t) < (sK st s (hd (sH st s)), hd (sH st s))"
          using push(3) tin by (cases "sH st s") (auto simp: topkey_def)
        also have "\<dots> \<le> (sK st s t, t)" using hd_key_le[OF H tin] .
        finally show ?thesis using kle base by (simp add: avail_def xt Let_def) (meson le_less_trans less_trans)
      qed
    next
      case False
      then show ?thesis using A push(4) by (auto simp: avail_def xt Let_def)
    qed
  qed
qed

lemma Phi_scan_mono:
  assumes "\<And>u xt. u < n \<Longrightarrow> avail st' u xt \<Longrightarrow> avail st u xt" "sC st' = sC st"
  shows "Phi_scan st' \<le> Phi_scan st"
  unfolding Phi_scan_def using assms by (intro sum_mono) auto

lemma Phi_scan_offer: "inv_H st s \<Longrightarrow> Phi_scan (offer s t st) \<le> Phi_scan st"
  by (rule Phi_scan_mono) (auto intro: avail_offer)

lemma Phi_H_offer: "s < n \<Longrightarrow> Phi_H (offer s t st) \<le> Suc (Phi_H st)"
proof (cases rule: offer_cases[of s t st])
  case nop then show ?thesis by simp
next
  case (push d)
  assume sn: "s < n"
  have "(\<Sum>j<n. length (sH (offer s t st) j)) + 0 \<le> (\<Sum>j<n. (if j = s then Suc (length (sH st j)) else length (sH st j)))"
    by (rule sum_lessThan_point[OF sn]) (use push(4) in \<open>auto simp: length_removeAll_less_eq\<close>)
  also have "\<dots> = Suc (\<Sum>j<n. length (sH st j))"
    using sn by (simp add: sum.distrib[symmetric] if_distrib sum.If_cases Int_absorb1)
      (metis Diff_eq finite_lessThan lessThan_iff sum.remove)
  finally show ?thesis by (simp add: Phi_H_def)
qed

lemma offer_Phi_other[simp]:
  "Phi_settle (offer s t st) = Phi_settle st" "Phi_ptr (offer s t st) = Phi_ptr st"
  by (simp_all add: Phi_settle_def Phi_ptr_def)

lemma fold_offer_Phi:
  assumes "\<And>y. y < n \<Longrightarrow> inv_H st y" "t < n" "set ss \<subseteq> {..<n}"
  shows "Phi_scan (fold (\<lambda>s. offer s t) ss st) \<le> Phi_scan st"
    "Phi_H (fold (\<lambda>s. offer s t) ss st) \<le> Phi_H st + length ss"
    "Phi_settle (fold (\<lambda>s. offer s t) ss st) = Phi_settle st"
    "Phi_ptr (fold (\<lambda>s. offer s t) ss st) = Phi_ptr st"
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
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_H (offer a t st) y" using 1 offer_inv_H by blast
    have "Phi_scan (offer a t st) \<le> Phi_scan st" using Phi_scan_offer 1 by auto
    then show ?case using Cons.IH(1)[OF Ha] 1 by (auto intro: order_trans) }
  { case 2
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_H (offer a t st) y" using 2 offer_inv_H by blast
    have "Phi_H (offer a t st) \<le> Suc (Phi_H st)" using Phi_H_offer 2 by auto
    then show ?case using Cons.IH(2)[OF Ha] 2 by auto }
  { case 3
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_H (offer a t st) y" using 3 offer_inv_H by blast
    then show ?case using Cons.IH(3)[OF Ha] 3 by simp }
  { case 4
    have Ha: "\<And>y. y < n \<Longrightarrow> inv_H (offer a t st) y" using 4 offer_inv_H by blast
    then show ?case using Cons.IH(4)[OF Ha] 4 by simp }
qed

subsection \<open>Initial Report\<close>

lemma ireport_edge_Phi:
  assumes I: "inv_rep k j st" and j: "j < m"
  defines "p0 \<equiv> sptr st j" and "p \<equiv> skip st (fst (es!j)) (snd (es!j)) (sptr st j)"
  shows "Phi_ptr (ireport_edge j st) + (p - p0) = Phi_ptr st"
    "Phi_scan (ireport_edge j st) \<le> Phi_scan st"
    "Phi_H (ireport_edge j st) \<le> Suc (Phi_H st)"
    "Phi_settle (ireport_edge j st) = Phi_settle st"
    "p0 \<le> p" "p \<le> n"
proof -
  define s where "s = fst (es!j)"
  define u where "u = snd (es!j)"
  have sn: "s < n" and un: "u < n" using es_nth_V[OF j] by (auto simp: s_def u_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_L k st y" and Hall: "\<And>y. y < n \<Longrightarrow> inv_H st y"
    using I by (auto simp: inv_rep_def)
  have P0: "p0 \<le> length (sL st u)" using I j by (auto simp: inv_rep_def inv_ptr_def p0_def u_def)
  note SK = skip_props[OF P0, of s, folded p0_def]
  have pp: "p = skip st s u p0" by (simp add: p_def p0_def s_def u_def)
  have lenu: "length (sL st u) \<le> n"
  proof -
    have "length (sL st u) = card (set (sL st u))" using inv_L_card[OF Lall[OF un]] by simp
    also have "\<dots> \<le> card {..<n}"
      by (rule card_mono) (use L_V[OF Lall[OF un] un] in auto)
    finally show ?thesis by simp
  qed
  show "p0 \<le> p" "p \<le> n" using SK(1,2) lenu pp by auto
  define st1 where "st1 = st\<lparr>sptr := (sptr st)(j := p)\<rparr>"
  have res: "ireport_edge j st = (if p < length (sL st u) then offer s (sL st u ! p) st1
      else if sH st u \<noteq> [] then offer s (hd (sH st u)) st1 else st1)"
    by (simp add: ireport_edge_def Let_def s_def u_def p_def st1_def)
  have ptr: "sptr (ireport_edge j st) = (sptr st)(j := p)" unfolding res by (simp add: st1_def)
  show "Phi_ptr (ireport_edge j st) + (p - p0) = Phi_ptr st"
    unfolding Phi_ptr_def ptr
    by (rule sum_lessThan_point_eq[OF j]) (use SK(1,2) lenu pp p0_def in auto)
  have H1: "inv_H st1 s" using Hall[OF sn] by (simp add: st1_def inv_H_def)
  have sc1: "Phi_scan st1 = Phi_scan st"
    by (simp add: st1_def Phi_scan_def avail_def cong: if_cong)
  show "Phi_scan (ireport_edge j st) \<le> Phi_scan st"
    unfolding res using Phi_scan_offer[OF H1] sc1 by auto
  have h1: "Phi_H st1 = Phi_H st" by (simp add: st1_def Phi_H_def)
  show "Phi_H (ireport_edge j st) \<le> Suc (Phi_H st)"
    unfolding res using Phi_H_offer[OF sn, of _ st1] h1 by auto
  show "Phi_settle (ireport_edge j st) = Phi_settle st"
    unfolding res by (simp add: st1_def Phi_settle_def)
qed

subsection \<open>Additional Report\<close>

lemma pop_step_Phi:
  assumes I: "inv_rep k m st" and Q: "sQ st \<noteq> []"
  defines "u \<equiv> hd (sQ st)"
  defines "x \<equiv> sP st u (hd (sH st u))"
  shows "Phi_scan (pop_step st) + Suc (length (sC st x u)) \<le> Phi_scan st"
    "Phi_H (pop_step st) \<le> Phi_H st + length (sC st x u)"
    "Phi_settle (pop_step st) = Phi_settle st" "Phi_ptr (pop_step st) = Phi_ptr st"
    "set (sC st x u) \<subseteq> {..<n}"
proof -
  define t where "t = hd (sH st u)"
  define st1 where "st1 = st\<lparr>sQ := tl (sQ st)\<rparr>"
  have res: "pop_step st = fold (\<lambda>s. offer s t) (sC st x u) st1"
    by (simp add: pop_step_def Let_def u_def st1_def t_def x_def)
  have Lall: "\<And>y. y < n \<Longrightarrow> inv_L k st y" and DSall: "\<And>y. y < n \<Longrightarrow> inv_DS st y"
    and Hall: "\<And>y. y < n \<Longrightarrow> inv_H st y" and IQ: "inv_Q st" and IC: "inv_C st"
    using I by (auto simp: inv_rep_def)
  have Qd: "sQ st = u # tl (sQ st)" "distinct (sQ st)" using Q IQ by (auto simp: u_def inv_Q_def)
  have un: "u < n" "sH st u \<noteq> []" "sD st u t = Some (sK st u t)"
    using IQ Qd(1) list.set_intros(1)[of u "tl (sQ st)"] by (auto simp: inv_Q_def t_def)
  have tn: "t < n" using H_V[OF Hall[OF un(1)]] un(2) by (simp add: t_def)
  have unset_t: "\<not> sset st u t" using Hall[OF un(1)] un(2) by (simp add: inv_H_def t_def)
  have tL: "t \<notin> set (sL st u)" using unset_t inv_L_sset[OF Lall[OF un(1)]] by simp
  have Dt: "sD st u t = map_option fst (rmin (sL st u) u t)" "rmin (sL st u) u t \<noteq> None \<longrightarrow> sP st u t = snd (the (rmin (sL st u) u t))"
    using DSall[OF un(1)] tL by (auto simp: inv_DS_def)
  obtain d0 x0 where r: "rmin (sL st u) u t = Some (d0,x0)" using Dt(1) un(3) by (cases "rmin (sL st u) u t") auto
  have xx: "x = x0" using Dt(2) r by (simp add: x_def t_def)
  note RS = rmin_SomeD[OF r]
  have rx: "reachable u x" using RS(1) Lall[OF un(1)] xx by (auto simp: inv_L_def)
  have kk: "sK st u t = the (\<delta> u x) \<oplus> edp x t" using un(3) Dt(1) r RS(3) xx by simp
  obtain e0 where e0: "e0 < m" "es!e0 = (x,t)" using RS(2) xx by (auto simp: in_set_conv_nth)
  have av: "avail st u (es!e0)" using e0 unset_t rx kk Qd(1) un(2) list.set_intros(1)[of u "tl (sQ st)"]
    by (simp add: avail_def t_def)
  have st1s[simp]: "sC st1 = sC st" "sH st1 = sH st" "sK st1 = sK st" "sset st1 = sset st"
    "sQ st1 = tl (sQ st)" by (simp_all add: st1_def)
  have nav: "\<not> avail st1 u (es!e0)"
  proof -
    have "u \<notin> set (tl (sQ st))" using Qd by (metis distinct.simps(2))
    moreover have "t \<in> set (sH st u)" using un(2) by (simp add: t_def)
    ultimately show ?thesis using e0 kk by (auto simp: avail_def)
  qed
  have av1: "avail st1 u' xt \<Longrightarrow> avail st u' xt" for u' xt
    using Qd(1) by (auto simp: avail_def Let_def dest: list.set_sel(2)) (metis list.set_intros(2))
  have "Phi_scan st1 + Suc (length (sC st x u)) \<le> Phi_scan st"
    unfolding Phi_scan_def
  proof (rule sum_lessThan_point[OF un(1)])
    fix j assume "j < n" "j \<noteq> u"
    show "(\<Sum>e<m. if avail st1 j (es!e) then Suc (length (sC st1 (fst (es!e)) j)) else 0)
       \<le> (\<Sum>e<m. if avail st j (es!e) then Suc (length (sC st (fst (es!e)) j)) else 0)"
      using av1 by (intro sum_mono) auto
  next
    show "(\<Sum>e<m. if avail st1 u (es!e) then Suc (length (sC st1 (fst (es!e)) u)) else 0)
        + Suc (length (sC st x u))
       \<le> (\<Sum>e<m. if avail st u (es!e) then Suc (length (sC st (fst (es!e)) u)) else 0)"
      by (rule sum_lessThan_point[OF e0(1)]) (use av1 av nav e0 in auto)
  qed
  moreover have H1: "\<And>y. y < n \<Longrightarrow> inv_H st1 y" using Hall by (simp add: inv_H_def st1_def)
  show Csub: "set (sC st x u) \<subseteq> {..<n}" using IC by (auto simp: inv_C_def)
  note FO = fold_offer_Phi[OF H1 tn Csub]
  ultimately show "Phi_scan (pop_step st) + Suc (length (sC st x u)) \<le> Phi_scan st"
    unfolding res by (meson add_le_mono1 order_trans)
  have "Phi_H st1 = Phi_H st" by (simp add: Phi_H_def)
  then show "Phi_H (pop_step st) \<le> Phi_H st + length (sC st x u)" unfolding res using FO(2) by simp
  show "Phi_settle (pop_step st) = Phi_settle st" "Phi_ptr (pop_step st) = Phi_ptr st"
    unfolding res using FO(3,4) by (simp_all add: st1_def Phi_settle_def Phi_ptr_def)
qed

subsection \<open>Settle\<close>

lemma in_dropWhile: "\<not> P t \<Longrightarrow> t \<in> set xs \<Longrightarrow> t \<in> set (dropWhile P xs)"
  by (induction xs) auto

lemma avail_settle:
  assumes "sQ st = []" "avail (settle v x st) u xt"
  shows "avail st u xt"
  using assms
  by (cases "u = v") (auto simp: avail_def Let_def settle_simps intro: in_dropWhile split: if_splits)

lemma Phi_settle_settle:
  assumes "v < n" "x < n" "\<not> sset st v x"
  shows "Phi_settle (settle v x st) + Suc (deg x) = Phi_settle st"
  unfolding Phi_settle_def settle_simps
proof (rule sum_lessThan_point_eq[OF assms(1)])
  show "(\<Sum>y<n. if upd2 (sset st) v x True v y then 0 else Suc (deg y)) + Suc (deg x)
      = (\<Sum>y<n. if sset st v y then 0 else Suc (deg y))"
    by (rule sum_lessThan_point_eq[OF assms(2)]) (use assms(3) in auto)
qed auto

lemma Phi_H_settle:
  assumes "v < n"
  shows "Phi_H (settle v x st) + (length (sH st v) - length (sH (settle v x st) v)) = Phi_H st"
    "length (sH (settle v x st) v) \<le> length (sH st v)"
proof -
  show le: "length (sH (settle v x st) v) \<le> length (sH st v)"
    by (simp add: settle_simps length_dropWhile_le)
  show "Phi_H (settle v x st) + (length (sH st v) - length (sH (settle v x st) v)) = Phi_H st"
    unfolding Phi_H_def
    by (rule sum_lessThan_point_eq[OF assms]) (use le in \<open>auto simp: settle_simps\<close>)
qed

lemma Phi_ptr_settle[simp]: "Phi_ptr (settle v x st) = Phi_ptr st"
  by (simp add: Phi_ptr_def settle_simps)

lemma Phi_scan_settle:
  assumes Q: "sQ st = []"
  shows "Phi_scan (settle v x st) \<le> Phi_scan st + deg x"
proof -
  let ?u0 = "sS st v x"
  let ?C' = "sC (settle v x st)"
  have Cle: "length (?C' y u) \<le> length (sC st y u) + (if u = ?u0 \<and> y = x then 1 else 0)" for y u
    by (simp add: settle_simps)
  let ?f = "\<lambda>st u e. if avail st u (es!e) then Suc (length (sC st (fst (es!e)) u)) else 0"
  have pt: "?f (settle v x st) u e \<le> ?f st u e + (if u = ?u0 \<and> fst (es!e) = x then 1 else 0)" for u e
    using avail_settle[OF Q, of v x u "es!e"] Cle[of "fst (es!e)" u] by auto
  have "Phi_scan (settle v x st) \<le> (\<Sum>u<n. \<Sum>e<m. ?f st u e + (if u = ?u0 \<and> fst (es!e) = x then 1 else 0))"
    unfolding Phi_scan_def by (intro sum_mono) (rule pt)
  also have "\<dots> = Phi_scan st + (\<Sum>u<n. \<Sum>e<m. if u = ?u0 \<and> fst (es!e) = x then 1 else 0)"
    by (simp add: Phi_scan_def sum.distrib)
  also have "(\<Sum>u<n. \<Sum>e<m. if u = ?u0 \<and> fst (es!e) = x then (1::nat) else 0)
      = (\<Sum>u<n. if u = ?u0 then deg x else 0)"
    by (rule sum.cong) (auto simp: count_src_deg[symmetric] intro: sum.cong)
  also have "\<dots> \<le> deg x" by (simp add: sum.delta)
  finally show ?thesis by simp
qed

subsection \<open>Bounds\<close>

lemma Phi_settle_le: "Phi_settle st \<le> n * (n + m)"
proof -
  have "Phi_settle st \<le> (\<Sum>s<n. \<Sum>x<n. Suc (deg x))"
    unfolding Phi_settle_def by (intro sum_mono) auto
  also have "\<dots> = n * (n + m)" by (simp add: sum_Suc sum_deg)
  finally show ?thesis .
qed

lemma Phi_ptr_le: "Phi_ptr st \<le> m * n"
proof -
  have "Phi_ptr st \<le> (\<Sum>e<m. n)" unfolding Phi_ptr_def by (intro sum_mono) auto
  then show ?thesis by simp
qed

lemma Phi_H_le: "(\<And>s. s < n \<Longrightarrow> inv_H st s) \<Longrightarrow> Phi_H st \<le> n * n"
proof -
  assume H: "\<And>s. s < n \<Longrightarrow> inv_H st s"
  have "length (sH st s) \<le> n" if "s < n" for s
  proof -
    have "length (sH st s) = card (set (sH st s))" using H[OF that] by (simp add: inv_H_def distinct_card)
    also have "\<dots> \<le> card {..<n}" by (rule card_mono) (use H[OF that] in \<open>auto simp: inv_H_def\<close>)
    finally show ?thesis by simp
  qed
  then have "Phi_H st \<le> (\<Sum>s<n. n)" unfolding Phi_H_def by (intro sum_mono) auto
  then show ?thesis by simp
qed

lemma Phi_scan_le_empty: "(\<And>x u. sC st x u = []) \<Longrightarrow> Phi_scan st \<le> n * m"
proof -
  assume "\<And>x u. sC st x u = []"
  then have "Phi_scan st \<le> (\<Sum>u<n. \<Sum>e<m. 1)" unfolding Phi_scan_def by (intro sum_mono) auto
  then show ?thesis by simp
qed

lemma init_C_empty: "sC (fold init_src [0..<i] init_st) x u = []"
proof (induction i)
  case 0 then show ?case by (simp add: init_st_def)
next
  case (Suc i) then show ?case by (simp add: init_src_def settle_simps)
qed

end

end
