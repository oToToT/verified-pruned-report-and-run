section \<open>The Double-Pruned Variation\<close>
theory PRR_Double_Pruned
  imports PRR_Bulldoze
begin

text \<open>
  The Double-Pruned variation of PR\&R (Section 6.3 of the paper). \<open>Settle\<close> relaxes
  no edges. Report relaxes only the edges it reports, through \<open>Try\<close> (Algorithm 5),
  which skips a relaxation that a per-edge cache shows to be done already. The keys on
  the stacks include the predecessor, \<open>(D[s,t], t, P[s,t])\<close>, so that an improvement
  of the predecessor alone is reported too.

  The state is that of PR\&R together with the predecessors stored with the stack keys
  and the cache. Without eager relaxations, the tentative distance of an unsettled
  vertex is no longer the best relaxation from a settled vertex, only \<^emph>\<open>some\<close>
  relaxation from a settled vertex (\<open>inv_distance_dp\<close>); Report makes it exact for the
  target, by relaxing the last edge of its selected path.

  Report is proved for a set \<open>A\<close> of sources as in theory \<open>PRR_Bulldoze\<close>, so that the
  proof also serves the combination with the Bulldoze variation.
\<close>

record dp_aux =
  stack_pred :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  cache :: "nat \<Rightarrow> (nat \<times> nat) option"

type_synonym 'w dp_state = "'w prr_state \<times> dp_aux"

text \<open>Optional keys with \<open>None\<close> as \<open>\<infinity>\<close>.\<close>
definition opt_less :: "'a::order option \<Rightarrow> 'a option \<Rightarrow> bool" where
  "opt_less a b = (case a of None \<Rightarrow> False | Some a \<Rightarrow> (case b of None \<Rightarrow> True | Some b \<Rightarrow> a < b))"

definition opt_le :: "'a::order option \<Rightarrow> 'a option \<Rightarrow> bool" where
  "opt_le a b = (case b of None \<Rightarrow> True | Some b \<Rightarrow> (case a of None \<Rightarrow> False | Some a \<Rightarrow> a \<le> b))"

lemma opt_less_simps[simp]:
  "opt_less None c = False" "opt_less (Some a) None = True" "opt_less (Some a) (Some b) = (a < b)"
  by (auto simp: opt_less_def)

lemma opt_le_simps[simp]:
  "opt_le c None" "opt_le None (Some b) = False" "opt_le (Some a) (Some b) = (a \<le> b)" "opt_le c c"
  by (auto simp: opt_le_def split: option.splits)

lemma opt_le_trans: "opt_le a b \<Longrightarrow> opt_le b c \<Longrightarrow> opt_le a c"
  by (auto simp: opt_le_def split: option.splits)

context prr_algo
begin

subsection \<open>Elementary steps\<close>

text \<open>\<open>Settle\<close> without relaxations.\<close>
definition settle_dp :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "settle_dp s x st = pop_settled s (settle_mark s x st)"

definition top_key_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> ('w dist_pair \<times> nat \<times> nat) option" where
  "top_key_dp X s = (case stack (fst X) s of [] \<Rightarrow> None | v # _ \<Rightarrow> Some (stack_key (fst X) s v, v, stack_pred (snd X) s v))"

text \<open>\<open>Offer\<close> with the key \<open>(D[s,t], t, P[s,t])\<close>.\<close>
definition offer_dp :: "nat \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "offer_dp s t X = (case X of (st, a) \<Rightarrow> if settled st s t then X else
     (case distance st s t of None \<Rightarrow> X | Some d \<Rightarrow>
        if opt_less (Some (d, t, parent st s t)) (top_key_dp X s) then
          (st\<lparr>stack := (stack st)(s := t # removeAll t (stack st s)), stack_key := update2 (stack_key st) s t d,
              queue := (if s \<in> set (queue st) then queue st else s # queue st)\<rparr>,
           a\<lparr>stack_pred := update2 (stack_pred a) s t (parent st s t)\<rparr>)
        else X))"

text \<open>\<open>Try[Q](s, x, t, e)\<close> (Algorithm 5): if \<open>x\<close> is settled from \<open>s\<close> and \<open>t\<close> is not, relax
  \<open>(x,t)\<close> unless the cache of the reporting edge \<open>e\<close> shows it was relaxed already, then
  offer \<open>t\<close>. Additional Report passes no edge.\<close>
definition try_dp :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "try_dp s x t e X = (case X of (st, a) \<Rightarrow> if \<not> settled st s x \<or> settled st s t then X else
     offer_dp s t (if e \<noteq> None \<and> cache a (the e) = Some (x, t) then X
       else (relax s x t st, case e of None \<Rightarrow> a | Some e' \<Rightarrow> a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>)))"

text \<open>Initial Report for edge \<open>e = (s,u)\<close> has found the candidate \<open>t\<close>.\<close>
definition deliver_dp :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "deliver_dp e s u t X = (if t = u then try_dp s s u (Some e) X else try_dp s (parent (fst X) u t) t (Some e) X)"

definition initial_report_dp_on :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "initial_report_dp_on A e X = (case X of (st, a) \<Rightarrow> let s = fst (es!e); u = snd (es!e) in
     if \<not> A s then X else
     let p = skip_settled st s u (edge_pointer st e); st1 = st\<lparr>edge_pointer := (edge_pointer st)(e := p)\<rparr> in
     if p < length (settled_order st u) then deliver_dp e s u (settled_order st u ! p) (st1, a)
     else if stack st u \<noteq> [] then deliver_dp e s u (hd (stack st u)) (st1, a) else (st1, a))"

definition additional_report_step_dp_on :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "additional_report_step_dp_on A X = (case X of (st, a) \<Rightarrow> let u = hd (queue st); st1 = st\<lparr>queue := tl (queue st)\<rparr>;
     t = hd (stack st u); x = parent st u t in
     fold (\<lambda>s. try_dp s x t None) (filter A (sources_via st x u)) (st1, a))"

definition report_dp_on :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "report_dp_on A X = while (\<lambda>X. queue (fst X) \<noteq> []) (additional_report_step_dp_on A) (fold (initial_report_dp_on A) [0..<m] X)"


subsection \<open>Invariants\<close>

text \<open>A tentative distance of an unsettled vertex is a relaxation from a settled vertex,
  recorded with that vertex as predecessor.\<close>
definition inv_distance_dp :: "'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_distance_dp st v \<longleftrightarrow>
    (\<forall>z\<in>set (settled_order st v). distance st v z = \<delta> v z \<and> (z \<noteq> v \<longrightarrow> parent st v z = tree_parent v z \<and> first_hop st v z = tree_first_hop v z))
  \<and> (\<forall>z. z \<notin> set (settled_order st v) \<longrightarrow> distance st v z \<noteq> None \<longrightarrow>
       parent st v z \<in> set (settled_order st v) \<and> (parent st v z, z) \<in> set es
       \<and> distance st v z = Some (the (\<delta> v (parent st v z)) \<oplus> edge_dist_pair (parent st v z) z)
       \<and> first_hop st v z = (if parent st v z = v then z else tree_first_hop v (parent st v z)))"

definition inv_stack_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_stack_dp X v \<longleftrightarrow> (let st = fst X; a = snd X in distinct (stack st v)
    \<and> sorted_wrt (\<lambda>p q. (stack_key st v p, p, stack_pred a v p) < (stack_key st v q, q, stack_pred a v q)) (stack st v)
    \<and> (\<forall>z\<in>set (stack st v). z < n \<and> (\<not> settled st v z \<longrightarrow> distance st v z \<noteq> None
         \<and> (the (distance st v z), parent st v z) \<le> (stack_key st v z, stack_pred a v z)))
    \<and> (stack st v \<noteq> [] \<longrightarrow> \<not> settled st v (hd (stack st v))))"

definition inv_cache :: "'w dp_state \<Rightarrow> bool" where
  "inv_cache X \<longleftrightarrow> (\<forall>e<m. \<forall>x t. cache (snd X) e = Some (x, t) \<longrightarrow>
     (let s = fst (es!e); st = fst X in x \<in> set (settled_order st s) \<and> (x, t) \<in> set es
      \<and> (\<not> settled st s t \<longrightarrow> distance st s t \<noteq> None
           \<and> (the (distance st s t), parent st s t) \<le> (the (\<delta> s x) \<oplus> edge_dist_pair x t, x))))"

definition inv_queue_dp :: "'w dp_state \<Rightarrow> bool" where
  "inv_queue_dp X \<longleftrightarrow> (let st = fst X in distinct (queue st) \<and> (\<forall>u\<in>set (queue st). u < n \<and> stack st u \<noteq> []
     \<and> distance st u (hd (stack st u)) = Some (stack_key st u (hd (stack st u)))
     \<and> parent st u (hd (stack st u)) = stack_pred (snd X) u (hd (stack st u))))"

definition inv_row_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_row_dp X v \<longleftrightarrow> inv_settled_order (length (settled_order (fst X) v)) (fst X) v \<and> inv_distance_dp (fst X) v
     \<and> inv_stack_dp X v \<and> v \<in> set (settled_order (fst X) v)"

text \<open>\<open>v\<close> is \<^emph>\<open>top_le_target\<close> when the top of \<open>H[v]\<close> is at most the exact key of its target.\<close>
definition target_key :: "'w prr_state \<Rightarrow> nat \<Rightarrow> 'w dist_pair \<times> nat \<times> nat" where
  "target_key st v = (let t = next_target st v in (the (\<delta> v t), t, tree_parent v t))"

definition top_le_target_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> bool" where
  "top_le_target_dp X v \<longleftrightarrow> opt_le (top_key_dp X v) (Some (target_key (fst X) v))"

definition obligation_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> bool" where
  "obligation_dp X v \<longleftrightarrow> (let st = fst X; t = next_target st v; u = tree_first_hop v t in
     (t \<in> set (settled_order st u) \<longrightarrow> top_le_target_dp X v)
     \<and> (t \<notin> set (settled_order st u) \<longrightarrow> top_le_target_dp X v \<or> \<not> top_le_target_dp X u \<or> u \<in> set (queue st)))"

definition inv_report_dp_on :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> bool" where
  "inv_report_dp_on A j X \<longleftrightarrow> (\<forall>v<n. inv_row_dp X v) \<and> inv_sources_via (fst X) \<and> inv_edge_pointer (fst X)
     \<and> inv_outside (fst X) \<and> inv_cache X \<and> inv_queue_dp X \<and> report_set A (fst X)
     \<and> (\<forall>e<j. \<forall>v<n. A v \<longrightarrow> unsettled (fst X) v \<noteq> {} \<longrightarrow> es!e = (v, tree_first_hop v (next_target (fst X) v)) \<longrightarrow> obligation_dp X v)"

text \<open>The invariant between Reports: rows, and an empty queue.\<close>
definition inv_rows_dp :: "'w dp_state \<Rightarrow> bool" where
  "inv_rows_dp X \<longleftrightarrow> (\<forall>v<n. inv_row_dp X v) \<and> inv_sources_via (fst X) \<and> inv_edge_pointer (fst X) \<and> inv_outside (fst X)
     \<and> inv_cache X \<and> queue (fst X) = []"

lemma inv_rows_report_dp_on: "inv_rows_dp X \<Longrightarrow> report_set A (fst X) \<Longrightarrow> inv_report_dp_on A 0 X"
  by (simp add: inv_rows_dp_def inv_report_dp_on_def inv_queue_dp_def)

lemma inv_row_dp_D:
  assumes "inv_row_dp X v"
  shows "inv_settled_order (length (settled_order (fst X) v)) (fst X) v" "inv_distance_dp (fst X) v" "inv_stack_dp X v"
    "length (settled_order (fst X) v) \<ge> 1" "v \<in> set (settled_order (fst X) v)"
  using assms length_pos_if_in_set[of v "settled_order (fst X) v"] by (auto simp: inv_row_dp_def Suc_le_eq)


subsection \<open>Tentative distances are upper bounds\<close>

text \<open>A relaxation from a settled vertex is at least the true distance pair with the
  selected predecessor.\<close>
lemma candidate_lower:
  assumes L: "set Lv \<subseteq> reachable_set v" and x: "x \<in> set Lv" and e: "(x, z) \<in> set es"
  shows "reachable v z" "the (\<delta> v z) < the (\<delta> v x) \<oplus> edge_dist_pair x z
     \<or> (the (\<delta> v z) = the (\<delta> v x) \<oplus> edge_dist_pair x z \<and> tree_parent v z \<le> x \<and> z \<noteq> v)"
proof -
  have sub: "set [x] \<subseteq> reachable_set v" using L x by auto
  have r: "relax_min [x] v z = Some (the (\<delta> v x) \<oplus> edge_dist_pair x z, x)"
    using e by (simp add: relax_min_def relax_candidates_def)
  show "reachable v z" using relax_min_lower(1)[OF sub r] .
  show "the (\<delta> v z) < the (\<delta> v x) \<oplus> edge_dist_pair x z
     \<or> (the (\<delta> v z) = the (\<delta> v x) \<oplus> edge_dist_pair x z \<and> tree_parent v z \<le> x \<and> z \<noteq> v)"
    using relax_min_lower(4)[OF sub r] .
qed

lemma distance_dp_lower:
  assumes L: "inv_settled_order k st v" and DS: "inv_distance_dp st v" and z: "z \<notin> set (settled_order st v)"
    and D: "distance st v z \<noteq> None"
  shows "reachable v z" "(the (\<delta> v z), tree_parent v z) \<le> (the (distance st v z), parent st v z)"
    "the (\<delta> v z) \<le> the (distance st v z)"
proof -
  have sub: "set (settled_order st v) \<subseteq> reachable_set v" using L by (simp add: inv_settled_order_def)
  have P: "parent st v z \<in> set (settled_order st v)" "(parent st v z, z) \<in> set es"
    "distance st v z = Some (the (\<delta> v (parent st v z)) \<oplus> edge_dist_pair (parent st v z) z)"
    using DS z D by (auto simp: inv_distance_dp_def)
  note C = candidate_lower[OF sub P(1,2)]
  show "reachable v z" by (fact C(1))
  show "(the (\<delta> v z), tree_parent v z) \<le> (the (distance st v z), parent st v z)"
    using C(2) P(3) by (auto simp: key_le_iff less_eq_prod_def)
  show "the (\<delta> v z) \<le> the (distance st v z)" using C(2) P(3) by auto
qed

subsection \<open>Offer and Try\<close>

lemma offer_dp_cases:
  obtains (nop) "offer_dp s t X = X"
  | (push) d where "\<not> settled (fst X) s t" "distance (fst X) s t = Some d"
      "opt_less (Some (d, t, parent (fst X) s t)) (top_key_dp X s)"
      "offer_dp s t X = ((fst X)\<lparr>stack := (stack (fst X))(s := t # removeAll t (stack (fst X) s)),
         stack_key := update2 (stack_key (fst X)) s t d,
         queue := (if s \<in> set (queue (fst X)) then queue (fst X) else s # queue (fst X))\<rparr>,
         (snd X)\<lparr>stack_pred := update2 (stack_pred (snd X)) s t (parent (fst X) s t)\<rparr>)"
proof (cases "\<not> settled (fst X) s t \<and> distance (fst X) s t \<noteq> None
    \<and> opt_less (Some (the (distance (fst X) s t), t, parent (fst X) s t)) (top_key_dp X s)")
  case True
  then obtain d where d: "distance (fst X) s t = Some d" by auto
  show thesis by (rule that(2)[of d]) (use True d in \<open>auto simp: offer_dp_def split: prod.splits\<close>)
next
  case False
  show thesis by (rule that(1)) (use False in \<open>auto simp: offer_dp_def split: option.splits prod.splits\<close>)
qed

lemma offer_dp_frame:
  "settled (fst (offer_dp s t X)) = settled (fst X)" "settled_order (fst (offer_dp s t X)) = settled_order (fst X)"
  "distance (fst (offer_dp s t X)) = distance (fst X)" "parent (fst (offer_dp s t X)) = parent (fst X)"
  "first_hop (fst (offer_dp s t X)) = first_hop (fst X)" "sources_via (fst (offer_dp s t X)) = sources_via (fst X)"
  "edge_pointer (fst (offer_dp s t X)) = edge_pointer (fst X)" "cache (snd (offer_dp s t X)) = cache (snd X)"
  "v \<noteq> s \<Longrightarrow> stack (fst (offer_dp s t X)) v = stack (fst X) v"
  by (cases rule: offer_dp_cases[of s t X]; simp)+

lemma offer_dp_top_key_other: "v \<noteq> s \<Longrightarrow> top_key_dp (offer_dp s t X) v = top_key_dp X v"
  by (cases rule: offer_dp_cases[of s t X]) (auto simp: top_key_dp_def split: list.splits)

lemma offer_dp_inv_stack:
  assumes H: "inv_stack_dp X v" and t: "t < n"
  shows "inv_stack_dp (offer_dp s t X) v"
proof (cases rule: offer_dp_cases[of s t X])
  case nop then show ?thesis using H by simp
next
  case (push d)
  show ?thesis
  proof (cases "v = s")
    case False then show ?thesis using H push(4) by (simp add: inv_stack_dp_def Let_def)
  next
    case [simp]: True
    let ?st = "fst X" and ?a = "snd X"
    let ?H = "stack ?st s" and ?K = "stack_key ?st s" and ?P = "stack_pred ?a s"
    let ?K' = "(stack_key ?st s)(t := d)" and ?P' = "(stack_pred ?a s)(t := parent ?st s t)"
    have Hs: "distinct ?H" "sorted_wrt (\<lambda>p q. (?K p, p, ?P p) < (?K q, q, ?P q)) ?H"
      "\<forall>z\<in>set ?H. z < n \<and> (\<not> settled ?st s z \<longrightarrow> distance ?st s z \<noteq> None
         \<and> (the (distance ?st s z), parent ?st s z) \<le> (?K z, ?P z))"
      using H by (auto simp: inv_stack_dp_def Let_def)
    have below: "(d, t, parent ?st s t) < (?K y, y, ?P y)" if yin: "y \<in> set ?H" for y
    proof -
      obtain h hs where hh: "?H = h # hs" using yin by (cases ?H) auto
      have "(d, t, parent ?st s t) < (?K h, h, ?P h)" using push(3) hh by (simp add: top_key_dp_def)
      also have "(?K h, h, ?P h) \<le> (?K y, y, ?P y)" using Hs(2) yin hh by (auto simp: le_less)
      finally show ?thesis .
    qed
    have s1: "sorted_wrt (\<lambda>p q. (?K p, p, ?P p) < (?K q, q, ?P q)) (removeAll t ?H)"
      using Hs(2) by (simp add: removeAll_filter_not_eq sorted_wrt_filter)
    have s2: "sorted_wrt (\<lambda>p q. (?K' p, p, ?P' p) < (?K' q, q, ?P' q)) (removeAll t ?H)"
      by (rule sorted_wrt_mono_rel[OF _ s1]) auto
    have s3: "sorted_wrt (\<lambda>p q. (?K' p, p, ?P' p) < (?K' q, q, ?P' q)) (t # removeAll t ?H)"
      using s2 below by auto
    show ?thesis using push(1,2,4) Hs(1,3) s3 t
      by (auto simp: inv_stack_dp_def Let_def distinct_removeAll)
  qed
qed

lemma offer_dp_inv_queue:
  assumes Q: "inv_queue_dp X" and s: "s < n"
  shows "inv_queue_dp (offer_dp s t X)"
proof (cases rule: offer_dp_cases[of s t X])
  case nop then show ?thesis using Q by simp
next
  case (push d)
  show ?thesis using Q s push(2,4) by (auto simp: inv_queue_dp_def Let_def)
qed

lemma offer_dp_Q_mono: "set (queue (fst X)) \<subseteq> set (queue (fst (offer_dp s t X)))"
  by (cases rule: offer_dp_cases[of s t X]) auto

lemma offer_dp_top_key_mono: "opt_le (top_key_dp (offer_dp s t X) v) (top_key_dp X v)"
proof (cases rule: offer_dp_cases[of s t X])
  case nop then show ?thesis by simp
next
  case (push d)
  then show ?thesis
    by (cases "top_key_dp X s") (auto simp: top_key_dp_def opt_le_def less_imp_le split: list.splits if_splits)
qed

lemma offer_dp_top_key_changed:
  assumes ch: "top_key_dp (offer_dp s t X) v \<noteq> top_key_dp X v"
  shows "v \<in> set (queue (fst (offer_dp s t X)))"
proof (cases rule: offer_dp_cases[of s t X])
  case nop then show ?thesis using ch by simp
next
  case (push d)
  show ?thesis
  proof (cases "v = s")
    case True then show ?thesis using push(4) by simp
  next
    case False then show ?thesis using ch offer_dp_top_key_other by blast
  qed
qed

lemma offer_dp_top_key_le:
  assumes "\<not> settled (fst X) s t" "distance (fst X) s t = Some d"
  shows "opt_le (top_key_dp (offer_dp s t X) s) (Some (d, t, parent (fst X) s t))"
proof (cases "opt_less (Some (d, t, parent (fst X) s t)) (top_key_dp X s)")
  case True
  then have "top_key_dp (offer_dp s t X) s = Some (d, t, parent (fst X) s t)"
    using assms by (cases X) (simp add: offer_dp_def top_key_dp_def)
  then show ?thesis by simp
next
  case False
  then have o: "offer_dp s t X = X" using assms by (cases X) (simp add: offer_dp_def)
  from False obtain k where "top_key_dp X s = Some k" "k \<le> (d, t, parent (fst X) s t)"
    by (cases "top_key_dp X s") (auto simp: not_less)
  then show ?thesis using o by simp
qed

text \<open>A sequence of these steps only lowers stack tops, only adds to \<open>Q\<close>, and every
  source whose top changed is in \<open>Q\<close> afterwards; it may lower tentative distances.\<close>
definition mono_step_dp :: "'w dp_state \<Rightarrow> 'w dp_state \<Rightarrow> bool" where
  "mono_step_dp X X' \<longleftrightarrow> settled (fst X') = settled (fst X) \<and> settled_order (fst X') = settled_order (fst X)
     \<and> sources_via (fst X') = sources_via (fst X)
     \<and> (\<forall>v. opt_le (top_key_dp X' v) (top_key_dp X v)) \<and> set (queue (fst X)) \<subseteq> set (queue (fst X'))
     \<and> (\<forall>v. top_key_dp X' v \<noteq> top_key_dp X v \<longrightarrow> v \<in> set (queue (fst X')))"

lemma mono_step_dp_refl[simp]: "mono_step_dp X X"
  by (simp add: mono_step_dp_def)

lemma mono_step_dp_trans: "mono_step_dp X1 X2 \<Longrightarrow> mono_step_dp X2 X3 \<Longrightarrow> mono_step_dp X1 X3"
  unfolding mono_step_dp_def by (metis (no_types, lifting) opt_le_trans subset_trans subsetD)

lemma mono_step_dp_offer: "mono_step_dp X (offer_dp s t X)"
  unfolding mono_step_dp_def using offer_dp_frame offer_dp_top_key_mono offer_dp_Q_mono offer_dp_top_key_changed by auto

lemma relax_frame:
  "settled (relax s x t st) = settled st" "settled_order (relax s x t st) = settled_order st"
  "sources_via (relax s x t st) = sources_via st" "stack (relax s x t st) = stack st"
  "stack_key (relax s x t st) = stack_key st" "queue (relax s x t st) = queue st"
  "edge_pointer (relax s x t st) = edge_pointer st"
  by (simp_all add: relax_def Let_def)

lemma top_key_dp_relax: "top_key_dp (relax s x t st, a) = top_key_dp (st, a)"
  by (rule ext) (auto simp: top_key_dp_def relax_def Let_def split: list.splits)

lemma top_key_dp_cache: "top_key_dp (st, a\<lparr>cache := c\<rparr>) = top_key_dp (st, a)"
  by (rule ext) (simp add: top_key_dp_def split: list.splits)

lemma mono_step_dp_relax: "mono_step_dp (st, a) (relax s x t st, a\<lparr>cache := c\<rparr>)"
  by (simp add: mono_step_dp_def relax_frame top_key_dp_relax top_key_dp_cache fun_eq_iff)

lemma mono_step_dp_relax': "mono_step_dp (st, a) (relax s x t st, a)"
  by (simp add: mono_step_dp_def relax_frame top_key_dp_relax)

lemma mono_step_dp_try: "mono_step_dp X (try_dp s x t e X)"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  have m1: "mono_step_dp X (if e \<noteq> None \<and> cache a (the e) = Some (x, t) then X
       else (relax s x t st, case e of None \<Rightarrow> a | Some e' \<Rightarrow> a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>))"
    using mono_step_dp_relax mono_step_dp_relax' by (auto simp: X split: option.splits)
  then show ?thesis unfolding try_dp_def X by (auto intro: mono_step_dp_trans[OF _ mono_step_dp_offer])
qed

lemma mono_step_dp_fold_try: "mono_step_dp X (fold (\<lambda>s. try_dp s x t e) ss X)"
proof (induction ss arbitrary: X)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  then show ?case using mono_step_dp_trans[OF mono_step_dp_try[of X a x t e] Cons.IH[of "try_dp a x t e X"]] by simp
qed

lemma mono_step_dp_ptr: "mono_step_dp (st, a) (st\<lparr>edge_pointer := p\<rparr>, a)"
  by (simp add: mono_step_dp_def top_key_dp_def split: list.splits)

lemma mono_step_dp_next_target: "mono_step_dp X X' \<Longrightarrow> next_target (fst X') = next_target (fst X) \<and> unsettled (fst X') = unsettled (fst X)"
  by (simp add: mono_step_dp_def)

lemma target_key_same: "settled st' = settled st \<Longrightarrow> target_key st' = target_key st"
  by (rule ext) (simp add: target_key_def)

lemma mono_step_dp_top_le_target:
  assumes M: "mono_step_dp X X'" and T: "top_le_target_dp X v"
  shows "top_le_target_dp X' v"
proof -
  have tk: "target_key (fst X') = target_key (fst X)" using M target_key_same[of "fst X'" "fst X"] by (simp add: mono_step_dp_def)
  have "opt_le (top_key_dp X' v) (top_key_dp X v)" using M by (simp add: mono_step_dp_def)
  then show ?thesis using T tk opt_le_trans unfolding top_le_target_dp_def by metis
qed

lemma mono_step_dp_obligation:
  assumes M: "mono_step_dp X X'" and O: "obligation_dp X v"
  shows "obligation_dp X' v"
proof -
  have eq: "next_target (fst X') = next_target (fst X)" "settled_order (fst X') = settled_order (fst X)"
    using M by (auto simp: mono_step_dp_def)
  have Q: "set (queue (fst X)) \<subseteq> set (queue (fst X'))" using M by (simp add: mono_step_dp_def)
  have G: "top_le_target_dp X z \<Longrightarrow> top_le_target_dp X' z" for z using mono_step_dp_top_le_target[OF M] .
  have tk: "target_key (fst X') = target_key (fst X)" using M target_key_same[of "fst X'" "fst X"] by (simp add: mono_step_dp_def)
  have NG: "\<not> top_le_target_dp X z \<Longrightarrow> \<not> top_le_target_dp X' z \<or> z \<in> set (queue (fst X'))" for z
  proof -
    assume "\<not> top_le_target_dp X z"
    then show ?thesis
    proof (cases "top_key_dp X' z = top_key_dp X z")
      case True then show ?thesis using \<open>\<not> top_le_target_dp X z\<close> tk by (simp add: top_le_target_dp_def)
    next
      case False then show ?thesis using M by (auto simp: mono_step_dp_def)
    qed
  qed
  show ?thesis using O unfolding obligation_dp_def Let_def eq
    using G NG Q by blast
qed


subsection \<open>Relaxing a reported edge\<close>

text \<open>The tentative entry of \<open>t\<close> after relaxing \<open>(x,t)\<close> from a settled \<open>x\<close>.\<close>
lemma relax_dp_entry:
  fixes x :: nat
  assumes "\<not> settled st s t"
  defines "c \<equiv> the (distance st s x) \<oplus> edge_dist_pair x t"
  shows "distance (relax s x t st) s t \<noteq> None"
    "(the (distance (relax s x t st) s t), parent (relax s x t st) s t) \<le> (c, x)"
    "distance st s t \<noteq> None \<Longrightarrow> (the (distance (relax s x t st) s t), parent (relax s x t st) s t) \<le> (the (distance st s t), parent st s t)"
    "distance (relax s x t st) s t = distance st s t \<and> parent (relax s x t st) s t = parent st s t \<and> first_hop (relax s x t st) s t = first_hop st s t
     \<or> (distance (relax s x t st) s t = Some c \<and> parent (relax s x t st) s t = x \<and> first_hop (relax s x t st) s t = (if s = x then t else first_hop st s x))"
  using assms by (auto simp: relax_def Let_def less_imp_le not_less)

lemma relax_dp_other: "z \<noteq> t \<or> v \<noteq> s \<Longrightarrow> entry (relax s x t st) v z = entry st v z"
  by (auto simp: relax_def Let_def)

lemma relax_inv_distance_dp:
  assumes DS: "inv_distance_dp st s" and L: "inv_settled_order k st s" and x: "x \<in> set (settled_order st s)" and e: "(x, t) \<in> set es"
    and xs: "s \<in> set (settled_order st s)"
  shows "inv_distance_dp (relax s x t st) s"
proof (cases "settled st s t")
  case True then show ?thesis using DS by (simp add: relax_def)
next
  case False
  have tL: "t \<notin> set (settled_order st s)" using False inv_settled_order_settled[OF L] by simp
  have Dx: "distance st s x = \<delta> s x" using DS x by (auto simp: inv_distance_dp_def)
  have rx: "reachable s x" using L x by (auto simp: inv_settled_order_def)
  have Sx: "x \<noteq> s \<Longrightarrow> first_hop st s x = tree_first_hop s x" using DS x by (auto simp: inv_distance_dp_def)
  note RE = relax_dp_entry[OF False, where x=x]
  have SO: "settled_order (relax s x t st) = settled_order st" by (simp add: relax_frame)
  have A: "\<forall>z\<in>set (settled_order st s). distance (relax s x t st) s z = \<delta> s z
      \<and> (z \<noteq> s \<longrightarrow> parent (relax s x t st) s z = tree_parent s z \<and> first_hop (relax s x t st) s z = tree_first_hop s z)"
  proof
    fix z assume zL: "z \<in> set (settled_order st s)"
    then have "z \<noteq> t" using tL by auto
    then show "distance (relax s x t st) s z = \<delta> s z \<and> (z \<noteq> s \<longrightarrow> parent (relax s x t st) s z = tree_parent s z \<and> first_hop (relax s x t st) s z = tree_first_hop s z)"
      using DS zL relax_dp_other[of z t s s x st] by (auto simp: inv_distance_dp_def)
  qed
  have B: "\<forall>z. z \<notin> set (settled_order st s) \<longrightarrow> distance (relax s x t st) s z \<noteq> None \<longrightarrow>
       parent (relax s x t st) s z \<in> set (settled_order st s) \<and> (parent (relax s x t st) s z, z) \<in> set es
       \<and> distance (relax s x t st) s z = Some (the (\<delta> s (parent (relax s x t st) s z)) \<oplus> edge_dist_pair (parent (relax s x t st) s z) z)
       \<and> first_hop (relax s x t st) s z = (if parent (relax s x t st) s z = s then z else tree_first_hop s (parent (relax s x t st) s z))"
  proof (intro allI impI)
    fix z assume z: "z \<notin> set (settled_order st s)" and D: "distance (relax s x t st) s z \<noteq> None"
    show "parent (relax s x t st) s z \<in> set (settled_order st s) \<and> (parent (relax s x t st) s z, z) \<in> set es
       \<and> distance (relax s x t st) s z = Some (the (\<delta> s (parent (relax s x t st) s z)) \<oplus> edge_dist_pair (parent (relax s x t st) s z) z)
       \<and> first_hop (relax s x t st) s z = (if parent (relax s x t st) s z = s then z else tree_first_hop s (parent (relax s x t st) s z))"
    proof (cases "z = t")
      case False
      then show ?thesis using DS z D relax_dp_other[of z t s s x st] by (auto simp: inv_distance_dp_def)
    next
      case True
      show ?thesis using RE(4)
      proof
        assume "distance (relax s x t st) s t = distance st s t \<and> parent (relax s x t st) s t = parent st s t \<and> first_hop (relax s x t st) s t = first_hop st s t"
        then show ?thesis using DS z D True by (auto simp: inv_distance_dp_def)
      next
        assume "distance (relax s x t st) s t = Some (the (distance st s x) \<oplus> edge_dist_pair x t) \<and> parent (relax s x t st) s t = x
          \<and> first_hop (relax s x t st) s t = (if s = x then t else first_hop st s x)"
        then show ?thesis using True x e Dx Sx by auto
      qed
    qed
  qed
  show ?thesis unfolding inv_distance_dp_def SO using A B by blast
qed

lemma lex_pair_le: "((a::'a::linorder), (b::'b::linorder)) \<le> (c, d) \<longleftrightarrow> a < c \<or> (a = c \<and> b \<le> d)"
  by (auto simp: less_eq_prod_def)

lemma lex_mid_le: "((a::'a::linorder), (t::'b::linorder), (b::'c::linorder)) \<le> (c, t, d) \<longleftrightarrow> (a, b) \<le> (c, d)"
  by (auto simp: less_eq_prod_def less_prod_def)

text \<open>The tentative entries of a row before and after a relaxation, as needed to show
  that Offer restores the queue invariant.\<close>
definition lowered_at :: "nat \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "lowered_at s t st st' \<longleftrightarrow> settled st' = settled st \<and> settled_order st' = settled_order st \<and> stack st' = stack st
     \<and> stack_key st' = stack_key st \<and> queue st' = queue st \<and> sources_via st' = sources_via st \<and> edge_pointer st' = edge_pointer st
     \<and> (\<forall>v z. (v \<noteq> s \<or> z \<noteq> t) \<longrightarrow> entry st' v z = entry st v z)
     \<and> distance st' s t \<noteq> None
     \<and> (distance st s t \<noteq> None \<longrightarrow> (the (distance st' s t), parent st' s t) \<le> (the (distance st s t), parent st s t))"

lemma relax_lowered:
  assumes "\<not> settled st s t"
  shows "lowered_at s t st (relax s x t st)"
  using relax_dp_entry[OF assms, where x=x] relax_dp_other[of _ t _ s x st]
  by (auto simp: lowered_at_def relax_frame)

lemma offer_dp_restores_queue:
  assumes Q: "inv_queue_dp (st, a)" and Lw: "lowered_at s t st st'" and s: "s < n" and ns: "\<not> settled st s t"
  shows "inv_queue_dp (offer_dp s t (st', a))"
proof -
  have fr: "settled st' = settled st" "stack st' = stack st" "stack_key st' = stack_key st" "queue st' = queue st"
    "\<And>v z. v \<noteq> s \<or> z \<noteq> t \<Longrightarrow> distance st' v z = distance st v z \<and> parent st' v z = parent st v z"
    "distance st' s t \<noteq> None"
    "distance st s t \<noteq> None \<Longrightarrow> (the (distance st' s t), parent st' s t) \<le> (the (distance st s t), parent st s t)"
    using Lw by (auto simp: lowered_at_def)
  have Qs: "distinct (queue st)" "\<And>u. u \<in> set (queue st) \<Longrightarrow> u < n \<and> stack st u \<noteq> []
     \<and> distance st u (hd (stack st u)) = Some (stack_key st u (hd (stack st u)))
     \<and> parent st u (hd (stack st u)) = stack_pred a u (hd (stack st u))"
    using Q by (auto simp: inv_queue_dp_def)
  obtain d where d: "distance st' s t = Some d" using fr(6) by auto
  have ns': "\<not> settled st' s t" using ns fr(1) by simp
  show ?thesis
  proof (cases "opt_less (Some (d, t, parent st' s t)) (top_key_dp (st', a) s)")
    case True
    have res: "offer_dp s t (st', a) = (st'\<lparr>stack := (stack st')(s := t # removeAll t (stack st' s)), stack_key := update2 (stack_key st') s t d,
              queue := (if s \<in> set (queue st') then queue st' else s # queue st')\<rparr>,
           a\<lparr>stack_pred := update2 (stack_pred a) s t (parent st' s t)\<rparr>)"
      using True d ns' by (simp add: offer_dp_def)
    show ?thesis unfolding res using d Qs fr s by (auto simp: inv_queue_dp_def)
  next
    case False
    have res: "offer_dp s t (st', a) = (st', a)" using False d ns' by (simp add: offer_dp_def)
    have "u < n \<and> stack st' u \<noteq> [] \<and> distance st' u (hd (stack st' u)) = Some (stack_key st' u (hd (stack st' u)))
       \<and> parent st' u (hd (stack st' u)) = stack_pred a u (hd (stack st' u))" if u: "u \<in> set (queue st')" for u
    proof -
      have uq: "u \<in> set (queue st)" using u fr(4) by simp
      note QU = Qs(2)[OF uq]
      show ?thesis
      proof (cases "u = s \<and> hd (stack st u) = t")
        case False
        then show ?thesis using QU fr by auto
      next
        case True
        then have [simp]: "u = s" and ht: "hd (stack st s) = t" by auto
        have tk: "top_key_dp (st', a) s = Some (stack_key st s t, t, stack_pred a s t)"
          using QU ht fr(2,3) by (cases "stack st s") (auto simp: top_key_dp_def)
        have old: "(the (distance st s t), parent st s t) = (stack_key st s t, stack_pred a s t)" using QU ht by simp
        have le: "(the (distance st' s t), parent st' s t) \<le> (stack_key st s t, stack_pred a s t)"
          using fr(7) QU ht old by simp
        have "\<not> (d, t, parent st' s t) < (stack_key st s t, t, stack_pred a s t)" using False tk by simp
        then have ge3: "(stack_key st s t, t, stack_pred a s t) \<le> (d, t, parent st' s t)" by (rule leI)
        have ge: "(stack_key st s t, stack_pred a s t) \<le> (the (distance st' s t), parent st' s t)"
          using ge3 d by (simp add: lex_mid_le)
        have "(the (distance st' s t), parent st' s t) = (stack_key st s t, stack_pred a s t)"
          using le ge by (rule antisym)
        then show ?thesis using QU ht fr(2,3,6) by auto
      qed
    qed
    then show ?thesis unfolding res using Qs(1) fr(4) by (simp add: inv_queue_dp_def)
  qed
qed

text \<open>\<open>Try\<close> keeps all invariants. The reporting edge, if any, starts at \<open>s\<close>.\<close>
definition try_edge_ok :: "nat \<Rightarrow> nat option \<Rightarrow> bool" where
  "try_edge_ok s e \<longleftrightarrow> (case e of None \<Rightarrow> True | Some e' \<Rightarrow> e' < m \<and> fst (es!e') = s)"

lemma try_dp_cases:
  obtains (skip) "try_dp s x t e X = X"
  | (go) Y where "try_dp s x t e X = offer_dp s t Y" "fst Y = fst X \<or> fst Y = relax s x t (fst X)"
      "stack_pred (snd Y) = stack_pred (snd X)"
proof (cases "\<not> settled (fst X) s x \<or> settled (fst X) s t")
  case True then show thesis using that(1) by (cases X) (simp add: try_dp_def)
next
  case False
  obtain st a where X: "X = (st, a)" by (cases X)
  define Y where "Y = (if e \<noteq> None \<and> cache a (the e) = Some (x, t) then X
     else (relax s x t st, case e of None \<Rightarrow> a | Some e' \<Rightarrow> a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>))"
  have "try_dp s x t e X = offer_dp s t Y" using False by (simp add: try_dp_def X Y_def)
  moreover have "fst Y = fst X \<or> fst Y = relax s x t (fst X)" by (simp add: Y_def X)
  moreover have "stack_pred (snd Y) = stack_pred (snd X)" by (cases e) (simp_all add: Y_def X)
  ultimately show thesis by (rule that(2))
qed

lemma try_dp_frame:
  "settled (fst (try_dp s x t e X)) = settled (fst X)" "settled_order (fst (try_dp s x t e X)) = settled_order (fst X)"
  "sources_via (fst (try_dp s x t e X)) = sources_via (fst X)" "edge_pointer (fst (try_dp s x t e X)) = edge_pointer (fst X)"
  "\<And>v. v \<noteq> s \<Longrightarrow> stack (fst (try_dp s x t e X)) v = stack (fst X) v"
  "\<And>v z. v \<noteq> s \<Longrightarrow> entry (fst (try_dp s x t e X)) v z = entry (fst X) v z"
proof -
  have Yf: "settled (fst Y) = settled (fst X) \<and> settled_order (fst Y) = settled_order (fst X) \<and> sources_via (fst Y) = sources_via (fst X)
      \<and> edge_pointer (fst Y) = edge_pointer (fst X) \<and> stack (fst Y) = stack (fst X)
      \<and> (\<forall>v z. v \<noteq> s \<longrightarrow> entry (fst Y) v z = entry (fst X) v z)"
    if "fst Y = fst X \<or> fst Y = relax s x t (fst X)" for Y
    using that relax_dp_other[of _ t _ s x "fst X"] by (auto simp: relax_frame)
  have "settled (fst (try_dp s x t e X)) = settled (fst X) \<and> settled_order (fst (try_dp s x t e X)) = settled_order (fst X)
      \<and> sources_via (fst (try_dp s x t e X)) = sources_via (fst X) \<and> edge_pointer (fst (try_dp s x t e X)) = edge_pointer (fst X)
      \<and> (\<forall>v. v \<noteq> s \<longrightarrow> stack (fst (try_dp s x t e X)) v = stack (fst X) v)
      \<and> (\<forall>v z. v \<noteq> s \<longrightarrow> entry (fst (try_dp s x t e X)) v z = entry (fst X) v z)"
  proof -
    consider (skip) "try_dp s x t e X = X" | (go) Y where "try_dp s x t e X = offer_dp s t Y" "fst Y = fst X \<or> fst Y = relax s x t (fst X)"
      "stack_pred (snd Y) = stack_pred (snd X)"
      by (rule try_dp_cases)
    then show ?thesis
    proof cases
      case skip then show ?thesis by simp
    next
      case (go Y)
      note F = Yf[OF go(2)]
      show ?thesis unfolding go(1) using F offer_dp_frame[where X=Y and s=s and t=t] by simp
    qed
  qed
  then show "settled (fst (try_dp s x t e X)) = settled (fst X)" "settled_order (fst (try_dp s x t e X)) = settled_order (fst X)"
    "sources_via (fst (try_dp s x t e X)) = sources_via (fst X)" "edge_pointer (fst (try_dp s x t e X)) = edge_pointer (fst X)"
    "\<And>v. v \<noteq> s \<Longrightarrow> stack (fst (try_dp s x t e X)) v = stack (fst X) v"
    "\<And>v z. v \<noteq> s \<Longrightarrow> entry (fst (try_dp s x t e X)) v z = entry (fst X) v z"
    by blast+
qed

lemma try_dp_inv:
  assumes R: "\<And>v. v < n \<Longrightarrow> inv_row_dp X v" and C: "inv_cache X" and Q: "inv_queue_dp X" and s: "s < n"
    and e: "(x, t) \<in> set es" and E: "try_edge_ok s eo"
  shows "\<And>v. v < n \<Longrightarrow> inv_row_dp (try_dp s x t eo X) v" "inv_cache (try_dp s x t eo X)" "inv_queue_dp (try_dp s x t eo X)"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  have tn: "t < n" using E_V[OF e] by simp
  show "\<And>v. v < n \<Longrightarrow> inv_row_dp (try_dp s x t eo X) v" "inv_cache (try_dp s x t eo X)" "inv_queue_dp (try_dp s x t eo X)"
  proof -
    consider (skip) "\<not> settled st s x \<or> settled st s t" | (go) "settled st s x" "\<not> settled st s t" by blast
    then have all: "(\<forall>v<n. inv_row_dp (try_dp s x t eo X) v) \<and> inv_cache (try_dp s x t eo X) \<and> inv_queue_dp (try_dp s x t eo X)"
    proof cases
      case skip
      then have "try_dp s x t eo X = X" by (simp add: try_dp_def X)
      then show ?thesis using R C Q by simp
    next
      case go
      note RS = inv_row_dp_D[OF R[OF s]]
      have xL: "x \<in> set (settled_order st s)" using go(1) inv_settled_order_settled[OF RS(1)] by (simp add: X)
      have Dx: "distance st s x = \<delta> s x" using RS(2) xL by (auto simp: X inv_distance_dp_def)
      define Y where "Y = (if eo \<noteq> None \<and> cache a (the eo) = Some (x, t) then X
         else (relax s x t st, case eo of None \<Rightarrow> a | Some e' \<Rightarrow> a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>))"
      have res: "try_dp s x t eo X = offer_dp s t Y" using go by (simp add: try_dp_def X Y_def)
      have Yst: "fst Y = st \<or> fst Y = relax s x t st" by (simp add: Y_def X)
      have Ya: "stack_pred (snd Y) = stack_pred a" by (cases eo) (simp_all add: Y_def X)
      \<comment> \<open>rows after the relaxation\<close>
      have rowsY: "inv_row_dp Y v" if v: "v < n" for v
      proof (cases "fst Y = st")
        case True
        have "inv_row_dp Y v \<longleftrightarrow> inv_row_dp X v"
          unfolding inv_row_dp_def inv_stack_dp_def Let_def True Ya by (simp add: X)
        then show ?thesis using R[OF v] by simp
      next
        case False
        then have fY: "fst Y = relax s x t st" using Yst by simp
        note Lw = relax_lowered[OF go(2), of x]
        show ?thesis
        proof (cases "v = s")
          case False
          have "entry (relax s x t st) v z = entry st v z" for z using relax_dp_other[of z t v s x st] False by auto
          then have eqs: "distance (relax s x t st) v = distance st v" "parent (relax s x t st) v = parent st v" "first_hop (relax s x t st) v = first_hop st v"
            by (auto simp: fun_eq_iff)
          have "inv_row_dp Y v \<longleftrightarrow> inv_row_dp X v"
            unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def fY Ya relax_frame eqs
            by (simp add: X)
          then show ?thesis using R[OF v] by simp
        next
          case [simp]: True
          have SO: "inv_settled_order (length (settled_order (relax s x t st) s)) (relax s x t st) s"
            using RS(1) by (simp add: inv_settled_order_def relax_frame X)
          have DSr: "inv_distance_dp (relax s x t st) s"
            using relax_inv_distance_dp[OF RS(2)[unfolded X fst_conv] RS(1)[unfolded X fst_conv] xL e RS(5)[unfolded X fst_conv]] .
          have HS: "inv_stack_dp Y s"
          proof -
            have H0: "inv_stack_dp X s" using RS(3) .
            have keep: "\<And>z. z \<noteq> t \<Longrightarrow> distance (relax s x t st) s z = distance st s z \<and> parent (relax s x t st) s z = parent st s z"
              using relax_dp_other[of _ t s s x st] by auto
            note RE = relax_dp_entry[OF go(2), where x=x]
            show ?thesis using H0 unfolding inv_stack_dp_def Let_def fY Ya X fst_conv snd_conv relax_frame
            proof (elim conjE, intro conjI ballI impI)
              fix z assume H3: "\<forall>z\<in>set (stack st s). z < n \<and> (\<not> settled st s z \<longrightarrow> distance st s z \<noteq> None
                   \<and> (the (distance st s z), parent st s z) \<le> (stack_key st s z, stack_pred a s z))"
                and zin: "z \<in> set (stack st s)"
              show "z < n" using H3 zin by blast
              assume ns: "\<not> settled st s z"
              show "distance (relax s x t st) s z \<noteq> None" using H3 zin ns keep RE(1) by (cases "z = t") auto
              show "(the (distance (relax s x t st) s z), parent (relax s x t st) s z) \<le> (stack_key st s z, stack_pred a s z)"
              proof (cases "z = t")
                case True
                then have "distance st s t \<noteq> None" "(the (distance st s t), parent st s t) \<le> (stack_key st s t, stack_pred a s t)"
                  using H3 zin ns by auto
                then show ?thesis using RE(3) True by (meson order_trans)
              next
                case False then show ?thesis using H3 zin ns keep by auto
              qed
            qed simp_all
          qed
          show ?thesis using SO DSr HS RS(5) by (simp add: inv_row_dp_def fY X relax_frame)
        qed
      qed
      \<comment> \<open>the cache after the relaxation\<close>
      have cacheY: "inv_cache Y"
      proof (cases "eo \<noteq> None \<and> cache a (the eo) = Some (x, t)")
        case True then show ?thesis using C by (simp add: Y_def X)
      next
        case False
        then have fY: "fst Y = relax s x t st" and cY: "cache (snd Y) = (case eo of None \<Rightarrow> cache a | Some e' \<Rightarrow> (cache a)(e' := Some (x, t)))"
          by (cases eo; simp add: Y_def X)+
        note RE = relax_dp_entry[OF go(2), where x=x]
        have new: "(the (distance (relax s x t st) s t), parent (relax s x t st) s t) \<le> (the (\<delta> s x) \<oplus> edge_dist_pair x t, x)"
          using RE(2) Dx by simp
        show ?thesis unfolding inv_cache_def
        proof (intro allI impI)
          fix e' y z assume e': "e' < m" and c: "cache (snd Y) e' = Some (y, z)"
          show "let s' = fst (es!e'); st' = fst Y in y \<in> set (settled_order st' s') \<and> (y, z) \<in> set es
              \<and> (\<not> settled st' s' z \<longrightarrow> distance st' s' z \<noteq> None
                   \<and> (the (distance st' s' z), parent st' s' z) \<le> (the (\<delta> s' y) \<oplus> edge_dist_pair y z, y))"
          proof (cases "eo = Some e'")
            case True
            then have yz: "y = x" "z = t" using c cY by auto
            have fs: "fst (es!e') = s" using E True by (simp add: try_edge_ok_def)
            show ?thesis using yz fs new xL e RE(1) by (simp add: fY relax_frame)
          next
            case False
            then have c0: "cache a e' = Some (y, z)" using c cY by (cases eo) auto
            have old: "y \<in> set (settled_order st (fst (es!e'))) \<and> (y, z) \<in> set es
              \<and> (\<not> settled st (fst (es!e')) z \<longrightarrow> distance st (fst (es!e')) z \<noteq> None
                   \<and> (the (distance st (fst (es!e')) z), parent st (fst (es!e')) z) \<le> (the (\<delta> (fst (es!e')) y) \<oplus> edge_dist_pair y z, y))"
              using C e' c0 by (auto simp: inv_cache_def X Let_def)
            show ?thesis
            proof (cases "fst (es!e') = s \<and> z = t")
              case True
              then have st': "fst (es!e') = s" "z = t" by auto
              have o: "y \<in> set (settled_order st s)" "(y, t) \<in> set es"
                "\<not> settled st s t \<Longrightarrow> distance st s t \<noteq> None"
                "\<not> settled st s t \<Longrightarrow> (the (distance st s t), parent st s t) \<le> (the (\<delta> s y) \<oplus> edge_dist_pair y t, y)"
                using old st' by auto
              have le: "(the (distance (relax s x t st) s t), parent (relax s x t st) s t) \<le> (the (\<delta> s y) \<oplus> edge_dist_pair y t, y)"
                using order_trans[OF RE(3)[OF o(3)[OF go(2)]] o(4)[OF go(2)]] .
              show ?thesis unfolding Let_def fY relax_frame st' using o(1,2) le RE(1) by blast
            next
              case False
              then have "entry (relax s x t st) (fst (es!e')) z = entry st (fst (es!e')) z"
                using relax_dp_other by blast
              then show ?thesis using old by (simp add: fY relax_frame Let_def)
            qed
          qed
        qed
      qed
      \<comment> \<open>Offer\<close>
      have rows': "inv_row_dp (offer_dp s t Y) v" if v: "v < n" for v
      proof -
        note RY = inv_row_dp_D[OF rowsY[OF v]]
        have H': "inv_stack_dp (offer_dp s t Y) v" using RY(3) tn by (rule offer_dp_inv_stack)
        note OF = offer_dp_frame[where X=Y and s=s and t=t]
        have L': "inv_settled_order (length (settled_order (fst (offer_dp s t Y)) v)) (fst (offer_dp s t Y)) v"
          using RY(1) unfolding inv_settled_order_def OF(1,2) .
        have D': "inv_distance_dp (fst (offer_dp s t Y)) v"
          using RY(2) unfolding inv_distance_dp_def OF(2-5) .
        show ?thesis unfolding inv_row_dp_def using L' D' H' RY(5) OF(2) by simp
      qed
      have cache': "inv_cache (offer_dp s t Y)"
      proof -
        note OFr = offer_dp_frame[where X=Y and s=s and t=t]
        show ?thesis using cacheY unfolding inv_cache_def Let_def OFr(1,2,3,4,8) .
      qed
      have queue': "inv_queue_dp (offer_dp s t Y)"
      proof (cases "fst Y = st")
        case True
        then have "Y = (st, snd Y)" by (cases Y) simp
        moreover have "inv_queue_dp (st, snd Y)" using Q Ya by (simp add: X inv_queue_dp_def)
        ultimately show ?thesis using offer_dp_inv_queue s by metis
      next
        case False
        then have fY: "fst Y = relax s x t st" using Yst by simp
        have QY: "inv_queue_dp (st, snd Y)" using Q Ya by (simp add: X inv_queue_dp_def)
        have "Y = (relax s x t st, snd Y)" using fY by (cases Y) simp
        then show ?thesis using offer_dp_restores_queue[OF QY relax_lowered[OF go(2), of x] s go(2)] by metis
      qed
      show ?thesis unfolding res using rows' cache' queue' by blast
    qed
    then show "\<And>v. v < n \<Longrightarrow> inv_row_dp (try_dp s x t eo X) v" "inv_cache (try_dp s x t eo X)" "inv_queue_dp (try_dp s x t eo X)"
      by blast+
  qed
qed

text \<open>A source's target: its selected predecessor is settled, and relaxing the last edge
  of its selected path makes the target's entry exact.\<close>
lemma target_parent_settled:
  assumes L: "inv_settled_order k st v" and ne: "unsettled st v \<noteq> {}" and t: "t = next_target st v" and tv: "t \<noteq> v"
  shows "tree_parent v t \<in> set (settled_order st v)" "(tree_parent v t, t) \<in> set es"
    "the (\<delta> v t) = the (\<delta> v (tree_parent v t)) \<oplus> edge_dist_pair (tree_parent v t) t"
proof -
  note T = next_target_props[OF ne, folded t]
  have rt: "reachable v t" using T(1) by (simp add: unsettled'_def)
  note TP = tree_parent_props[OF rt tv]
  show "(tree_parent v t, t) \<in> set es" using TP(1) .
  show "the (\<delta> v t) = the (\<delta> v (tree_parent v t)) \<oplus> edge_dist_pair (tree_parent v t) t" using TP(3) by simp
  have C: "parent_candidate v t (tree_parent v t)" using tree_parent_candidate[OF rt tv] .
  have "the (\<delta> v (tree_parent v t)) < the (\<delta> v t)" using parent_candidate_less[OF C] .
  then have kl: "\<kappa> v (tree_parent v t) < \<kappa> v t" by (simp add: kappa_def key_less_iff)
  show "tree_parent v t \<in> set (settled_order st v)"
  proof (rule ccontr)
    assume "tree_parent v t \<notin> set (settled_order st v)"
    then have "tree_parent v t \<in> unsettled st v" using TP(2) inv_settled_order_unsettled[OF L] by simp
    then show False using T(2)[of "tree_parent v t"] kl by simp
  qed
qed

lemma try_dp_target:
  assumes RS: "inv_row_dp X s" and C: "inv_cache X" and ne: "unsettled (fst X) s \<noteq> {}"
    and t: "t = next_target (fst X) s" and x: "x = tree_parent s t" and E: "try_edge_ok s eo"
  shows "top_le_target_dp (try_dp s x t eo X) s"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  note RD = inv_row_dp_D[OF RS]
  have tu: "t \<in> unsettled st s" using next_target_props(1)[OF ne] t by (simp add: X)
  have tL: "t \<notin> set (settled_order st s)" "reachable s t" using tu inv_settled_order_unsettled[OF RD(1)[unfolded X fst_conv]] by auto
  have ts: "t \<noteq> s" using tL RD(5) by (auto simp: X)
  note TP = target_parent_settled[OF RD(1)[unfolded X fst_conv] ne[unfolded X fst_conv] t[unfolded X fst_conv] ts]
  have xL: "x \<in> set (settled_order st s)" using TP(1) x by simp
  have go: "settled st s x" "\<not> settled st s t" using xL tL(1) inv_settled_order_settled[OF RD(1)[unfolded X fst_conv]] by auto
  have Dx: "distance st s x = \<delta> s x" using RD(2) xL by (auto simp: X inv_distance_dp_def)
  define Y where "Y = (if eo \<noteq> None \<and> cache a (the eo) = Some (x, t) then X
     else (relax s x t st, case eo of None \<Rightarrow> a | Some e' \<Rightarrow> a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>))"
  have res: "try_dp s x t eo X = offer_dp s t Y" using go by (simp add: try_dp_def X Y_def)
  have kt: "the (\<delta> s t) = the (\<delta> s x) \<oplus> edge_dist_pair x t" using TP(3) x by simp
  have up: "distance (fst Y) s t \<noteq> None \<and> (the (distance (fst Y) s t), parent (fst Y) s t) \<le> (the (\<delta> s t), x)"
  proof (cases "eo \<noteq> None \<and> cache a (the eo) = Some (x, t)")
    case True
    then obtain e' where e': "eo = Some e'" "cache a e' = Some (x, t)" by auto
    have "e' < m" "fst (es!e') = s" using E e'(1) by (auto simp: try_edge_ok_def)
    then show ?thesis using C e'(2) go(2) kt True by (auto simp: inv_cache_def X Y_def Let_def)
  next
    case False
    then have "fst Y = relax s x t st" by (auto simp: Y_def X)
    then show ?thesis using relax_dp_entry(1,2)[OF go(2), where x=x] Dx kt by simp
  qed
  have DSY: "inv_distance_dp (fst Y) s"
  proof (cases "eo \<noteq> None \<and> cache a (the eo) = Some (x, t)")
    case True then show ?thesis using RD(2) by (simp add: Y_def X)
  next
    case False
    then have "fst Y = relax s x t st" by (auto simp: Y_def X)
    then show ?thesis using relax_inv_distance_dp[OF RD(2)[unfolded X fst_conv] RD(1)[unfolded X fst_conv] xL TP(2)[folded x] RD(5)[unfolded X fst_conv]]
      by simp
  qed
  have SOY: "settled_order (fst Y) = settled_order st" "settled (fst Y) = settled st" by (simp_all add: Y_def X relax_frame)
  have LY: "inv_settled_order (length (settled_order st s)) (fst Y) s" using RD(1) SOY by (simp add: X inv_settled_order_def)
  have tLY: "t \<notin> set (settled_order (fst Y) s)" using tL(1) SOY by simp
  note LB = distance_dp_lower[OF LY DSY tLY up[THEN conjunct1]]
  have up2: "(the (distance (fst Y) s t), parent (fst Y) s t) \<le> (the (\<delta> s t), tree_parent s t)"
    using up x by simp
  have eq: "(the (distance (fst Y) s t), parent (fst Y) s t) = (the (\<delta> s t), tree_parent s t)"
    using antisym[OF up2 LB(2)] .
  have nsY: "\<not> settled (fst Y) s t" using go(2) SOY by simp
  obtain d where d: "distance (fst Y) s t = Some d" using up by auto
  have "opt_le (top_key_dp (offer_dp s t Y) s) (Some (d, t, parent (fst Y) s t))" by (rule offer_dp_top_key_le[OF nsY d])
  moreover have "target_key (fst (offer_dp s t Y)) s = (d, t, parent (fst Y) s t)"
  proof -
    have "settled (fst (offer_dp s t Y)) = settled st" using offer_dp_frame(1)[of s t Y] SOY by simp
    then have "next_target (fst (offer_dp s t Y)) s = t" using t by (simp add: X)
    then show ?thesis using eq d by (simp add: target_key_def)
  qed
  ultimately show ?thesis unfolding res top_le_target_dp_def by simp
qed

text \<open>Lemma 2 for the Double-Pruned keys: the top of a stack is an unsettled reachable
  vertex whose stored key is at least its exact key; if it is at most the target's exact
  key, it is the target, with its exact entry.\<close>
lemma top_le_target_dp_hd:
  assumes RS: "inv_row_dp X v" and G: "top_le_target_dp X v"
  shows "stack (fst X) v \<noteq> []" "unsettled (fst X) v \<noteq> {}" "hd (stack (fst X) v) = next_target (fst X) v"
    "stack_key (fst X) v (hd (stack (fst X) v)) = the (\<delta> v (next_target (fst X) v))"
    "stack_pred (snd X) v (hd (stack (fst X) v)) = tree_parent v (next_target (fst X) v)"
    "distance (fst X) v (next_target (fst X) v) = Some (the (\<delta> v (next_target (fst X) v)))"
    "parent (fst X) v (next_target (fst X) v) = tree_parent v (next_target (fst X) v)"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  note RD = inv_row_dp_D[OF RS, unfolded X fst_conv snd_conv]
  show ne: "stack (fst X) v \<noteq> []" using G by (auto simp: top_le_target_dp_def top_key_dp_def X split: list.splits)
  define h where "h = hd (stack st v)"
  have hin: "h \<in> set (stack st v)" using ne by (simp add: h_def X)
  have uh: "\<not> settled st v h" using RD(3) ne by (simp add: inv_stack_dp_def X h_def)
  have hL: "h \<notin> set (settled_order st v)" using uh inv_settled_order_settled[OF RD(1)] by simp
  have Hh: "distance st v h \<noteq> None" "(the (distance st v h), parent st v h) \<le> (stack_key st v h, stack_pred a v h)"
    using RD(3) hin uh by (auto simp: inv_stack_dp_def)
  note LB = distance_dp_lower[OF RD(1) RD(2) hL Hh(1)]
  have hu: "h \<in> unsettled st v" using LB(1) uh by (simp add: unsettled'_def)
  then show une: "unsettled (fst X) v \<noteq> {}" by (auto simp: X)
  define t where "t = next_target st v"
  have kt: "\<kappa> v t \<le> \<kappa> v h" using next_target_props(2)[OF une[unfolded X fst_conv] hu] by (simp add: t_def)
  have top: "top_key_dp X v = Some (stack_key st v h, h, stack_pred a v h)"
    using ne by (cases "stack st v") (auto simp: top_key_dp_def X h_def)
  have G': "(stack_key st v h, h, stack_pred a v h) \<le> (the (\<delta> v t), t, tree_parent v t)"
    using G top unfolding top_le_target_dp_def target_key_def Let_def t_def by (simp add: X)
  have d1: "the (\<delta> v h) \<le> the (distance st v h)" "the (distance st v h) \<le> stack_key st v h"
    using LB(3) Hh(2) by (auto simp: lex_pair_le)
  have a1: "(the (\<delta> v t), t) \<le> (the (\<delta> v h), h)" using kt by (simp add: kappa_def)
  have a2: "(stack_key st v h, h) \<le> (the (\<delta> v t), t)" using G' by (auto simp: lex_pair_le)
  have "(the (\<delta> v h), h) \<le> (stack_key st v h, h)" using d1 by (auto simp: lex_pair_le)
  then have "(stack_key st v h, h) = (the (\<delta> v t), t)" using a1 a2 by auto
  then have ht: "h = t" and kh: "stack_key st v h = the (\<delta> v t)" by auto
  have dh: "the (distance st v h) = the (\<delta> v t)" using d1 kh ht by auto
  have p1: "tree_parent v h \<le> parent st v h" using LB(2) dh ht by (auto simp: lex_pair_le)
  have p2: "parent st v h \<le> stack_pred a v h" using Hh(2) dh kh by (auto simp: lex_pair_le)
  have p3: "stack_pred a v h \<le> tree_parent v t" using G' kh ht by (auto simp: lex_pair_le)
  show "hd (stack (fst X) v) = next_target (fst X) v" using ht by (simp add: X h_def t_def)
  show "stack_key (fst X) v (hd (stack (fst X) v)) = the (\<delta> v (next_target (fst X) v))" using kh ht by (simp add: X h_def t_def)
  show "stack_pred (snd X) v (hd (stack (fst X) v)) = tree_parent v (next_target (fst X) v)"
    using p1 p2 p3 ht by (simp add: X h_def t_def)
  show "distance (fst X) v (next_target (fst X) v) = Some (the (\<delta> v (next_target (fst X) v)))"
    using Hh(1) dh ht by (auto simp: X h_def t_def)
  show "parent (fst X) v (next_target (fst X) v) = tree_parent v (next_target (fst X) v)"
    using p1 p2 p3 ht by (simp add: X h_def t_def)
qed

lemma try_dp_top_key_other: "v \<noteq> s \<Longrightarrow> top_key_dp (try_dp s x t e X) v = top_key_dp X v"
proof -
  assume vs: "v \<noteq> s"
  consider (skip) "try_dp s x t e X = X" | (go) Y where "try_dp s x t e X = offer_dp s t Y" "fst Y = fst X \<or> fst Y = relax s x t (fst X)"
    "stack_pred (snd Y) = stack_pred (snd X)"
    by (rule try_dp_cases)
  then show ?thesis
  proof cases
    case skip then show ?thesis by simp
  next
    case (go Y)
    have e1: "stack (fst Y) = stack (fst X)" and e2: "stack_key (fst Y) = stack_key (fst X)" using go(2) by (auto simp: relax_frame)
    have "top_key_dp Y v = top_key_dp X v" unfolding top_key_dp_def e1 e2 go(3) by simp
    then show ?thesis using go(1) offer_dp_top_key_other[OF vs] by simp
  qed
qed

lemma ptr_dp_inv:
  assumes R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st, a) v" and C: "inv_cache (st, a)" and Q: "inv_queue_dp (st, a)"
  shows "\<And>v. v < n \<Longrightarrow> inv_row_dp (st\<lparr>edge_pointer := p\<rparr>, a) v" "inv_cache (st\<lparr>edge_pointer := p\<rparr>, a)"
    "inv_queue_dp (st\<lparr>edge_pointer := p\<rparr>, a)"
proof -
  fix v assume v: "v < n"
  have "inv_row_dp (st\<lparr>edge_pointer := p\<rparr>, a) v \<longleftrightarrow> inv_row_dp (st, a) v"
    unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def by simp
  then show "inv_row_dp (st\<lparr>edge_pointer := p\<rparr>, a) v" using R[OF v] by simp
next
  show "inv_cache (st\<lparr>edge_pointer := p\<rparr>, a)" using C unfolding inv_cache_def Let_def by simp
  show "inv_queue_dp (st\<lparr>edge_pointer := p\<rparr>, a)" using Q unfolding inv_queue_dp_def Let_def by simp
qed

lemma fold_try_dp_inv:
  assumes R: "\<And>v. v < n \<Longrightarrow> inv_row_dp X v" and C: "inv_cache X" and Q: "inv_queue_dp X"
    and e: "(x, t) \<in> set es" and ss: "set ss \<subseteq> {..<n}"
  shows "\<And>v. v < n \<Longrightarrow> inv_row_dp (fold (\<lambda>s. try_dp s x t None) ss X) v" "inv_cache (fold (\<lambda>s. try_dp s x t None) ss X)"
    "inv_queue_dp (fold (\<lambda>s. try_dp s x t None) ss X)"
proof -
  have "(\<forall>v<n. inv_row_dp (fold (\<lambda>s. try_dp s x t None) ss X) v) \<and> inv_cache (fold (\<lambda>s. try_dp s x t None) ss X)
      \<and> inv_queue_dp (fold (\<lambda>s. try_dp s x t None) ss X)"
    using R C Q ss
  proof (induction ss arbitrary: X)
    case Nil then show ?case by simp
  next
    case (Cons a ss)
    have an: "a < n" using Cons.prems(4) by simp
    note TI = try_dp_inv[OF Cons.prems(1-3) an e, of None]
    have "(\<forall>v<n. inv_row_dp (try_dp a x t None X) v) \<and> inv_cache (try_dp a x t None X) \<and> inv_queue_dp (try_dp a x t None X)"
      using TI by (simp add: try_edge_ok_def)
    then show ?case using Cons.IH[of "try_dp a x t None X"] Cons.prems(4) by simp
  qed
  then show "\<And>v. v < n \<Longrightarrow> inv_row_dp (fold (\<lambda>s. try_dp s x t None) ss X) v" "inv_cache (fold (\<lambda>s. try_dp s x t None) ss X)"
    "inv_queue_dp (fold (\<lambda>s. try_dp s x t None) ss X)" by blast+
qed

lemma fold_try_dp_frame:
  "settled (fst (fold (\<lambda>s. try_dp s x t e) ss X)) = settled (fst X)"
  "settled_order (fst (fold (\<lambda>s. try_dp s x t e) ss X)) = settled_order (fst X)"
  "sources_via (fst (fold (\<lambda>s. try_dp s x t e) ss X)) = sources_via (fst X)"
  "edge_pointer (fst (fold (\<lambda>s. try_dp s x t e) ss X)) = edge_pointer (fst X)"
  by (induction ss arbitrary: X) (simp_all add: try_dp_frame)

lemma fold_try_dp_stack_other:
  "v \<notin> set ss \<Longrightarrow> stack (fst (fold (\<lambda>s. try_dp s x t e) ss X)) v = stack (fst X) v"
  by (induction ss arbitrary: X) (auto simp: try_dp_frame)

lemma fold_try_dp_target:
  assumes R: "\<And>v. v < n \<Longrightarrow> inv_row_dp X v" and C: "inv_cache X" and Q: "inv_queue_dp X"
    and e: "(x, t) \<in> set es" and ss: "set ss \<subseteq> {..<n}" and vs: "v \<in> set ss"
    and ne: "unsettled (fst X) v \<noteq> {}" and t: "t = next_target (fst X) v" and x: "x = tree_parent v t"
  shows "top_le_target_dp (fold (\<lambda>s. try_dp s x t None) ss X) v"
  using R C Q ss vs ne t
proof (induction ss arbitrary: X)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  have an: "a < n" using Cons.prems(4) by simp
  note TI = try_dp_inv[OF Cons.prems(1-3) an e, of None]
  have I': "\<And>w. w < n \<Longrightarrow> inv_row_dp (try_dp a x t None X) w" "inv_cache (try_dp a x t None X)" "inv_queue_dp (try_dp a x t None X)"
    using TI by (simp_all add: try_edge_ok_def)
  have same: "settled (fst (try_dp a x t None X)) = settled (fst X)" by (simp add: try_dp_frame)
  have ne': "unsettled (fst (try_dp a x t None X)) v \<noteq> {}" "t = next_target (fst (try_dp a x t None X)) v"
    using Cons.prems(6,7) same by (simp_all add: unsettled'_def next_target'_def)
  show ?case
  proof (cases "v \<in> set ss")
    case True
    then show ?thesis using Cons.IH[OF I' _ True ne'] Cons.prems(4) by simp
  next
    case False
    then have [simp]: "a = v" using Cons.prems(5) by simp
    have vn: "v < n" using an by simp
    have G: "top_le_target_dp (try_dp v x t None X) v"
      by (rule try_dp_target[OF Cons.prems(1)[OF vn] Cons.prems(2) Cons.prems(6) Cons.prems(7) x]) (simp add: try_edge_ok_def)
    have "mono_step_dp (try_dp v x t None X) (fold (\<lambda>s. try_dp s x t None) ss (try_dp v x t None X))"
      by (rule mono_step_dp_fold_try)
    then show ?thesis using G mono_step_dp_top_le_target by simp
  qed
qed

definition inv_queue_on :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w dp_state \<Rightarrow> bool" where
  "inv_queue_on A X \<longleftrightarrow> (\<forall>u\<in>set (queue (fst X)). A u)"

lemma inv_report_dp_on_D:
  assumes "inv_report_dp_on A j X"
  shows "\<And>y. y < n \<Longrightarrow> inv_row_dp X y" "\<And>y. y < n \<Longrightarrow> inv_settled_order (length (settled_order (fst X) y)) (fst X) y"
    "\<And>y. y < n \<Longrightarrow> inv_distance_dp (fst X) y" "\<And>y. y < n \<Longrightarrow> inv_stack_dp X y"
    "inv_sources_via (fst X)" "inv_edge_pointer (fst X)" "inv_outside (fst X)" "inv_cache X" "inv_queue_dp X" "report_set A (fst X)"
  using assms inv_row_dp_D by (auto simp: inv_report_dp_on_def)

text \<open>The candidate of Initial Report is reached by an edge.\<close>
lemma deliver_edge:
  assumes RU: "inv_row_dp X u" and C: "t \<in> set (settled_order (fst X) u) \<or> (stack (fst X) u \<noteq> [] \<and> t = hd (stack (fst X) u))"
    and tu: "t \<noteq> u" and un: "u < n"
  shows "(parent (fst X) u t, t) \<in> set es"
proof -
  note RD = inv_row_dp_D[OF RU]
  show ?thesis using C
  proof
    assume tL: "t \<in> set (settled_order (fst X) u)"
    have rt: "reachable u t" using tL RD(1) by (auto simp: inv_settled_order_def)
    have "parent (fst X) u t = tree_parent u t" using RD(2) tL tu by (auto simp: inv_distance_dp_def)
    then show ?thesis using tree_parent_props(1)[OF rt tu] by simp
  next
    assume h: "stack (fst X) u \<noteq> [] \<and> t = hd (stack (fst X) u)"
    have ns: "\<not> settled (fst X) u t" using RD(3) h by (simp add: inv_stack_dp_def Let_def)
    have tL: "t \<notin> set (settled_order (fst X) u)" using ns inv_settled_order_settled[OF RD(1)] by simp
    have "distance (fst X) u t \<noteq> None" using RD(3) h ns by (cases "stack (fst X) u") (auto simp: inv_stack_dp_def Let_def)
    then show ?thesis using RD(2) tL by (auto simp: inv_distance_dp_def)
  qed
qed

lemma initial_report_dp_on_inv:
  assumes I: "inv_report_dp_on A j X" and j: "j < m"
  shows "inv_report_dp_on A (Suc j) (initial_report_dp_on A j X)"
proof (cases "A (fst (es!j))")
  case False
  then have res: "initial_report_dp_on A j X = X" by (cases X) (simp add: initial_report_dp_on_def)
  have "obligation_dp X v" if "e < Suc j" "v < n" "A v" "unsettled (fst X) v \<noteq> {}" "es!e = (v, tree_first_hop v (next_target (fst X) v))" for e v
  proof (cases "e < j")
    case True then show ?thesis using I that by (auto simp: inv_report_dp_on_def)
  next
    case False
    then have "e = j" using that(1) by simp
    then show ?thesis using \<open>\<not> A (fst (es!j))\<close> that(3,5) by simp
  qed
  then show ?thesis using I res by (auto simp: inv_report_dp_on_def)
next
  case True
  obtain st a where X: "X = (st, a)" by (cases X)
  define s where "s = fst (es!j)"
  define u where "u = snd (es!j)"
  have As: "A s" using True by (simp add: s_def)
  have esj: "es!j = (s,u)" by (simp add: s_def u_def)
  have sn: "s < n" and un: "u < n" using es_nth_V[OF j] by (auto simp: s_def u_def)
  have esE: "(s, u) \<in> set es" using esj nth_mem[OF j] by metis
  note D = inv_report_dp_on_D[OF I]
  have P0: "edge_pointer st j \<le> length (settled_order st u)" "\<And>i. i < edge_pointer st j \<Longrightarrow> settled st s (settled_order st u ! i)"
    using D(6) j by (auto simp: inv_edge_pointer_def s_def u_def X)
  define p where "p = skip_settled st s u (edge_pointer st j)"
  note SK = skip_settled_props[where s=s, OF P0(1), folded p_def]
  define st1 where "st1 = st\<lparr>edge_pointer := (edge_pointer st)(j := p)\<rparr>"
  have res: "initial_report_dp_on A j X = (if p < length (settled_order st u) then deliver_dp j s u (settled_order st u ! p) (st1, a)
      else if stack st u \<noteq> [] then deliver_dp j s u (hd (stack st u)) (st1, a) else (st1, a))"
    using True by (simp add: initial_report_dp_on_def X Let_def s_def u_def p_def st1_def)
  have X1: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st1, a) v" "inv_cache (st1, a)" "inv_queue_dp (st1, a)"
    using ptr_dp_inv[OF D(1)[unfolded X] D(8)[unfolded X] D(9)[unfolded X]] by (simp_all add: st1_def)
  have st1_simps[simp]: "settled_order st1 = settled_order st" "settled st1 = settled st" "stack st1 = stack st" "queue st1 = queue st"
    "parent st1 = parent st" "sources_via st1 = sources_via st" "edge_pointer st1 = (edge_pointer st)(j := p)"
    by (simp_all add: st1_def)
  have Eok: "try_edge_ok s (Some j)" using j by (simp add: try_edge_ok_def s_def)
  \<comment> \<open>every delivery is a Try along an edge\<close>
  have deliver_try: "deliver_dp j s u t (st1, a) = try_dp s (if t = u then s else parent st u t) t (Some j) (st1, a)
      \<and> (if t = u then s else parent st u t, t) \<in> set es"
    if tc: "t \<in> set (settled_order st u) \<or> (stack st u \<noteq> [] \<and> t = hd (stack st u))" for t
  proof (cases "t = u")
    case True then show ?thesis using esE by (simp add: deliver_dp_def)
  next
    case False
    have "(parent (fst (st1, a)) u t, t) \<in> set es" by (rule deliver_edge[OF X1(1)[OF un] _ False un]) (use tc in simp)
    then show ?thesis using False by (simp add: deliver_dp_def)
  qed
  have tgtL: "settled_order st u ! p \<in> set (settled_order st u)" if "p < length (settled_order st u)" using that by simp
  have M1: "mono_step_dp X (st1, a)" unfolding X st1_def by (rule mono_step_dp_ptr)
  have M: "mono_step_dp X (initial_report_dp_on A j X)"
    unfolding res using deliver_try tgtL by (auto intro: mono_step_dp_trans[OF M1] mono_step_dp_try)
  have inv3: "(\<forall>v<n. inv_row_dp (initial_report_dp_on A j X) v) \<and> inv_cache (initial_report_dp_on A j X) \<and> inv_queue_dp (initial_report_dp_on A j X)"
  proof -
    have T: "(\<forall>v<n. inv_row_dp (try_dp s x' t (Some j) (st1, a)) v) \<and> inv_cache (try_dp s x' t (Some j) (st1, a))
        \<and> inv_queue_dp (try_dp s x' t (Some j) (st1, a))" if "(x', t) \<in> set es" for x' t
      using try_dp_inv[OF X1 sn that Eok] by blast
    show ?thesis unfolding res using T deliver_try tgtL X1 by auto
  qed
  have Ps: "inv_edge_pointer (fst (initial_report_dp_on A j X))"
  proof -
    have ptr_res: "edge_pointer (fst (initial_report_dp_on A j X)) = (edge_pointer st)(j := p)"
      unfolding res using deliver_try tgtL by (auto simp: try_dp_frame)
    have so: "settled_order (fst (initial_report_dp_on A j X)) = settled_order st" "settled (fst (initial_report_dp_on A j X)) = settled st"
      using M by (auto simp: mono_step_dp_def X)
    have old: "\<forall>e<m. edge_pointer st e \<le> length (settled_order st (snd (es!e)))
       \<and> (\<forall>i<edge_pointer st e. settled st (fst (es!e)) (settled_order st (snd (es!e)) ! i))"
      using D(6) by (simp add: inv_edge_pointer_def X)
    have "edge_pointer st j \<le> i \<Longrightarrow> i < p \<Longrightarrow> settled st s (settled_order st u ! i)" for i using SK(3) by simp
    then have "\<forall>i<p. settled st s (settled_order st u ! i)" using P0(2) by (metis not_le)
    then show ?thesis using old SK(2) unfolding inv_edge_pointer_def ptr_res so
      by (auto simp: s_def u_def)
  qed
  have RS: "report_set A (fst (initial_report_dp_on A j X))"
    by (rule report_set_same[OF D(10)]) (use M in \<open>auto simp: mono_step_dp_def\<close>)
  have IRs: "\<forall>e<Suc j. \<forall>v<n. A v \<longrightarrow> unsettled (fst (initial_report_dp_on A j X)) v \<noteq> {} \<longrightarrow>
      es!e = (v, tree_first_hop v (next_target (fst (initial_report_dp_on A j X)) v)) \<longrightarrow> obligation_dp (initial_report_dp_on A j X) v"
  proof (intro allI impI)
    fix e v
    assume e: "e < Suc j" and v: "v < n" and Av: "A v" and ne': "unsettled (fst (initial_report_dp_on A j X)) v \<noteq> {}"
      and ee': "es!e = (v, tree_first_hop v (next_target (fst (initial_report_dp_on A j X)) v))"
    have tg: "next_target (fst (initial_report_dp_on A j X)) = next_target st" "unsettled (fst (initial_report_dp_on A j X)) = unsettled st"
      using mono_step_dp_next_target[OF M] by (auto simp: X)
    have ne: "unsettled st v \<noteq> {}" and ee: "es!e = (v, tree_first_hop v (next_target st v))" using ne' ee' tg by auto
    show "obligation_dp (initial_report_dp_on A j X) v"
    proof (cases "e < j")
      case True
      then have "obligation_dp X v" using I v Av ne ee by (auto simp: inv_report_dp_on_def X)
      then show ?thesis using mono_step_dp_obligation[OF M] by blast
    next
      case False
      then have [simp]: "e = j" using e by simp
      have [simp]: "s = v" and uu: "u = tree_first_hop v (next_target st v)" using ee esj by auto
      define t where "t = next_target st v"
      have RV: "inv_row_dp (st1, a) v" using X1(1) v .
      have LV: "inv_settled_order (length (settled_order st v)) st v" using D(2)[OF v] by (simp add: X)
      have tu0: "t \<in> unsettled st v" using next_target_props(1)[OF ne] t_def by simp
      have tv: "reachable v t" "t \<notin> set (settled_order st v)" using tu0 inv_settled_order_unsettled[OF LV] by auto
      have vL: "v \<in> set (settled_order st v)" using inv_row_dp_D(5)[OF D(1)[OF v]] by (simp add: X)
      have tnv: "t \<noteq> v" using tv vL by auto
      note SP = tree_first_hop_props[OF tv(1) tnv]
      have on_tree_path: "on_tree_path v t u" using SP(1) uu t_def by simp
      have uv: "u \<noteq> v" using SP(3) uu t_def by simp
      have unv: "\<not> settled st v t" using tv(2) inv_settled_order_settled[OF LV] by simp
      have ne1: "unsettled (fst (st1, a)) v \<noteq> {}" using ne by simp
      have t1: "t = next_target (fst (st1, a)) v" using t_def by simp
      have Ru: "inv_row_dp (st1, a) u" using X1(1) un .
      have Lu: "inv_settled_order (length (settled_order st u)) st u" using D(2)[OF un] by (simp add: X)
      \<comment> \<open>the predecessor reported by \<open>u\<close> for \<open>t\<close> is the one on the selected path of \<open>v\<close>\<close>
      have parent_eq: "(if t = u then v else parent st u t) = tree_parent v t"
        if "t \<in> set (settled_order st u) \<or> (top_le_target_dp (st1, a) u \<and> t = hd (stack st u))"
      proof (cases "t = u")
        case True then show ?thesis using SP(2) uu t_def by simp
      next
        case tu: False
        have "parent st u t = tree_parent u t"
          using that
        proof
          assume tL: "t \<in> set (settled_order st u)"
          then show ?thesis using inv_row_dp_D(2)[OF Ru] tu by (auto simp: inv_distance_dp_def)
        next
          assume g: "top_le_target_dp (st1, a) u \<and> t = hd (stack st u)"
          note GH = top_le_target_dp_hd[OF Ru g[THEN conjunct1]]
          show ?thesis using GH(3,7) g by simp
        qed
        then show ?thesis using on_tree_path_tree_parent_eq[OF on_tree_path] tu by simp
      qed
      show ?thesis
      proof (cases "t \<in> set (settled_order st u)")
        case True
        obtain i where i: "i < length (settled_order st u)" "settled_order st u ! i = t" using True by (auto simp: in_set_conv_nth)
        have before: "settled st v (settled_order st u ! i')" if "i' < i" for i'
        proof -
          have "\<kappa> u (settled_order st u ! i') < \<kappa> u (settled_order st u ! i)"
            using Lu that i(1) by (auto simp: inv_settled_order_def sorted_wrt_iff_nth_less)
          moreover have "reachable u (settled_order st u ! i')"
          proof -
            have "settled_order st u ! i' \<in> set (settled_order st u)" using that i(1) by simp
            then show ?thesis using Lu by (auto simp: inv_settled_order_def reachable_set_def)
          qed
          ultimately have "reachable v (settled_order st u ! i') \<and> \<kappa> v (settled_order st u ! i') < \<kappa> v t"
            using kappa_on_tree_path[OF on_tree_path] i(2) by auto
          then show ?thesis using next_target_props(2)[OF ne, of "settled_order st u ! i'"] t_def
            by (auto simp: unsettled'_def not_le[symmetric])
        qed
        have pi: "edge_pointer st j \<le> i" using P0(2)[of i] i unv \<open>s = v\<close> by (metis not_le)
        have "p = i" unfolding p_def
          by (rule skip_settled_eq) (use pi i before unv in auto)
        have dt: "deliver_dp j s u t (st1, a) = try_dp s (if t = u then s else parent st u t) t (Some j) (st1, a)"
          using deliver_try[of t] True by blast
        have pe: "(if t = u then s else parent st u t) = tree_parent v t"
          using parent_eq[OF disjI1[OF True]] by (cases "t = u") simp_all
        have r: "initial_report_dp_on A j X = try_dp v (tree_parent v t) t (Some j) (st1, a)"
        proof -
          have "initial_report_dp_on A j X = deliver_dp j s u t (st1, a)" using res i \<open>p = i\<close> by simp
          also have "\<dots> = try_dp s (if t = u then s else parent st u t) t (Some j) (st1, a)" by (rule dt)
          also have "\<dots> = try_dp v (tree_parent v t) t (Some j) (st1, a)" unfolding pe by simp
          finally show ?thesis .
        qed
        have "top_le_target_dp (initial_report_dp_on A j X) v"
          unfolding r by (rule try_dp_target[OF RV X1(2) ne1 t1 HOL.refl]) (use Eok in simp)
        then show ?thesis using True uu t_def by (simp add: obligation_dp_def Let_def tg r try_dp_frame)
      next
        case False
        have tu: "t \<in> unsettled st u" using path_prefix(2)[OF LV Lu ne t_def on_tree_path False] .
        have len: "length (settled_order st v) \<le> length (settled_order st u)"
          using report_set_D(2)[OF D(10)[unfolded X fst_conv] Av ne un] tu by blast
        note PP = path_prop_rows[OF LV Lu ne t_def on_tree_path False len]
        have allset: "settled st v (settled_order st u ! i)" if "i < length (settled_order st u)" for i
          using that PP(1) inv_settled_order_settled[OF LV] by (metis nth_mem)
        have "p = length (settled_order st u)" unfolding p_def
          by (rule skip_settled_eq) (use P0(1) allset in auto)
        then have res': "initial_report_dp_on A j X = (if stack st u \<noteq> [] then deliver_dp j v u (hd (stack st u)) (st1, a) else (st1, a))"
          using res by simp
        have "top_le_target_dp (initial_report_dp_on A j X) v \<or> \<not> top_le_target_dp (initial_report_dp_on A j X) u"
        proof (cases "top_le_target_dp (st1, a) u")
          case True
          note GH = top_le_target_dp_hd[OF Ru True]
          have ht: "hd (stack st u) = t" using GH(3) PP(3) by simp
          have dt: "deliver_dp j s u t (st1, a) = try_dp s (if t = u then s else parent st u t) t (Some j) (st1, a)"
            using deliver_try[of t] GH(1) ht by auto
          have pe: "(if t = u then s else parent st u t) = tree_parent v t"
            using parent_eq[OF disjI2] True ht by (cases "t = u") simp_all
          have r: "initial_report_dp_on A j X = try_dp v (tree_parent v t) t (Some j) (st1, a)"
          proof -
            have "initial_report_dp_on A j X = deliver_dp j s u t (st1, a)" using res' GH(1) ht by simp
            also have "\<dots> = try_dp s (if t = u then s else parent st u t) t (Some j) (st1, a)" by (rule dt)
            also have "\<dots> = try_dp v (tree_parent v t) t (Some j) (st1, a)" unfolding pe by simp
            finally show ?thesis .
          qed
          have "top_le_target_dp (initial_report_dp_on A j X) v"
            unfolding r by (rule try_dp_target[OF RV X1(2) ne1 t1 HOL.refl]) (use Eok in simp)
          then show ?thesis by simp
        next
          case ng: False
          have "top_key_dp (initial_report_dp_on A j X) u = top_key_dp (st1, a) u"
            unfolding res' using uv deliver_try[of "hd (stack st u)"] by (auto simp: try_dp_top_key_other)
          moreover have "target_key (fst (initial_report_dp_on A j X)) = target_key st1"
            using M target_key_same[of "fst (initial_report_dp_on A j X)" st1] by (simp add: mono_step_dp_def X)
          ultimately have "\<not> top_le_target_dp (initial_report_dp_on A j X) u" using ng by (simp add: top_le_target_dp_def)
          then show ?thesis by simp
        qed
        moreover have "settled_order (fst (initial_report_dp_on A j X)) = settled_order st" using M by (simp add: mono_step_dp_def X)
        ultimately show ?thesis using False uu t_def by (auto simp: obligation_dp_def Let_def tg)
      qed
    qed
  qed
  have Os: "inv_outside (fst (initial_report_dp_on A j X))"
  proof -
    have "stack (fst (initial_report_dp_on A j X)) y = stack st y" if "y \<ge> n" for y
      unfolding res using sn that deliver_try tgtL by (auto simp: try_dp_frame)
    moreover have "settled_order (fst (initial_report_dp_on A j X)) = settled_order st" "settled (fst (initial_report_dp_on A j X)) = settled st"
      using M by (auto simp: mono_step_dp_def X)
    ultimately show ?thesis using D(7) by (simp add: inv_outside_def X)
  qed
  have Cs: "inv_sources_via (fst (initial_report_dp_on A j X))"
  proof -
    have "sources_via (fst (initial_report_dp_on A j X)) = sources_via st" "settled_order (fst (initial_report_dp_on A j X)) = settled_order st"
      using M by (auto simp: mono_step_dp_def X)
    then show ?thesis using D(5) by (simp add: inv_sources_via_def X)
  qed
  show ?thesis unfolding inv_report_dp_on_def using inv3 Cs Ps Os RS IRs by blast
qed

lemma fold_initial_report_dp_on_inv:
  assumes "inv_report_dp_on A 0 X"
  shows "inv_report_dp_on A m (fold (initial_report_dp_on A) [0..<m] X)"
proof -
  have "inv_report_dp_on A j (fold (initial_report_dp_on A) [0..<j] X)" if "j \<le> m" for j
    using that
  proof (induction j)
    case 0 then show ?case using assms by simp
  next
    case (Suc j) then show ?case using initial_report_dp_on_inv by simp
  qed
  then show ?thesis by simp
qed

text \<open>One iteration of Additional Report, with Lemma 7: the report of \<open>t\<close> from \<open>u\<close> to
  \<open>v\<close> is not pruned, and the Try along the last edge makes it exact.\<close>
lemma additional_report_step_dp_on_inv:
  assumes I: "inv_report_dp_on A m X" and Q: "queue (fst X) \<noteq> []"
  shows "inv_report_dp_on A m (additional_report_step_dp_on A X)"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  define u where "u = hd (queue st)"
  define st1 where "st1 = st\<lparr>queue := tl (queue st)\<rparr>"
  define t where "t = hd (stack st u)"
  define x where "x = parent st u t"
  define ss where "ss = filter A (sources_via st x u)"
  have res: "additional_report_step_dp_on A X = fold (\<lambda>s. try_dp s x t None) ss (st1, a)"
    by (simp add: additional_report_step_dp_on_def X Let_def u_def st1_def t_def x_def ss_def)
  note D = inv_report_dp_on_D[OF I]
  have IQ: "distinct (queue st)" "\<And>w. w \<in> set (queue st) \<Longrightarrow> w < n \<and> stack st w \<noteq> []
     \<and> distance st w (hd (stack st w)) = Some (stack_key st w (hd (stack st w)))
     \<and> parent st w (hd (stack st w)) = stack_pred a w (hd (stack st w))"
    using D(9) by (auto simp: inv_queue_dp_def X)
  have Qd: "queue st = u # tl (queue st)" using Q by (simp add: u_def X)
  have uQ: "u \<in> set (queue st)" using Qd by (metis list.set_intros(1))
  have un: "u < n" "stack st u \<noteq> []" using IQ(2)[OF uQ] by auto
  have Ru: "inv_row_dp X u" using D(1)[OF un(1)] .
  note RUD = inv_row_dp_D[OF Ru, unfolded X fst_conv snd_conv]
  have ns: "\<not> settled st u t" using RUD(3) un(2) by (simp add: inv_stack_dp_def t_def)
  have tu: "t \<noteq> u" using ns RUD(5) inv_settled_order_settled[OF RUD(1)] by auto
  have xt: "(x, t) \<in> set es"
    using deliver_edge[OF Ru _ tu un(1)] un(2) by (simp add: X x_def t_def)
  have ssn: "set ss \<subseteq> {..<n}" using D(5) by (auto simp: inv_sources_via_def X ss_def)
  have X1: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st1, a) v" "inv_cache (st1, a)" "inv_queue_dp (st1, a)"
  proof -
    fix v assume v: "v < n"
    have "inv_row_dp (st1, a) v \<longleftrightarrow> inv_row_dp (st, a) v"
      unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def by (simp add: st1_def)
    then show "inv_row_dp (st1, a) v" using D(1)[OF v] by (simp add: X)
  next
    show "inv_cache (st1, a)" using D(8) unfolding inv_cache_def Let_def by (simp add: st1_def X)
    have tlsub: "set (tl (queue st)) \<subseteq> set (queue st)" by (cases "queue st") auto
    show "inv_queue_dp (st1, a)" using IQ tlsub by (auto simp: inv_queue_dp_def st1_def distinct_tl)
  qed
  note FI = fold_try_dp_inv[OF X1 xt ssn]
  have M2: "mono_step_dp (st1, a) (additional_report_step_dp_on A X)" unfolding res by (rule mono_step_dp_fold_try)
  have fr: "settled_order (fst (additional_report_step_dp_on A X)) = settled_order st"
    "settled (fst (additional_report_step_dp_on A X)) = settled st"
    "sources_via (fst (additional_report_step_dp_on A X)) = sources_via st"
    "edge_pointer (fst (additional_report_step_dp_on A X)) = edge_pointer st"
    unfolding res fold_try_dp_frame by (simp_all add: st1_def)
  have topk1: "top_key_dp (st1, a) = top_key_dp X" by (simp add: top_key_dp_def fun_eq_iff st1_def X split: list.splits)
  have tg: "next_target (fst (additional_report_step_dp_on A X)) = next_target st"
    "unsettled (fst (additional_report_step_dp_on A X)) = unsettled st" using fr by simp_all
  have tk: "target_key (fst (additional_report_step_dp_on A X)) = target_key st" using fr(2) target_key_same by blast
  have RS: "report_set A (fst (additional_report_step_dp_on A X))"
    by (rule report_set_same[OF D(10)]) (use fr in \<open>simp_all add: X\<close>)
  have IRs: "\<forall>e<m. \<forall>v<n. A v \<longrightarrow> unsettled (fst (additional_report_step_dp_on A X)) v \<noteq> {} \<longrightarrow>
      es!e = (v, tree_first_hop v (next_target (fst (additional_report_step_dp_on A X)) v)) \<longrightarrow> obligation_dp (additional_report_step_dp_on A X) v"
  proof (intro allI impI)
    fix e v
    assume e: "e < m" and v: "v < n" and Av: "A v" and ne': "unsettled (fst (additional_report_step_dp_on A X)) v \<noteq> {}"
      and ee': "es!e = (v, tree_first_hop v (next_target (fst (additional_report_step_dp_on A X)) v))"
    have ne: "unsettled st v \<noteq> {}" and ee: "es!e = (v, tree_first_hop v (next_target st v))" using ne' ee' tg by auto
    have O: "obligation_dp X v" using I e v Av ne ee by (auto simp: inv_report_dp_on_def X)
    define tv where "tv = next_target st v"
    define uv where "uv = tree_first_hop v tv"
    have top_mono: "top_le_target_dp X z \<Longrightarrow> top_le_target_dp (additional_report_step_dp_on A X) z" for z
    proof -
      assume "top_le_target_dp X z"
      moreover have "target_key st1 = target_key st" by (rule target_key_same) (simp add: st1_def)
      ultimately have "top_le_target_dp (st1, a) z" using topk1 by (simp add: top_le_target_dp_def X)
      then show ?thesis using mono_step_dp_top_le_target[OF M2] by blast
    qed
    have ng: "\<not> top_le_target_dp X z \<Longrightarrow> \<not> top_le_target_dp (additional_report_step_dp_on A X) z \<or> z \<in> set (queue (fst (additional_report_step_dp_on A X)))" for z
    proof -
      assume ngz: "\<not> top_le_target_dp X z"
      show ?thesis
      proof (cases "top_key_dp (additional_report_step_dp_on A X) z = top_key_dp (st1, a) z")
        case True then show ?thesis using ngz tk topk1 by (simp add: top_le_target_dp_def X)
      next
        case False then show ?thesis using M2 by (auto simp: mono_step_dp_def)
      qed
    qed
    have Qm: "set (tl (queue st)) \<subseteq> set (queue (fst (additional_report_step_dp_on A X)))"
      using M2 by (simp add: mono_step_dp_def st1_def)
    show "obligation_dp (additional_report_step_dp_on A X) v"
    proof (cases "tv \<in> set (settled_order st uv)")
      case True
      then have "top_le_target_dp X v" using O by (simp add: obligation_dp_def Let_def tv_def uv_def X)
      then show ?thesis using top_mono True tg fr by (simp add: obligation_dp_def Let_def tv_def uv_def)
    next
      case False
      have disj: "top_le_target_dp X v \<or> \<not> top_le_target_dp X uv \<or> uv \<in> set (queue st)"
        using O False by (simp add: obligation_dp_def Let_def tv_def uv_def X)
      have "top_le_target_dp (additional_report_step_dp_on A X) v \<or> \<not> top_le_target_dp (additional_report_step_dp_on A X) uv
          \<or> uv \<in> set (queue (fst (additional_report_step_dp_on A X)))"
      proof -
        { assume "top_le_target_dp X v" then have ?thesis using top_mono by blast }
        moreover
        { assume "\<not> top_le_target_dp X uv" then have ?thesis using ng by blast }
        moreover
        { assume inQ: "uv \<in> set (queue st)" and gu: "top_le_target_dp X uv"
          have ?thesis
          proof (cases "uv = u")
            case False
            then have "uv \<in> set (tl (queue st))" using inQ Qd by (metis set_ConsD)
            then show ?thesis using Qm by blast
          next
            case True
            have LV: "inv_settled_order (length (settled_order st v)) st v" using D(2)[OF v] by (simp add: X)
            have vL: "v \<in> set (settled_order st v)" using inv_row_dp_D(5)[OF D(1)[OF v]] by (simp add: X)
            have tvu: "tv \<in> unsettled st v" using next_target_props(1)[OF ne] tv_def by simp
            have tvv: "reachable v tv" "tv \<notin> set (settled_order st v)" using tvu inv_settled_order_unsettled[OF LV] by auto
            have tvnv: "tv \<noteq> v" using tvv(2) vL by auto
            note SP = tree_first_hop_props[OF tvv(1) tvnv]
            have on_tree_path: "on_tree_path v tv uv" using SP(1) uv_def by simp
            have uvn: "uv < n" using tree_first_hop_edge[OF tvv(1) tvnv] E_V uv_def by auto
            have Luv: "inv_settled_order (length (settled_order st uv)) st uv" using D(2)[OF uvn] by (simp add: X)
            have tu': "tv \<in> unsettled st uv" using path_prefix(2)[OF LV Luv ne tv_def on_tree_path False] .
            have len: "length (settled_order st v) \<le> length (settled_order st uv)"
              using report_set_D(2)[OF D(10)[unfolded X fst_conv] Av ne uvn] tu' by blast
            note PP = path_prop_rows[OF LV Luv ne tv_def on_tree_path False len]
            note GH = top_le_target_dp_hd[OF D(1)[OF uvn] gu]
            have ttv: "t = tv" using GH(3) PP(3) True t_def by (simp add: X)
            have uvt: "u \<noteq> tv" using tu ttv by simp
            have xx: "x = tree_parent u tv" using GH(7) PP(3) True ttv x_def by (simp add: X)
            note PK = pruning_key[OF tvv(1) tvnv uv_def[unfolded True] uvt]
            have xv: "x = tree_parent v tv" "x \<noteq> v" "tree_first_hop v x = u" using PK xx by auto
            have xL: "x \<in> set (settled_order st v)" using target_parent_settled(1)[OF LV ne tv_def tvnv] xv(1) by simp
            have vC: "v \<in> set ss" using D(5) v xv xL Av by (auto simp: inv_sources_via_def X ss_def)
            have ne1: "unsettled (fst (st1, a)) v \<noteq> {}" "t = next_target (fst (st1, a)) v"
              using ne ttv tv_def by (simp_all add: st1_def)
            have "top_le_target_dp (fold (\<lambda>s. try_dp s x t None) ss (st1, a)) v"
              using fold_try_dp_target[OF X1 xt ssn vC ne1] xv(1) ttv by blast
            then show ?thesis unfolding res by simp
          qed }
        ultimately show ?thesis using disj by blast
      qed
      then show ?thesis using False tg fr by (simp add: obligation_dp_def Let_def tv_def uv_def)
    qed
  qed
  have Os: "inv_outside (fst (additional_report_step_dp_on A X))"
  proof -
    have "stack (fst (additional_report_step_dp_on A X)) y = stack st y" if "y \<ge> n" for y
    proof -
      have "y \<notin> set ss" using ssn that by auto
      then show ?thesis unfolding res using fold_try_dp_stack_other by (simp add: st1_def)
    qed
    then show ?thesis using D(7) fr by (simp add: inv_outside_def X)
  qed
  have Cs: "inv_sources_via (fst (additional_report_step_dp_on A X))" using D(5) fr by (simp add: inv_sources_via_def X)
  have Ps: "inv_edge_pointer (fst (additional_report_step_dp_on A X))" using D(6) fr by (simp add: inv_edge_pointer_def X)
  show ?thesis unfolding inv_report_dp_on_def using FI[folded res] Cs Ps Os RS IRs by blast
qed

text \<open>Lemmas 4 and 7: when \<open>Q\<close> is empty, every source of \<open>A\<close> with an unsettled vertex
  has its target at the top of its stack, with the exact key.\<close>
lemma report_dp_on_end_top_le_target:
  assumes I: "inv_report_dp_on A m X" and Q: "queue (fst X) = []"
  shows "A v \<Longrightarrow> unsettled (fst X) v \<noteq> {} \<Longrightarrow> top_le_target_dp X v"
proof (induction "edge_count v (next_target (fst X) v)" arbitrary: v rule: less_induct)
  case less
  note D = inv_report_dp_on_D[OF I]
  have v: "v < n" using report_set_D(1)[OF D(10) less.prems(1)] .
  define t where "t = next_target (fst X) v"
  define u where "u = tree_first_hop v t"
  have LV: "inv_settled_order (length (settled_order (fst X) v)) (fst X) v" using D(2)[OF v] .
  have vL: "v \<in> set (settled_order (fst X) v)" using inv_row_dp_D(5)[OF D(1)[OF v]] .
  have tvu: "t \<in> unsettled (fst X) v" using next_target_props(1)[OF less.prems(2)] t_def by simp
  have tv': "reachable v t" "t \<notin> set (settled_order (fst X) v)" using tvu inv_settled_order_unsettled[OF LV] by auto
  have tv: "t \<noteq> v" "reachable v t" using tv' vL by auto
  note SE = tree_first_hop_edge[OF tv(2) tv(1)]
  obtain e where e: "e < m" "es!e = (v,u)" using SE(1) u_def by (auto simp: in_set_conv_nth)
  have O: "obligation_dp X v" using I e v less.prems by (auto simp: inv_report_dp_on_def u_def t_def)
  show ?case
  proof (cases "t \<in> set (settled_order (fst X) u)")
    case True then show ?thesis using O by (simp add: obligation_dp_def Let_def t_def u_def)
  next
    case False
    have disj: "top_le_target_dp X v \<or> \<not> top_le_target_dp X u" using O False Q by (auto simp: obligation_dp_def Let_def t_def u_def)
    have un: "u < n" using SE(1) E_V u_def by auto
    have on_tree_path: "on_tree_path v t u" using tree_first_hop_props(1)[OF tv(2) tv(1)] u_def by simp
    have LU: "inv_settled_order (length (settled_order (fst X) u)) (fst X) u" using D(2)[OF un] .
    have tu: "t \<in> unsettled (fst X) u" using path_prefix(2)[OF LV LU less.prems(2) t_def on_tree_path False] .
    have len: "length (settled_order (fst X) v) \<le> length (settled_order (fst X) u)"
      using report_set_D(2)[OF D(10) less.prems un] tu by blast
    note PP = path_prop_rows[OF LV LU less.prems(2) t_def on_tree_path False len]
    have Au: "A u"
    proof -
      have "length (settled_order (fst X) u) = length (settled_order (fst X) v)"
        using inv_settled_order_len_eq[OF LV LU PP(1)] .
      then show ?thesis using report_set_D(3)[OF D(10) less.prems un PP(2)] by blast
    qed
    have "edge_count u t < edge_count v t"
    proof -
      have "the (\<delta> v t) = the (\<delta> v u) \<oplus> the (\<delta> u t)" using on_tree_path_split[OF on_tree_path] by simp
      then show ?thesis using SE(2) u_def by (simp add: edge_count_def edge_dist_pair_def dist_pair_add_def)
    qed
    then have "top_le_target_dp X u" using less.hyps[OF _ Au PP(2)] PP(3) t_def by simp
    then show ?thesis using disj by simp
  qed
qed

lemma report_dp_on_end:
  assumes I: "inv_report_dp_on A m X" and Q: "queue (fst X) = []" and Av: "A v"
  shows "unsettled (fst X) v \<noteq> {} \<Longrightarrow> stack (fst X) v \<noteq> [] \<and> hd (stack (fst X) v) = next_target (fst X) v
      \<and> distance (fst X) v (next_target (fst X) v) = Some (the (\<delta> v (next_target (fst X) v)))
      \<and> parent (fst X) v (next_target (fst X) v) = tree_parent v (next_target (fst X) v)"
    "unsettled (fst X) v = {} \<Longrightarrow> stack (fst X) v = []"
proof -
  note D = inv_report_dp_on_D[OF I]
  have v: "v < n" using report_set_D(1)[OF D(10) Av] .
  show "unsettled (fst X) v \<noteq> {} \<Longrightarrow> stack (fst X) v \<noteq> [] \<and> hd (stack (fst X) v) = next_target (fst X) v
      \<and> distance (fst X) v (next_target (fst X) v) = Some (the (\<delta> v (next_target (fst X) v)))
      \<and> parent (fst X) v (next_target (fst X) v) = tree_parent v (next_target (fst X) v)"
    using top_le_target_dp_hd[OF D(1)[OF v] report_dp_on_end_top_le_target[OF I Q Av]] by simp
  show "unsettled (fst X) v = {} \<Longrightarrow> stack (fst X) v = []"
  proof (rule ccontr)
    assume un: "unsettled (fst X) v = {}" and ne: "stack (fst X) v \<noteq> []"
    note RD = inv_row_dp_D[OF D(1)[OF v]]
    define h where "h = hd (stack (fst X) v)"
    have hin: "h \<in> set (stack (fst X) v)" using ne by (simp add: h_def)
    have uh: "\<not> settled (fst X) v h" using RD(3) ne by (simp add: inv_stack_dp_def h_def Let_def)
    have hL: "h \<notin> set (settled_order (fst X) v)" using uh inv_settled_order_settled[OF RD(1)] by simp
    have "distance (fst X) v h \<noteq> None" using RD(3) hin uh by (auto simp: inv_stack_dp_def Let_def)
    then have "reachable v h" using distance_dp_lower(1)[OF RD(1) RD(2) hL] by simp
    then show False using un uh by (auto simp: unsettled'_def)
  qed
qed


subsection \<open>Termination of Report\<close>

text \<open>As for PR\&R (Lemma 9), with the predecessor in the key: a pair \<open>(u, (x,t))\<close> is
  \<^emph>\<open>available\<close> while it may still trigger a scan of \<open>C[x,u]\<close>.\<close>
definition available_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "available_dp X u xt \<longleftrightarrow> (let st = fst X; x = fst xt; t = snd xt; k = (the (\<delta> u x) \<oplus> edge_dist_pair x t, t, x);
     k' = (stack_key st u t, t, stack_pred (snd X) u t) in
     \<not> settled st u t \<and> reachable u x \<and>
     (t \<notin> set (stack st u) \<or> k < k' \<or> (k' = k \<and> u \<in> set (queue st) \<and> stack st u \<noteq> [] \<and> hd (stack st u) = t)))"

definition Phi_scan_dp :: "'w dp_state \<Rightarrow> nat" where
  "Phi_scan_dp X = (\<Sum>u<n. \<Sum>e<m. if available_dp X u (es!e) then Suc (length (sources_via (fst X) (fst (es!e)) u)) else 0)"

definition stack_sorted_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> bool" where
  "stack_sorted_dp X s \<longleftrightarrow> sorted_wrt (\<lambda>p q. (stack_key (fst X) s p, p, stack_pred (snd X) s p) < (stack_key (fst X) s q, q, stack_pred (snd X) s q))
     (stack (fst X) s)"

lemma inv_stack_dp_sorted: "inv_stack_dp X s \<Longrightarrow> stack_sorted_dp X s"
  by (simp add: inv_stack_dp_def stack_sorted_dp_def Let_def)

lemma available_offer_dp:
  assumes H: "stack_sorted_dp X s" and A: "available_dp (offer_dp s t X) u xt"
  shows "available_dp X u xt"
proof (cases rule: offer_dp_cases[of s t X])
  case nop then show ?thesis using A by simp
next
  case (push d)
  obtain x t' where xt: "xt = (x,t')" by (cases xt)
  let ?st = "fst X" and ?a = "snd X"
  show ?thesis
  proof (cases "u = s")
    case False
    then show ?thesis using A push(4) by (auto simp: available_dp_def xt Let_def split: if_splits)
  next
    case [simp]: True
    show ?thesis
    proof (cases "t' = t")
      case [simp]: True
      have key_le: "(the (\<delta> s x) \<oplus> edge_dist_pair x t, t, x) \<le> (d, t, parent ?st s t)" and base: "\<not> settled ?st s t" "reachable s x"
        using A push(4) by (auto simp: available_dp_def xt Let_def)
      show ?thesis
      proof (cases "t \<in> set (stack ?st s)")
        case False then show ?thesis using base by (simp add: available_dp_def xt Let_def)
      next
        case tin: True
        obtain h hs where hh: "stack ?st s = h # hs" using tin by (cases "stack ?st s") auto
        have "(d, t, parent ?st s t) < (stack_key ?st s h, h, stack_pred ?a s h)"
          using push(3) hh by (simp add: top_key_dp_def)
        also have "(stack_key ?st s h, h, stack_pred ?a s h) \<le> (stack_key ?st s t, t, stack_pred ?a s t)"
          using H tin hh by (auto simp: stack_sorted_dp_def le_less)
        finally have lt: "(d, t, parent ?st s t) < (stack_key ?st s t, t, stack_pred ?a s t)" .
        have "(the (\<delta> s x) \<oplus> edge_dist_pair x t, t, x) < (stack_key ?st s t, t, stack_pred ?a s t)"
          using le_less_trans[OF key_le lt] .
        then show ?thesis using base by (auto simp: available_dp_def xt Let_def)
      qed
    next
      case False
      then show ?thesis using A push(4) by (auto simp: available_dp_def xt Let_def)
    qed
  qed
qed

lemma Phi_scan_dp_mono:
  assumes "\<And>u xt. u < n \<Longrightarrow> available_dp X' u xt \<Longrightarrow> available_dp X u xt" "sources_via (fst X') = sources_via (fst X)"
  shows "Phi_scan_dp X' \<le> Phi_scan_dp X"
  unfolding Phi_scan_dp_def using assms by (intro sum_mono) auto

lemma Phi_scan_dp_try:
  assumes H: "stack_sorted_dp X s"
  shows "Phi_scan_dp (try_dp s x t e X) \<le> Phi_scan_dp X"
proof -
  consider (skip) "try_dp s x t e X = X" | (go) Y where "try_dp s x t e X = offer_dp s t Y" "fst Y = fst X \<or> fst Y = relax s x t (fst X)"
    "stack_pred (snd Y) = stack_pred (snd X)"
    by (rule try_dp_cases)
  then show ?thesis
  proof cases
    case skip then show ?thesis by simp
  next
    case (go Y)
    have eqs: "stack (fst Y) = stack (fst X)" "stack_key (fst Y) = stack_key (fst X)" "settled (fst Y) = settled (fst X)"
      "queue (fst Y) = queue (fst X)" "sources_via (fst Y) = sources_via (fst X)" using go(2) by (auto simp: relax_frame)
    have avY: "available_dp Y u xt = available_dp X u xt" for u xt
      unfolding available_dp_def Let_def eqs go(3) ..
    have HY: "stack_sorted_dp Y s" using H unfolding stack_sorted_dp_def eqs go(3) .
    have "available_dp (offer_dp s t Y) u xt \<Longrightarrow> available_dp X u xt" for u xt
      using available_offer_dp[OF HY] avY by blast
    moreover have "sources_via (fst (offer_dp s t Y)) = sources_via (fst X)" using offer_dp_frame(6)[where X=Y] eqs(5) by simp
    ultimately show ?thesis unfolding go(1) by (intro Phi_scan_dp_mono) auto
  qed
qed

lemma fold_try_dp_Phi:
  assumes "\<And>v. v < n \<Longrightarrow> inv_row_dp X v" "inv_cache X" "inv_queue_dp X" "(x, t) \<in> set es" "set ss \<subseteq> {..<n}"
  shows "Phi_scan_dp (fold (\<lambda>s. try_dp s x t None) ss X) \<le> Phi_scan_dp X"
  using assms
proof (induction ss arbitrary: X)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  have an: "a < n" using Cons.prems(5) by simp
  note TI = try_dp_inv[OF Cons.prems(1-3) an Cons.prems(4), of None]
  have I': "\<And>w. w < n \<Longrightarrow> inv_row_dp (try_dp a x t None X) w" "inv_cache (try_dp a x t None X)" "inv_queue_dp (try_dp a x t None X)"
    using TI by (simp_all add: try_edge_ok_def)
  have "Phi_scan_dp (try_dp a x t None X) \<le> Phi_scan_dp X"
    by (rule Phi_scan_dp_try) (use inv_stack_dp_sorted inv_row_dp_D(3) Cons.prems(1) an in blast)
  then show ?case using Cons.IH[OF I' Cons.prems(4)] Cons.prems(5) by simp
qed

lemma Phi_stack_offer_dp: "s < n \<Longrightarrow> Phi_stack (fst (offer_dp s t X)) \<le> Suc (Phi_stack (fst X))"
proof (cases rule: offer_dp_cases[of s t X])
  case nop then show ?thesis by simp
next
  case (push d)
  assume sn: "s < n"
  have "(\<Sum>j<n. length (stack (fst (offer_dp s t X)) j)) + 0 \<le> (\<Sum>j<n. (if j = s then Suc (length (stack (fst X) j)) else length (stack (fst X) j)))"
    by (rule sum_lessThan_point[OF sn]) (use push(4) in \<open>auto simp: length_removeAll_less_eq\<close>)
  also have "\<dots> = Suc (\<Sum>j<n. length (stack (fst X) j))"
    using sn by (simp add: sum.distrib[symmetric] if_distrib sum.If_cases Int_absorb1)
      (metis Diff_eq finite_lessThan lessThan_iff sum.remove)
  finally show ?thesis by (simp add: Phi_stack_def)
qed

lemma offer_dp_Phi_other[simp]:
  "Phi_settle (fst (offer_dp s t X)) = Phi_settle (fst X)" "Phi_pointer (fst (offer_dp s t X)) = Phi_pointer (fst X)"
  by (simp_all add: Phi_settle_def Phi_pointer_def offer_dp_frame)


lemma try_dp_Phi:
  assumes "s < n"
  shows "Phi_stack (fst (try_dp s x t e X)) \<le> Suc (Phi_stack (fst X))"
    "Phi_settle (fst (try_dp s x t e X)) = Phi_settle (fst X)" "Phi_pointer (fst (try_dp s x t e X)) = Phi_pointer (fst X)"
proof -
  have "Phi_stack (fst (try_dp s x t e X)) \<le> Suc (Phi_stack (fst X)) \<and> Phi_settle (fst (try_dp s x t e X)) = Phi_settle (fst X)
    \<and> Phi_pointer (fst (try_dp s x t e X)) = Phi_pointer (fst X)"
  proof (cases rule: try_dp_cases[of s x t e X])
    case skip then show ?thesis by simp
  next
    case (go Y)
    have eq: "Phi_stack (fst Y) = Phi_stack (fst X)" "Phi_settle (fst Y) = Phi_settle (fst X)" "Phi_pointer (fst Y) = Phi_pointer (fst X)"
      using go(2) by (auto simp: Phi_stack_def Phi_settle_def Phi_pointer_def relax_frame)
    show ?thesis unfolding go(1) using Phi_stack_offer_dp[OF assms, of t Y] eq by simp
  qed
  then show "Phi_stack (fst (try_dp s x t e X)) \<le> Suc (Phi_stack (fst X))"
    "Phi_settle (fst (try_dp s x t e X)) = Phi_settle (fst X)" "Phi_pointer (fst (try_dp s x t e X)) = Phi_pointer (fst X)"
    by auto
qed

lemma fold_try_dp_Phi_other:
  assumes "set ss \<subseteq> {..<n}"
  shows "Phi_stack (fst (fold (\<lambda>s. try_dp s x t None) ss X)) \<le> Phi_stack (fst X) + length ss"
    "Phi_settle (fst (fold (\<lambda>s. try_dp s x t None) ss X)) = Phi_settle (fst X)"
    "Phi_pointer (fst (fold (\<lambda>s. try_dp s x t None) ss X)) = Phi_pointer (fst X)"
  using assms
proof (induction ss arbitrary: X)
  case Nil
  { case 1 then show ?case by simp }
  { case 2 then show ?case by simp }
  { case 3 then show ?case by simp }
next
  case (Cons a ss)
  { case 1
    have "a < n" using 1 by simp
    note T = try_dp_Phi[OF this, of x t None X]
    show ?case using Cons.IH(1)[of "try_dp a x t None X"] 1 T(1) by simp }
  { case 2
    have "a < n" using 2 by simp
    note T = try_dp_Phi[OF this, of x t None X]
    show ?case using Cons.IH(2)[of "try_dp a x t None X"] 2 T(2) by simp }
  { case 3
    have "a < n" using 3 by simp
    note T = try_dp_Phi[OF this, of x t None X]
    show ?case using Cons.IH(3)[of "try_dp a x t None X"] 3 T(3) by simp }
qed

lemma additional_report_step_dp_on_Phi':
  assumes I: "inv_report_dp_on A m X" and Q: "queue (fst X) \<noteq> []"
  defines "k \<equiv> length (sources_via (fst X) (parent (fst X) (hd (queue (fst X))) (hd (stack (fst X) (hd (queue (fst X))))))
    (hd (queue (fst X))))"
  shows "Phi_scan_dp (additional_report_step_dp_on A X) + Suc k \<le> Phi_scan_dp X"
    "Phi_stack (fst (additional_report_step_dp_on A X)) \<le> Phi_stack (fst X) + k"
    "Phi_settle (fst (additional_report_step_dp_on A X)) = Phi_settle (fst X)"
    "Phi_pointer (fst (additional_report_step_dp_on A X)) = Phi_pointer (fst X)"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  define u where "u = hd (queue st)"
  define st1 where "st1 = st\<lparr>queue := tl (queue st)\<rparr>"
  define t where "t = hd (stack st u)"
  define x where "x = parent st u t"
  define ss where "ss = filter A (sources_via st x u)"
  have res: "additional_report_step_dp_on A X = fold (\<lambda>s. try_dp s x t None) ss (st1, a)"
    by (simp add: additional_report_step_dp_on_def X Let_def u_def st1_def t_def x_def ss_def)
  note D = inv_report_dp_on_D[OF I]
  have IQ: "distinct (queue st)" "\<And>w. w \<in> set (queue st) \<Longrightarrow> w < n \<and> stack st w \<noteq> []
     \<and> distance st w (hd (stack st w)) = Some (stack_key st w (hd (stack st w)))
     \<and> parent st w (hd (stack st w)) = stack_pred a w (hd (stack st w))"
    using D(9) by (auto simp: inv_queue_dp_def X)
  have Qd: "queue st = u # tl (queue st)" using Q by (simp add: u_def X)
  have uQ: "u \<in> set (queue st)" using Qd by (metis list.set_intros(1))
  have un: "u < n" "stack st u \<noteq> []" "distance st u t = Some (stack_key st u t)" "parent st u t = stack_pred a u t"
    using IQ(2)[OF uQ] by (auto simp: t_def)
  note RUD = inv_row_dp_D[OF D(1)[OF un(1)], unfolded X fst_conv snd_conv]
  have ns: "\<not> settled st u t" using RUD(3) un(2) by (simp add: inv_stack_dp_def t_def)
  have tL: "t \<notin> set (settled_order st u)" using ns inv_settled_order_settled[OF RUD(1)] by simp
  have DT: "x \<in> set (settled_order st u)" "(x, t) \<in> set es" "distance st u t = Some (the (\<delta> u x) \<oplus> edge_dist_pair x t)"
    using RUD(2) tL un(3) by (auto simp: inv_distance_dp_def x_def)
  have rx: "reachable u x" using DT(1) RUD(1) by (auto simp: inv_settled_order_def)
  have kk: "stack_key st u t = the (\<delta> u x) \<oplus> edge_dist_pair x t" using un(3) DT(3) by simp
  have kp: "stack_pred a u t = x" using un(4) x_def by simp
  obtain e0 where e0: "e0 < m" "es!e0 = (x,t)" using DT(2) by (auto simp: in_set_conv_nth)
  have av: "available_dp X u (es!e0)" using e0 ns rx kk kp uQ un(2)
    by (simp add: available_dp_def X t_def Let_def)
  have nav: "\<not> available_dp (st1, a) u (es!e0)"
  proof -
    have "u \<notin> set (tl (queue st))" using IQ(1) Qd by (metis distinct.simps(2))
    moreover have "t \<in> set (stack st u)" using un(2) by (simp add: t_def)
    ultimately show ?thesis using e0 kk kp by (auto simp: available_dp_def st1_def Let_def)
  qed
  have av1: "available_dp (st1, a) u' xt \<Longrightarrow> available_dp X u' xt" for u' xt
    using Qd by (auto simp: available_dp_def Let_def st1_def X dest: list.set_sel(2)) (metis list.set_intros(2))
  have "Phi_scan_dp (st1, a) + Suc (length (sources_via st x u)) \<le> Phi_scan_dp X"
    unfolding Phi_scan_dp_def
  proof (rule sum_lessThan_point[OF un(1)])
    fix j assume "j < n" "j \<noteq> u"
    show "(\<Sum>e<m. if available_dp (st1, a) j (es!e) then Suc (length (sources_via (fst (st1, a)) (fst (es!e)) j)) else 0)
       \<le> (\<Sum>e<m. if available_dp X j (es!e) then Suc (length (sources_via (fst X) (fst (es!e)) j)) else 0)"
      using av1 by (intro sum_mono) (auto simp: st1_def X)
  next
    show "(\<Sum>e<m. if available_dp (st1, a) u (es!e) then Suc (length (sources_via (fst (st1, a)) (fst (es!e)) u)) else 0)
        + Suc (length (sources_via st x u))
       \<le> (\<Sum>e<m. if available_dp X u (es!e) then Suc (length (sources_via (fst X) (fst (es!e)) u)) else 0)"
      by (rule sum_lessThan_point[OF e0(1)]) (use av1 av nav e0 in \<open>auto simp: st1_def X\<close>)
  qed
  moreover have X1: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st1, a) v" "inv_cache (st1, a)" "inv_queue_dp (st1, a)"
  proof -
    fix v assume v: "v < n"
    have "inv_row_dp (st1, a) v \<longleftrightarrow> inv_row_dp (st, a) v"
      unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def by (simp add: st1_def)
    then show "inv_row_dp (st1, a) v" using D(1)[OF v] by (simp add: X)
  next
    show "inv_cache (st1, a)" using D(8) unfolding inv_cache_def Let_def by (simp add: st1_def X)
    have tlsub: "set (tl (queue st)) \<subseteq> set (queue st)" by (cases "queue st") auto
    show "inv_queue_dp (st1, a)" using IQ tlsub by (auto simp: inv_queue_dp_def st1_def distinct_tl)
  qed
  moreover have ssn: "set ss \<subseteq> {..<n}" using D(5) by (auto simp: inv_sources_via_def X ss_def)
  moreover have kk: "k = length (sources_via st x u)" by (simp add: k_def X u_def t_def x_def)
  ultimately show "Phi_scan_dp (additional_report_step_dp_on A X) + Suc k \<le> Phi_scan_dp X"
    unfolding res using fold_try_dp_Phi[OF X1 DT(2)] by fastforce
  have lss: "length ss \<le> k" by (simp add: ss_def kk)
  note FO = fold_try_dp_Phi_other[OF ssn, of x t "(st1, a)"]
  show "Phi_stack (fst (additional_report_step_dp_on A X)) \<le> Phi_stack (fst X) + k"
    unfolding res using FO(1) lss by (simp add: X st1_def Phi_stack_def)
  show "Phi_settle (fst (additional_report_step_dp_on A X)) = Phi_settle (fst X)"
    "Phi_pointer (fst (additional_report_step_dp_on A X)) = Phi_pointer (fst X)"
    unfolding res using FO(2,3) by (simp_all add: X st1_def Phi_settle_def Phi_pointer_def)
qed

lemma additional_report_step_dp_on_Phi:
  assumes I: "inv_report_dp_on A m X" and Q: "queue (fst X) \<noteq> []"
  shows "Phi_scan_dp (additional_report_step_dp_on A X) < Phi_scan_dp X"
  using additional_report_step_dp_on_Phi'(1)[OF I Q] by simp

lemma report_dp_on_correct:
  assumes I: "inv_report_dp_on A 0 X"
  shows "inv_report_dp_on A m (report_dp_on A X)" "queue (fst (report_dp_on A X)) = []"
proof -
  have "inv_report_dp_on A m (report_dp_on A X) \<and> queue (fst (report_dp_on A X)) = []"
    unfolding report_dp_on_def
  proof (rule while_rule[where P = "inv_report_dp_on A m" and r = "measure Phi_scan_dp"])
    show "inv_report_dp_on A m (fold (initial_report_dp_on A) [0..<m] X)" by (rule fold_initial_report_dp_on_inv[OF I])
  next
    fix Y assume "inv_report_dp_on A m Y" "queue (fst Y) \<noteq> []"
    then show "inv_report_dp_on A m (additional_report_step_dp_on A Y)" "(additional_report_step_dp_on A Y, Y) \<in> measure Phi_scan_dp"
      using additional_report_step_dp_on_inv additional_report_step_dp_on_Phi by auto
  qed auto
  then show "inv_report_dp_on A m (report_dp_on A X)" "queue (fst (report_dp_on A X)) = []" by auto
qed

lemma report_dp_on_frame:
  assumes I: "inv_report_dp_on A 0 X"
  shows "settled_order (fst (report_dp_on A X)) = settled_order (fst X)" "settled (fst (report_dp_on A X)) = settled (fst X)"
    "\<And>v. \<not> A v \<Longrightarrow> stack (fst (report_dp_on A X)) v = stack (fst X) v \<and> stack_key (fst (report_dp_on A X)) v = stack_key (fst X) v
       \<and> stack_pred (snd (report_dp_on A X)) v = stack_pred (snd X) v
       \<and> distance (fst (report_dp_on A X)) v = distance (fst X) v \<and> parent (fst (report_dp_on A X)) v = parent (fst X) v
       \<and> first_hop (fst (report_dp_on A X)) v = first_hop (fst X) v"
proof -
  define P where "P Y \<longleftrightarrow> settled_order (fst Y) = settled_order (fst X) \<and> settled (fst Y) = settled (fst X)
     \<and> (\<forall>v. \<not> A v \<longrightarrow> stack (fst Y) v = stack (fst X) v \<and> stack_key (fst Y) v = stack_key (fst X) v
       \<and> stack_pred (snd Y) v = stack_pred (snd X) v
       \<and> distance (fst Y) v = distance (fst X) v \<and> parent (fst Y) v = parent (fst X) v \<and> first_hop (fst Y) v = first_hop (fst X) v)"
    for Y :: "'w dp_state"
  have offer_fr: "P (offer_dp s t Y)" if "P Y" "A s" for s t Y
  proof -
    have "\<not> A v \<Longrightarrow> v \<noteq> s" for v using that(2) by auto
    then show ?thesis using that(1) offer_dp_frame[where X=Y and s=s and t=t]
      by (cases rule: offer_dp_cases[of s t Y]) (auto simp: P_def)
  qed
  have try_fr: "P (try_dp s x t e Y)" if "P Y" "A s" for s x t e Y
  proof -
    consider (skip) "try_dp s x t e Y = Y" | (go) Z where "try_dp s x t e Y = offer_dp s t Z" "fst Z = fst Y \<or> fst Z = relax s x t (fst Y)"
      "stack_pred (snd Z) = stack_pred (snd Y)"
      by (rule try_dp_cases)
    then show ?thesis
    proof cases
      case skip then show ?thesis using that by simp
    next
      case (go Z)
      have "P Z"
      proof -
        have "\<not> A v \<Longrightarrow> v \<noteq> s" for v using that(2) by auto
        then show ?thesis using that(1) go(2,3) relax_dp_other[of _ t _ s x "fst Y"] by (auto simp: P_def relax_frame)
      qed
      then show ?thesis unfolding go(1) using offer_fr that(2) by blast
    qed
  qed
  have fold_fr: "P (fold (\<lambda>s. try_dp s x t e) ss Y)" if "P Y" "\<forall>s\<in>set ss. A s" for x t e ss Y
    using that
  proof (induction ss arbitrary: Y)
    case Nil then show ?case by simp
  next
    case (Cons a ss) then show ?case using try_fr[of Y a x t e] by simp
  qed
  have ir_fr: "P (initial_report_dp_on A j Y)" if "P Y" for j Y
  proof (cases "A (fst (es!j))")
    case False then show ?thesis using that by (cases Y) (simp add: initial_report_dp_on_def)
  next
    case True
    obtain st a where Y: "Y = (st, a)" by (cases Y)
    have p: "P (st\<lparr>edge_pointer := f\<rparr>, a)" for f using that by (simp add: P_def Y)
    show ?thesis using True p try_fr
      by (simp add: initial_report_dp_on_def Y Let_def deliver_dp_def)
  qed
  have fi_fr: "P (fold (initial_report_dp_on A) js Y)" if "P Y" for js Y
    using that
  proof (induction js arbitrary: Y)
    case Nil then show ?case by simp
  next
    case (Cons a js) then show ?case using ir_fr[of Y a] by simp
  qed
  have ar_fr: "P (additional_report_step_dp_on A Y)" if "P Y" for Y
  proof -
    obtain st a where Y: "Y = (st, a)" by (cases Y)
    have "P (st\<lparr>queue := q\<rparr>, a)" for q using that by (simp add: P_def Y)
    then show ?thesis by (simp add: additional_report_step_dp_on_def Y Let_def fold_fr)
  qed
  have "P (report_dp_on A X) \<and> inv_report_dp_on A m (report_dp_on A X)" unfolding report_dp_on_def
  proof (rule while_rule[where P = "\<lambda>Y. P Y \<and> inv_report_dp_on A m Y" and r = "measure Phi_scan_dp"])
    show "P (fold (initial_report_dp_on A) [0..<m] X) \<and> inv_report_dp_on A m (fold (initial_report_dp_on A) [0..<m] X)"
      using fold_initial_report_dp_on_inv[OF I] fi_fr[of X] by (simp add: P_def)
  next
    fix Y assume "P Y \<and> inv_report_dp_on A m Y" "queue (fst Y) \<noteq> []"
    then show "P (additional_report_step_dp_on A Y) \<and> inv_report_dp_on A m (additional_report_step_dp_on A Y)"
      "(additional_report_step_dp_on A Y, Y) \<in> measure Phi_scan_dp"
      using additional_report_step_dp_on_inv additional_report_step_dp_on_Phi ar_fr by auto
  qed auto
  then show "settled_order (fst (report_dp_on A X)) = settled_order (fst X)" "settled (fst (report_dp_on A X)) = settled (fst X)"
    "\<And>v. \<not> A v \<Longrightarrow> stack (fst (report_dp_on A X)) v = stack (fst X) v \<and> stack_key (fst (report_dp_on A X)) v = stack_key (fst X) v
       \<and> stack_pred (snd (report_dp_on A X)) v = stack_pred (snd X) v
       \<and> distance (fst (report_dp_on A X)) v = distance (fst X) v \<and> parent (fst (report_dp_on A X)) v = parent (fst X) v
       \<and> first_hop (fst (report_dp_on A X)) v = first_hop (fst X) v"
    by (auto simp: P_def)
qed

subsection \<open>Settling without relaxations\<close>

text \<open>Appending the target to the settled order keeps it a prefix of the order of
  distances, whatever happens to the other fields.\<close>
lemma settled_order_append_target:
  assumes L: "inv_settled_order (length (settled_order st v)) st v" and ne: "unsettled st v \<noteq> {}" and t: "t = next_target st v"
    and SO: "settled_order st' v = settled_order st v @ [t]" and SE: "settled st' v = (settled st v)(t := True)"
  shows "inv_settled_order (length (settled_order st' v)) st' v"
proof -
  have Lv: "distinct (settled_order st v)" "sorted_wrt (\<lambda>a b. \<kappa> v a < \<kappa> v b) (settled_order st v)"
    "set (settled_order st v) \<subseteq> reachable_set v"
    "\<forall>y\<in>set (settled_order st v). \<forall>z. reachable v z \<and> \<kappa> v z < \<kappa> v y \<longrightarrow> z \<in> set (settled_order st v)"
    "\<forall>z. settled st v z \<longleftrightarrow> z \<in> set (settled_order st v)"
    using L by (auto simp: inv_settled_order_def)
  have tu: "t \<in> unsettled st v" using next_target_props(1)[OF ne] t by simp
  have tL: "reachable v t" "t \<notin> set (settled_order st v)" using tu inv_settled_order_unsettled[OF L] by auto
  have lt: "\<kappa> v a < \<kappa> v t" if "a \<in> set (settled_order st v)" for a
  proof -
    have "a \<noteq> t" using that tL(2) by auto
    then have "\<kappa> v a \<noteq> \<kappa> v t" by (auto dest: kappa_inj)
    moreover have "\<not> \<kappa> v t < \<kappa> v a" using Lv(4) that tL by blast
    ultimately show ?thesis by auto
  qed
  have "card (set (settled_order st v)) < card (reachable_set v)"
  proof -
    have "set (settled_order st v) \<subset> reachable_set v" using Lv(3) tL by auto
    then show ?thesis by (simp add: psubset_card_mono)
  qed
  then have lenR: "length (settled_order st v) < card (reachable_set v)" using inv_settled_order_card[OF L] by simp
  have dc: "z \<in> set (settled_order st v @ [t])" if "y \<in> set (settled_order st v @ [t])" "reachable v z" "\<kappa> v z < \<kappa> v y" for y z
  proof (cases "y = t")
    case True
    then have "z \<notin> unsettled st v" using next_target_props(2)[OF ne, of z] that t by (auto simp: not_le[symmetric])
    then show ?thesis using that(2) inv_settled_order_unsettled[OF L] by auto
  next
    case False then show ?thesis using that Lv(4) by auto
  qed
  show ?thesis unfolding inv_settled_order_def SO SE
    using Lv tL lt lenR dc by (auto simp: sorted_wrt_append)
qed

lemma settle_dp_simps:
  "settled_order (settle_dp v x st) = (settled_order st)(v := settled_order st v @ [x])"
  "settled (settle_dp v x st) = update2 (settled st) v x True"
  "sources_via (settle_dp v x st) = (if v \<noteq> x then update2 (sources_via st) x (first_hop st v x) (v # sources_via st x (first_hop st v x)) else sources_via st)"
  "stack (settle_dp v x st) = (stack st)(v := dropWhile (update2 (settled st) v x True v) (stack st v))"
  "stack_key (settle_dp v x st) = stack_key st" "queue (settle_dp v x st) = queue st" "edge_pointer (settle_dp v x st) = edge_pointer st"
  "distance (settle_dp v x st) = distance st" "parent (settle_dp v x st) = parent st" "first_hop (settle_dp v x st) = first_hop st"
  by (simp_all add: settle_dp_def pop_settled_def settle_mark_def)

text \<open>Settling the target of \<open>s\<close>, whose entry is exact, keeps all invariants.\<close>
lemma settle_dp_rows:
  assumes R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st, a) v" and C: "inv_cache (st, a)" and SV: "inv_sources_via st"
    and P: "inv_edge_pointer st" and O: "inv_outside st"
    and s: "s < n" and ne: "unsettled st s \<noteq> {}" and t: "t = next_target st s"
    and Dt: "distance st s t = Some (the (\<delta> s t))" and Pt: "parent st s t = tree_parent s t"
  shows "\<And>v. v < n \<Longrightarrow> inv_row_dp (settle_dp s t st, a) v" "inv_cache (settle_dp s t st, a)"
    "inv_sources_via (settle_dp s t st)" "inv_edge_pointer (settle_dp s t st)" "inv_outside (settle_dp s t st)"
    "settled_order (settle_dp s t st) = (settled_order st)(s := settled_order st s @ [t])"
    "settled (settle_dp s t st) = update2 (settled st) s t True"
proof -
  note RS = inv_row_dp_D[OF R[OF s], unfolded fst_conv snd_conv]
  have tu: "t \<in> unsettled st s" using next_target_props(1)[OF ne] t by simp
  have tL: "t \<notin> set (settled_order st s)" "reachable s t" using tu inv_settled_order_unsettled[OF RS(1)] by auto
  have ts: "t \<noteq> s" using tL RS(5) by auto
  have St: "first_hop st s t = tree_first_hop s t"
  proof -
    have "first_hop st s t = (if parent st s t = s then t else tree_first_hop s (parent st s t))"
      using RS(2) tL(1) Dt by (auto simp: inv_distance_dp_def)
    then show ?thesis using tree_first_hop_unfold[OF tL(2) ts] Pt by simp
  qed
  let ?st' = "settle_dp s t st"
  show SO: "settled_order ?st' = (settled_order st)(s := settled_order st s @ [t])" "settled ?st' = update2 (settled st) s t True"
    by (simp_all add: settle_dp_simps)
  have Dtt: "distance st s t = \<delta> s t" using Dt tL(2) reachable_delta by fastforce
  have row_s: "inv_row_dp (?st', a) s"
  proof -
    have L': "inv_settled_order (length (settled_order ?st' s)) ?st' s"
      by (rule settled_order_append_target[OF RS(1) ne t]) (simp_all add: SO fun_eq_iff)
    have D1: "\<forall>z\<in>set (settled_order ?st' s). distance st s z = \<delta> s z \<and> (z \<noteq> s \<longrightarrow> parent st s z = tree_parent s z \<and> first_hop st s z = tree_first_hop s z)"
    proof
      fix z assume "z \<in> set (settled_order ?st' s)"
      then have "z \<in> set (settled_order st s) \<or> z = t" by (auto simp: SO)
      then show "distance st s z = \<delta> s z \<and> (z \<noteq> s \<longrightarrow> parent st s z = tree_parent s z \<and> first_hop st s z = tree_first_hop s z)"
        using RS(2) Dtt Pt St by (auto simp: inv_distance_dp_def)
    qed
    have D2: "\<forall>z. z \<notin> set (settled_order ?st' s) \<longrightarrow> distance st s z \<noteq> None \<longrightarrow>
         parent st s z \<in> set (settled_order ?st' s) \<and> (parent st s z, z) \<in> set es
         \<and> distance st s z = Some (the (\<delta> s (parent st s z)) \<oplus> edge_dist_pair (parent st s z) z)
         \<and> first_hop st s z = (if parent st s z = s then z else tree_first_hop s (parent st s z))"
    proof (intro allI impI)
      fix z assume z: "z \<notin> set (settled_order ?st' s)" and D: "distance st s z \<noteq> None"
      then have zL: "z \<notin> set (settled_order st s)" by (simp add: SO)
      then show "parent st s z \<in> set (settled_order ?st' s) \<and> (parent st s z, z) \<in> set es
         \<and> distance st s z = Some (the (\<delta> s (parent st s z)) \<oplus> edge_dist_pair (parent st s z) z)
         \<and> first_hop st s z = (if parent st s z = s then z else tree_first_hop s (parent st s z))"
        using RS(2) D by (auto simp: inv_distance_dp_def SO)
    qed
    have D': "inv_distance_dp ?st' s"
      unfolding inv_distance_dp_def settle_dp_simps(8-10) using D1 D2 by blast
    have H': "inv_stack_dp (?st', a) s"
    proof -
      let ?P = "update2 (settled st) s t True s"
      have Hv: "distinct (stack st s)" "sorted_wrt (\<lambda>p q. (stack_key st s p, p, stack_pred a s p) < (stack_key st s q, q, stack_pred a s q)) (stack st s)"
        "\<forall>z\<in>set (stack st s). z < n \<and> (\<not> settled st s z \<longrightarrow> distance st s z \<noteq> None
           \<and> (the (distance st s z), parent st s z) \<le> (stack_key st s z, stack_pred a s z))"
        using RS(3) by (auto simp: inv_stack_dp_def)
      have Hs: "stack ?st' s = dropWhile ?P (stack st s)" by (simp add: settle_dp_simps)
      have dw: "dropWhile ?P (stack st s) = drop (length (takeWhile ?P (stack st s))) (stack st s)"
        by (metis append_eq_conv_conj takeWhile_dropWhile_id)
      have sub: "set (stack ?st' s) \<subseteq> set (stack st s)" using Hs set_dropWhileD by fastforce
      have nsub: "\<not> settled ?st' s z \<Longrightarrow> \<not> settled st s z" for z by (simp add: SO split: if_splits)
      show ?thesis unfolding inv_stack_dp_def Let_def fst_conv snd_conv
      proof (intro conjI ballI impI)
        show "distinct (stack ?st' s)" using Hv(1) Hs dw by (simp add: distinct_drop)
        show "sorted_wrt (\<lambda>p q. (stack_key ?st' s p, p, stack_pred a s p) < (stack_key ?st' s q, q, stack_pred a s q)) (stack ?st' s)"
          using Hv(2) Hs dw by (simp add: settle_dp_simps sorted_wrt_drop)
      next
        fix z assume zin: "z \<in> set (stack ?st' s)"
        then show "z < n" using Hv(3) sub by blast
        assume "\<not> settled ?st' s z"
        then have "\<not> settled st s z" by (rule nsub)
        then show "distance ?st' s z \<noteq> None" "(the (distance ?st' s z), parent ?st' s z) \<le> (stack_key ?st' s z, stack_pred a s z)"
          using Hv(3) sub zin by (auto simp: settle_dp_simps)
      next
        assume "stack ?st' s \<noteq> []"
        then show "\<not> settled ?st' s (hd (stack ?st' s))"
          using Hs hd_dropWhile[of ?P "stack st s"] by (simp add: SO)
      qed
    qed
    show ?thesis unfolding inv_row_dp_def using L' D' H' RS(5) SO(1) by simp
  qed
  have row_other: "inv_row_dp (?st', a) v" if v: "v < n" "v \<noteq> s" for v
  proof -
    have "inv_row_dp (?st', a) v \<longleftrightarrow> inv_row_dp (st, a) v"
      unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def fst_conv snd_conv
      using v(2) by (simp add: settle_dp_simps)
    then show ?thesis using R[OF v(1)] by simp
  qed
  show "\<And>v. v < n \<Longrightarrow> inv_row_dp (?st', a) v" using row_s row_other by blast
  show "inv_cache (?st', a)"
    unfolding inv_cache_def Let_def fst_conv snd_conv
  proof (intro allI impI)
    fix e y z assume e: "e < m" and c: "cache a e = Some (y, z)"
    have old: "y \<in> set (settled_order st (fst (es!e))) \<and> (y, z) \<in> set es
       \<and> (\<not> settled st (fst (es!e)) z \<longrightarrow> distance st (fst (es!e)) z \<noteq> None
            \<and> (the (distance st (fst (es!e)) z), parent st (fst (es!e)) z) \<le> (the (\<delta> (fst (es!e)) y) \<oplus> edge_dist_pair y z, y))"
      using C e c by (auto simp: inv_cache_def Let_def)
    show "y \<in> set (settled_order ?st' (fst (es!e))) \<and> (y, z) \<in> set es
       \<and> (\<not> settled ?st' (fst (es!e)) z \<longrightarrow> distance ?st' (fst (es!e)) z \<noteq> None
            \<and> (the (distance ?st' (fst (es!e)) z), parent ?st' (fst (es!e)) z) \<le> (the (\<delta> (fst (es!e)) y) \<oplus> edge_dist_pair y z, y))"
      using old by (auto simp: SO settle_dp_simps split: if_splits)
  qed
  show "inv_sources_via ?st'"
  proof -
    have Csim: "sources_via ?st' = update2 (sources_via st) t (tree_first_hop s t) (s # sources_via st t (tree_first_hop s t))"
      using ts St by (simp add: settle_dp_simps)
    have snotin: "s \<notin> set (sources_via st t (tree_first_hop s t))" using SV tL(1) by (auto simp: inv_sources_via_def)
    show ?thesis unfolding inv_sources_via_def Csim SO(1)
    proof (intro allI)
      fix x u
      show "distinct (update2 (sources_via st) t (tree_first_hop s t) (s # sources_via st t (tree_first_hop s t)) x u) \<and>
           set (update2 (sources_via st) t (tree_first_hop s t) (s # sources_via st t (tree_first_hop s t)) x u) =
           {v. v < n \<and> v \<noteq> x \<and> x \<in> set (((settled_order st)(s := settled_order st s @ [t])) v) \<and> tree_first_hop v x = u}"
      proof (cases "x = t \<and> u = tree_first_hop s t")
        case True
        then show ?thesis using SV snotin s ts by (auto simp: inv_sources_via_def)
      next
        case False
        then show ?thesis using SV by (auto simp: inv_sources_via_def)
      qed
    qed
  qed
  show "inv_edge_pointer ?st'" using P unfolding inv_edge_pointer_def SO settle_dp_simps by (auto simp: nth_append)
  show "inv_outside ?st'" using O s unfolding inv_outside_def SO settle_dp_simps by auto
qed

subsection \<open>The whole algorithm\<close>

definition initial_aux :: dp_aux where
  "initial_aux = \<lparr>stack_pred = (\<lambda>_ _. 0), cache = (\<lambda>_. None)\<rparr>"

definition init_source_dp :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "init_source_dp s st = settle_dp s s (st\<lparr>distance := update2 (distance st) s s (Some (0,0))\<rparr>)"

text \<open>Run: every source settles the top of its stack.\<close>
definition run_source_dp :: "nat \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "run_source_dp s X = (if stack (fst X) s \<noteq> [] then (settle_dp s (hd (stack (fst X) s)) (fst X), snd X) else X)"

definition round_dp :: "'w dp_state \<Rightarrow> 'w dp_state" where
  "round_dp X = fold run_source_dp [0..<n] (report_dp_on (\<lambda>v. v < n) X)"

text \<open>Initialization, then \<open>n - 1\<close> rounds of Report and Run, as in PR\&R.\<close>
definition prr_double_pruned_run :: "'w dp_state" where
  "prr_double_pruned_run = (round_dp ^^ (n - 1)) (fold init_source_dp [0..<n] initial_state, initial_aux)"

definition prr_double_pruned :: "'w prr_state" where
  "prr_double_pruned = fst prr_double_pruned_run"

definition inv_round_dp :: "nat \<Rightarrow> 'w dp_state \<Rightarrow> bool" where
  "inv_round_dp k X \<longleftrightarrow> inv_rows_dp X \<and> (\<forall>v<n. unsettled (fst X) v \<noteq> {} \<longrightarrow> length (settled_order (fst X) v) = k)"

lemma report_set_round_dp: "inv_round_dp k X \<Longrightarrow> report_set (\<lambda>v. v < n) (fst X)"
  by (auto simp: report_set_def inv_round_dp_def)

text \<open>The invariant of Run after the sources \<open>0..<i\<close>, for the state \<open>Y\<close> after Report.\<close>
definition run_inv_dp :: "'w dp_state \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> bool" where
  "run_inv_dp Y i Z \<longleftrightarrow> (\<forall>v<n. inv_row_dp Z v) \<and> inv_cache Z \<and> inv_sources_via (fst Z) \<and> inv_edge_pointer (fst Z)
    \<and> inv_outside (fst Z) \<and> queue (fst Z) = []
    \<and> (\<forall>v<n. i \<le> v \<longrightarrow> settled_order (fst Z) v = settled_order (fst Y) v \<and> settled (fst Z) v = settled (fst Y) v
         \<and> stack (fst Z) v = stack (fst Y) v \<and> distance (fst Z) v = distance (fst Y) v \<and> parent (fst Z) v = parent (fst Y) v)
    \<and> (\<forall>v<i. if unsettled (fst Y) v \<noteq> {} then settled_order (fst Z) v = settled_order (fst Y) v @ [next_target (fst Y) v]
         else settled_order (fst Z) v = settled_order (fst Y) v \<and> settled (fst Z) v = settled (fst Y) v)"

lemma run_inv_dp_step:
  assumes RC: "inv_report_dp_on (\<lambda>v. v < n) m Y" "queue (fst Y) = []" and JZ: "run_inv_dp Y i Z" and i: "i < n"
  shows "run_inv_dp Y (Suc i) (run_source_dp i Z)"
proof -
  note END = report_dp_on_end[OF RC(1) RC(2)]
  obtain st a where Z: "Z = (st, a)" by (cases Z)
  have J1: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st, a) v" "inv_cache (st, a)" "inv_sources_via st" "inv_edge_pointer st" "inv_outside st" "queue st = []"
    "settled_order st i = settled_order (fst Y) i" "settled st i = settled (fst Y) i" "stack st i = stack (fst Y) i"
    "distance st i = distance (fst Y) i" "parent st i = parent (fst Y) i"
    using JZ i by (auto simp: run_inv_dp_def Z)
  have ut: "unsettled st i = unsettled (fst Y) i" "next_target st i = next_target (fst Y) i"
    using J1(8) by (simp_all add: unsettled'_def next_target'_def)
  show ?thesis
  proof (cases "unsettled (fst Y) i = {}")
    case True
    have "stack st i = []" using END(2)[OF i] True J1(9) by simp
    then have res: "run_source_dp i Z = Z" by (simp add: run_source_dp_def Z)
    have A: "\<forall>v<n. Suc i \<le> v \<longrightarrow> settled_order (fst Z) v = settled_order (fst Y) v \<and> settled (fst Z) v = settled (fst Y) v
        \<and> stack (fst Z) v = stack (fst Y) v \<and> distance (fst Z) v = distance (fst Y) v \<and> parent (fst Z) v = parent (fst Y) v"
      using JZ unfolding run_inv_dp_def by (meson Suc_leD)
    have B: "\<forall>v<Suc i. if unsettled (fst Y) v \<noteq> {} then settled_order (fst Z) v = settled_order (fst Y) v @ [next_target (fst Y) v]
        else settled_order (fst Z) v = settled_order (fst Y) v \<and> settled (fst Z) v = settled (fst Y) v"
    proof (intro allI impI)
      fix v assume "v < Suc i"
      then consider "v < i" | "v = i" by linarith
      then show "if unsettled (fst Y) v \<noteq> {} then settled_order (fst Z) v = settled_order (fst Y) v @ [next_target (fst Y) v]
        else settled_order (fst Z) v = settled_order (fst Y) v \<and> settled (fst Z) v = settled (fst Y) v"
      proof cases
        case 1 then show ?thesis using JZ unfolding run_inv_dp_def by blast
      next
        case 2 then show ?thesis using True J1(7,8) by (simp add: Z)
      qed
    qed
    have Cc: "(\<forall>v<n. inv_row_dp Z v) \<and> inv_cache Z \<and> inv_sources_via (fst Z) \<and> inv_edge_pointer (fst Z)
        \<and> inv_outside (fst Z) \<and> queue (fst Z) = []" using JZ unfolding run_inv_dp_def by blast
    show ?thesis unfolding res run_inv_dp_def using A B Cc by blast
  next
    case False
    note E = END(1)[OF i False]
    have hd: "stack st i \<noteq> []" "hd (stack st i) = next_target st i" using E J1(9) ut by simp_all
    have res: "run_source_dp i Z = (settle_dp i (next_target st i) st, a)" using hd by (simp add: run_source_dp_def Z)
    have ne: "unsettled st i \<noteq> {}" using False ut by simp
    have Dt: "distance st i (next_target st i) = Some (the (\<delta> i (next_target st i)))"
      and Pt: "parent st i (next_target st i) = tree_parent i (next_target st i)" using E J1(10,11) ut by simp_all
    note SR = settle_dp_rows[OF J1(1-5) i ne HOL.refl Dt Pt]
    have qq: "queue (settle_dp i (next_target st i) st) = []" using J1(6) by (simp add: settle_dp_simps)
    have later: "settled_order (settle_dp i (next_target st i) st) v = settled_order (fst Y) v \<and> settled (settle_dp i (next_target st i) st) v = settled (fst Y) v
        \<and> stack (settle_dp i (next_target st i) st) v = stack (fst Y) v \<and> distance (settle_dp i (next_target st i) st) v = distance (fst Y) v
        \<and> parent (settle_dp i (next_target st i) st) v = parent (fst Y) v" if "v < n" "Suc i \<le> v" for v
      using JZ that by (auto simp: run_inv_dp_def Z settle_dp_simps)
    have earlier: "if unsettled (fst Y) v \<noteq> {} then settled_order (settle_dp i (next_target st i) st) v = settled_order (fst Y) v @ [next_target (fst Y) v]
        else settled_order (settle_dp i (next_target st i) st) v = settled_order (fst Y) v \<and> settled (settle_dp i (next_target st i) st) v = settled (fst Y) v"
      if "v < Suc i" for v
    proof (cases "v = i")
      case True then show ?thesis using False SR(6) J1(7) ut by simp
    next
      case False
      then have vi: "v < i" using that by simp
      have so: "settled_order (settle_dp i (next_target st i) st) v = settled_order st v"
        "settled (settle_dp i (next_target st i) st) v = settled st v" using False by (simp_all add: settle_dp_simps)
      have old: "if unsettled (fst Y) v \<noteq> {} then settled_order st v = settled_order (fst Y) v @ [next_target (fst Y) v]
        else settled_order st v = settled_order (fst Y) v \<and> settled st v = settled (fst Y) v"
        using JZ vi unfolding run_inv_dp_def Z fst_conv by blast
      show ?thesis using old unfolding so .
    qed
    show ?thesis unfolding run_inv_dp_def res fst_conv using SR(1-5) qq later earlier by blast
  qed
qed

lemma run_inv_dp_0:
  assumes "inv_report_dp_on A m Y" "queue (fst Y) = []"
  shows "run_inv_dp Y 0 Y"
  using inv_report_dp_on_D[OF assms(1)] assms(2) by (simp add: run_inv_dp_def)

lemma round_dp_correct:
  assumes I: "inv_round_dp k X"
  shows "inv_round_dp (Suc k) (round_dp X)"
proof -
  have I0: "inv_report_dp_on (\<lambda>v. v < n) 0 X"
    using inv_rows_report_dp_on[of X] I report_set_round_dp[OF I] by (simp add: inv_round_dp_def)
  define Y where "Y = report_dp_on (\<lambda>v. v < n) X"
  note RC = report_dp_on_correct[OF I0, folded Y_def]
  note RF = report_dp_on_frame[OF I0, folded Y_def]
  note END = report_dp_on_end[OF RC(1) RC(2)]
  note D = inv_report_dp_on_D[OF RC(1)]
  have "run_inv_dp Y i (fold run_source_dp [0..<i] Y)" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0
    have "queue (fst Y) = []" using RC(2) .
    then show ?case using run_inv_dp_0[OF RC(1)] by simp
  next
    case (Suc i) then show ?case using run_inv_dp_step[OF RC] by simp
  qed
  then have JN: "run_inv_dp Y n (round_dp X)" by (simp add: round_dp_def Y_def)
  have rows: "inv_rows_dp (round_dp X)" using JN by (simp add: run_inv_dp_def inv_rows_dp_def)
  have len: "length (settled_order (fst (round_dp X)) v) = Suc k" if v: "v < n" and ne: "unsettled (fst (round_dp X)) v \<noteq> {}" for v
  proof (cases "unsettled (fst Y) v = {}")
    case True
    then have "settled (fst (round_dp X)) v = settled (fst Y) v" using JN v by (auto simp: run_inv_dp_def)
    then have "unsettled (fst (round_dp X)) v = {}" using True by (simp add: unsettled'_def)
    then show ?thesis using ne by simp
  next
    case False
    have "settled_order (fst Y) v = settled_order (fst X) v" "unsettled (fst Y) v = unsettled (fst X) v"
      using RF(1,2) by (simp_all add: Y_def unsettled'_def)
    then have "length (settled_order (fst Y) v) = k" using I v False by (auto simp: inv_round_dp_def)
    then show ?thesis using JN v False by (auto simp: run_inv_dp_def)
  qed
  show ?thesis using rows len by (simp add: inv_round_dp_def)
qed

lemma init_dp_fields_all:
  "(\<forall>v. settled_order (fold init_source_dp [0..<i] initial_state) v = (if v < i then [v] else []))
   \<and> (\<forall>v z. settled (fold init_source_dp [0..<i] initial_state) v z \<longleftrightarrow> v < i \<and> z = v)
   \<and> (\<forall>v z. distance (fold init_source_dp [0..<i] initial_state) v z = (if v < i \<and> z = v then Some (0, 0) else None))
   \<and> (\<forall>v. stack (fold init_source_dp [0..<i] initial_state) v = [])
   \<and> (\<forall>x u. sources_via (fold init_source_dp [0..<i] initial_state) x u = [])
   \<and> (\<forall>e. edge_pointer (fold init_source_dp [0..<i] initial_state) e = 0)
   \<and> queue (fold init_source_dp [0..<i] initial_state) = []"
proof (induction i)
  case 0 then show ?case by (simp add: initial_state_def)
next
  case (Suc i)
  then show ?case by (auto simp: init_source_dp_def settle_dp_simps)
qed

lemma init_dp_fields:
  "settled_order (fold init_source_dp [0..<i] initial_state) v = (if v < i then [v] else [])"
  "settled (fold init_source_dp [0..<i] initial_state) v z \<longleftrightarrow> v < i \<and> z = v"
  "distance (fold init_source_dp [0..<i] initial_state) v z = (if v < i \<and> z = v then Some (0, 0) else None)"
  "stack (fold init_source_dp [0..<i] initial_state) v = []"
  "sources_via (fold init_source_dp [0..<i] initial_state) x u = []"
  "edge_pointer (fold init_source_dp [0..<i] initial_state) e = 0"
  "queue (fold init_source_dp [0..<i] initial_state) = []"
  using init_dp_fields_all[of i] by blast+

lemma init_round_dp: "inv_round_dp 1 (fold init_source_dp [0..<n] initial_state, initial_aux)"
proof -
  let ?st = "fold init_source_dp [0..<n] initial_state"
  note F = init_dp_fields[where i=n]
  have row: "inv_row_dp (?st, initial_aux) v" if v: "v < n" for v
  proof -
    have L: "inv_settled_order 1 ?st v"
    proof -
      have sv: "\<kappa> v v < \<kappa> v z" if rz: "reachable v z" and zv: "z \<noteq> v" for z
      proof -
        obtain d where d: "\<delta> v z = Some d" using reachable_delta[OF rz] by blast
        have "(0,0) < d" using delta_pos[OF d zv] .
        then show ?thesis using d by (simp add: kappa_def key_less_iff)
      qed
      have "card (reachable_set v) \<ge> 1" using card_reachable_set_pos[of v] by simp
      then show ?thesis using v sv F(1,2) by (auto simp: inv_settled_order_def less_le_not_le)
    qed
    have L': "inv_settled_order (length (settled_order ?st v)) ?st v" using L F(1) v by simp
    have DS: "inv_distance_dp ?st v" using v F(1,3) by (auto simp: inv_distance_dp_def)
    have H: "inv_stack_dp (?st, initial_aux) v" using F(4) by (simp add: inv_stack_dp_def)
    show ?thesis using L' DS H F(1) v by (simp add: inv_row_dp_def)
  qed
  have C: "inv_cache (?st, initial_aux)" by (simp add: inv_cache_def initial_aux_def)
  have SV: "inv_sources_via ?st" using F(1,5) by (auto simp: inv_sources_via_def)
  have P: "inv_edge_pointer ?st" using F(6) by (simp add: inv_edge_pointer_def)
  have O: "inv_outside ?st" using F(1,2,4) by (simp add: inv_outside_def)
  have len: "length (settled_order ?st v) = 1" if "v < n" for v using F(1) that by simp
  show ?thesis using row C SV P O F(7) len by (simp add: inv_round_dp_def inv_rows_dp_def)
qed

lemma rounds_dp: "inv_round_dp (Suc i) ((round_dp ^^ i) (fold init_source_dp [0..<n] initial_state, initial_aux))"
proof (induction i)
  case 0 then show ?case using init_round_dp by simp
next
  case (Suc i) then show ?case using round_dp_correct by simp
qed

text \<open>The Double-Pruned variation computes the distance pairs and the selected
  shortest-path tree, for every weight type.\<close>
theorem prr_double_pruned_correct:
  assumes v: "v < n"
  shows "set (settled_order prr_double_pruned v) = reachable_set v" "distance prr_double_pruned v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent prr_double_pruned v z = tree_parent v z"
proof -
  have I: "inv_round_dp n prr_double_pruned_run"
    using rounds_dp[of "n - 1"] v by (simp add: prr_double_pruned_run_def)
  have R: "inv_row_dp prr_double_pruned_run v" using I v by (simp add: inv_round_dp_def inv_rows_dp_def)
  note RD = inv_row_dp_D[OF R, folded prr_double_pruned_def]
  have un: "unsettled prr_double_pruned v = {}"
  proof (rule ccontr)
    assume ne: "unsettled prr_double_pruned v \<noteq> {}"
    then have "length (settled_order prr_double_pruned v) = n" using I v by (simp add: inv_round_dp_def prr_double_pruned_def)
    moreover have "length (settled_order prr_double_pruned v) < n"
    proof -
      have sub: "set (settled_order prr_double_pruned v) \<subseteq> reachable_set v" using RD(1) by (simp add: inv_settled_order_def)
      have "set (settled_order prr_double_pruned v) \<subset> reachable_set v" using sub ne inv_settled_order_full_iff[OF RD(1)] by auto
      then have "card (set (settled_order prr_double_pruned v)) < card (reachable_set v)" by (rule psubset_card_mono[OF finite_reachable_set])
      then show ?thesis using inv_settled_order_card[OF RD(1)] card_reachable_set_le[OF v] by simp
    qed
    ultimately show False by simp
  qed
  have sub: "set (settled_order prr_double_pruned v) \<subseteq> reachable_set v" using RD(1) by (simp add: inv_settled_order_def)
  show eq: "set (settled_order prr_double_pruned v) = reachable_set v" using inv_settled_order_full_iff[OF RD(1)] un by simp
  show "distance prr_double_pruned v z = \<delta> v z"
  proof (cases "reachable v z")
    case True then show ?thesis using RD(2) eq by (auto simp: inv_distance_dp_def)
  next
    case False
    then have zL: "z \<notin> set (settled_order prr_double_pruned v)" using eq by simp
    have "distance prr_double_pruned v z = None"
    proof (rule ccontr)
      assume "distance prr_double_pruned v z \<noteq> None"
      then show False using distance_dp_lower(1)[OF RD(1) RD(2) zL] False by simp
    qed
    moreover have "\<delta> v z = None" using False by (simp add: delta_None_iff)
    ultimately show ?thesis by simp
  qed
  show "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent prr_double_pruned v z = tree_parent v z" using RD(2) eq by (auto simp: inv_distance_dp_def)
qed

subsection \<open>Potentials for the running time\<close>

text \<open>The potentials of PR\&R carry over: \<open>Settle\<close> without relaxations changes the
  fields they read as \<open>settle\<close> does, \<open>Offer\<close> pushes at most one entry, and \<open>Try\<close>
  changes only the tentative distances besides.\<close>

lemma available_dp_settle_dp:
  assumes "queue st = []" "available_dp (settle_dp v x st, a) u xt"
  shows "available_dp (st, a) u xt"
  using assms
  by (cases "u = v") (auto simp: available_dp_def Let_def settle_dp_simps intro: in_dropWhile split: if_splits)

lemma Phi_scan_dp_settle_dp:
  assumes Q: "queue st = []"
  shows "Phi_scan_dp (settle_dp v x st, a) \<le> Phi_scan_dp (st, a) + out_degree x"
proof -
  let ?u0 = "first_hop st v x"
  let ?C' = "sources_via (settle_dp v x st)"
  have Cle: "length (?C' y u) \<le> length (sources_via st y u) + (if u = ?u0 \<and> y = x then 1 else 0)" for y u
    by (simp add: settle_dp_simps)
  let ?f = "\<lambda>X u e. if available_dp X u (es!e) then Suc (length (sources_via (fst X) (fst (es!e)) u)) else 0"
  have pt: "?f (settle_dp v x st, a) u e \<le> ?f (st, a) u e + (if u = ?u0 \<and> fst (es!e) = x then 1 else 0)" for u e
    using available_dp_settle_dp[OF Q, of v x a u "es!e"] Cle[of "fst (es!e)" u] by auto
  have "Phi_scan_dp (settle_dp v x st, a) \<le> (\<Sum>u<n. \<Sum>e<m. ?f (st, a) u e + (if u = ?u0 \<and> fst (es!e) = x then 1 else 0))"
    unfolding Phi_scan_dp_def by (intro sum_mono) (rule pt)
  also have "\<dots> = Phi_scan_dp (st, a) + (\<Sum>u<n. \<Sum>e<m. if u = ?u0 \<and> fst (es!e) = x then 1 else 0)"
    by (simp add: Phi_scan_dp_def sum.distrib)
  also have "(\<Sum>u<n. \<Sum>e<m. if u = ?u0 \<and> fst (es!e) = x then (1::nat) else 0)
      = (\<Sum>u<n. if u = ?u0 then out_degree x else 0)"
    by (rule sum.cong) (auto simp: count_source_out_degree[symmetric] intro: sum.cong)
  also have "\<dots> \<le> out_degree x" by (simp add: sum.delta)
  finally show ?thesis by simp
qed

lemma Phi_settle_settle_dp:
  assumes "v < n" "x < n" "\<not> settled st v x"
  shows "Phi_settle (settle_dp v x st) + Suc (out_degree x) = Phi_settle st"
  unfolding Phi_settle_def settle_dp_simps
proof (rule sum_lessThan_point_eq[OF assms(1)])
  show "(\<Sum>y<n. if update2 (settled st) v x True v y then 0 else Suc (out_degree y)) + Suc (out_degree x)
      = (\<Sum>y<n. if settled st v y then 0 else Suc (out_degree y))"
    by (rule sum_lessThan_point_eq[OF assms(2)]) (use assms(3) in auto)
qed auto

lemma Phi_stack_settle_dp:
  assumes "v < n"
  shows "Phi_stack (settle_dp v x st) + (length (stack st v) - length (stack (settle_dp v x st) v)) = Phi_stack st"
    "length (stack (settle_dp v x st) v) \<le> length (stack st v)"
proof -
  show le: "length (stack (settle_dp v x st) v) \<le> length (stack st v)"
    by (simp add: settle_dp_simps length_dropWhile_le)
  show "Phi_stack (settle_dp v x st) + (length (stack st v) - length (stack (settle_dp v x st) v)) = Phi_stack st"
    unfolding Phi_stack_def
    by (rule sum_lessThan_point_eq[OF assms]) (use le in \<open>auto simp: settle_dp_simps\<close>)
qed

lemma Phi_pointer_settle_dp[simp]: "Phi_pointer (settle_dp v x st) = Phi_pointer st"
  by (simp add: Phi_pointer_def settle_dp_simps)

lemma Phi_scan_dp_le_empty: "(\<And>x u. sources_via (fst X) x u = []) \<Longrightarrow> Phi_scan_dp X \<le> n * m"
proof -
  assume "\<And>x u. sources_via (fst X) x u = []"
  then have "Phi_scan_dp X \<le> (\<Sum>u<n. \<Sum>e<m. 1)" unfolding Phi_scan_dp_def by (intro sum_mono) auto
  then show ?thesis by simp
qed

lemma Phi_scan_dp_pointer[simp]: "Phi_scan_dp (st\<lparr>edge_pointer := P\<rparr>, a) = Phi_scan_dp (st, a)"
  by (simp add: Phi_scan_dp_def available_dp_def Let_def cong: if_cong)

lemma stack_sorted_dp_pointer[simp]: "stack_sorted_dp (st\<lparr>edge_pointer := P\<rparr>, a) s = stack_sorted_dp (st, a) s"
  by (simp add: stack_sorted_dp_def)

lemma deliver_dp_eq: "\<exists>x. deliver_dp e s u t X = try_dp s x t (Some e) X"
  by (auto simp: deliver_dp_def)

lemma initial_report_dp_on_Phi:
  fixes A :: "nat \<Rightarrow> bool"
  assumes H: "stack_sorted_dp X (fst (es!j))" and P: "inv_edge_pointer (fst X)" and lenu: "length (settled_order (fst X) (snd (es!j))) \<le> n"
    and j: "j < m"
  defines "p0 \<equiv> edge_pointer (fst X) j"
    and "p \<equiv> (if A (fst (es!j)) then skip_settled (fst X) (fst (es!j)) (snd (es!j)) (edge_pointer (fst X) j)
      else edge_pointer (fst X) j)"
  shows "Phi_pointer (fst (initial_report_dp_on A j X)) + (p - p0) = Phi_pointer (fst X)"
    "Phi_scan_dp (initial_report_dp_on A j X) \<le> Phi_scan_dp X"
    "Phi_stack (fst (initial_report_dp_on A j X)) \<le> Suc (Phi_stack (fst X))"
    "Phi_settle (fst (initial_report_dp_on A j X)) = Phi_settle (fst X)"
    "p0 \<le> p" "p \<le> n" "edge_pointer (fst (initial_report_dp_on A j X)) j = p"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  define s where "s = fst (es!j)"
  define u where "u = snd (es!j)"
  have sn: "s < n" and un: "u < n" using es_nth_V[OF j] by (auto simp: s_def u_def)
  have P0: "p0 \<le> length (settled_order st u)" using P j by (auto simp: inv_edge_pointer_def p0_def u_def X)
  note SK = skip_settled_props[OF P0, of s, folded p0_def]
  have lenu': "length (settled_order st u) \<le> n" using lenu by (simp add: u_def X)
  have p0e: "p0 = edge_pointer st j" by (simp add: p0_def X)
  have pp: "p = (if A s then skip_settled st s u p0 else p0)" unfolding p_def p0e s_def u_def X by simp
  show "p0 \<le> p" "p \<le> n" using SK(1,2) lenu' P0 unfolding pp by auto
  show "edge_pointer (fst (initial_report_dp_on A j X)) j = p"
  proof (cases "A s")
    case False then show ?thesis by (simp add: initial_report_dp_on_def X s_def pp p0e)
  next
    case True
    have T: "edge_pointer (fst (deliver_dp j s u t Y)) = edge_pointer (fst Y)" for t Y
      using deliver_dp_eq[of j s u t Y] try_dp_frame(4) by metis
    show ?thesis using True T by (simp add: initial_report_dp_on_def X s_def u_def Let_def pp p0e)
  qed
  show "Phi_pointer (fst (initial_report_dp_on A j X)) + (p - p0) = Phi_pointer (fst X)"
    "Phi_scan_dp (initial_report_dp_on A j X) \<le> Phi_scan_dp X"
    "Phi_stack (fst (initial_report_dp_on A j X)) \<le> Suc (Phi_stack (fst X))"
    "Phi_settle (fst (initial_report_dp_on A j X)) = Phi_settle (fst X)"
  proof -
    have "Phi_pointer (fst (initial_report_dp_on A j X)) + (p - p0) = Phi_pointer (fst X)
      \<and> Phi_scan_dp (initial_report_dp_on A j X) \<le> Phi_scan_dp X
      \<and> Phi_stack (fst (initial_report_dp_on A j X)) \<le> Suc (Phi_stack (fst X))
      \<and> Phi_settle (fst (initial_report_dp_on A j X)) = Phi_settle (fst X)"
    proof (cases "A s")
      case False
      then show ?thesis by (simp add: initial_report_dp_on_def X s_def pp)
    next
      case True
      define q where "q = skip_settled st s u p0"
      have pq: "p = q" using True by (simp add: pp q_def)
      define st1 where "st1 = st\<lparr>edge_pointer := (edge_pointer st)(j := q)\<rparr>"
      have res: "initial_report_dp_on A j X = (if q < length (settled_order st u) then deliver_dp j s u (settled_order st u ! q) (st1, a)
          else if stack st u \<noteq> [] then deliver_dp j s u (hd (stack st u)) (st1, a) else (st1, a))"
        using True by (simp add: initial_report_dp_on_def Let_def X s_def u_def q_def p0e st1_def)
      have H1: "stack_sorted_dp (st1, a) s" using H by (simp add: st1_def X s_def)
      have T: "Phi_pointer (fst (try_dp s x t (Some j) (st1, a))) = Phi_pointer st1
          \<and> Phi_scan_dp (try_dp s x t (Some j) (st1, a)) \<le> Phi_scan_dp (st1, a)
          \<and> Phi_stack (fst (try_dp s x t (Some j) (st1, a))) \<le> Suc (Phi_stack st1)
          \<and> Phi_settle (fst (try_dp s x t (Some j) (st1, a))) = Phi_settle st1" for x t
        using try_dp_Phi[OF sn, of x t "Some j" "(st1, a)"] Phi_scan_dp_try[OF H1] by simp
      have D: "Phi_pointer (fst (deliver_dp j s u t (st1, a))) = Phi_pointer st1
          \<and> Phi_scan_dp (deliver_dp j s u t (st1, a)) \<le> Phi_scan_dp (st1, a)
          \<and> Phi_stack (fst (deliver_dp j s u t (st1, a))) \<le> Suc (Phi_stack st1)
          \<and> Phi_settle (fst (deliver_dp j s u t (st1, a))) = Phi_settle st1" for t
        using deliver_dp_eq[of j s u t "(st1, a)"] T by metis
      have ptr: "Phi_pointer st1 + (q - p0) = Phi_pointer st"
        unfolding Phi_pointer_def st1_def
        by (simp, rule sum_lessThan_point_eq[OF j]) (use SK(1,2) lenu' P0 p0_def in \<open>auto simp: q_def X\<close>)
      have o: "Phi_scan_dp (st1, a) = Phi_scan_dp X" "Phi_stack st1 = Phi_stack st" "Phi_settle st1 = Phi_settle st"
        by (simp_all add: st1_def X Phi_stack_def Phi_settle_def)
      show ?thesis unfolding res pq using D ptr o by (auto simp: X)
    qed
    then show "Phi_pointer (fst (initial_report_dp_on A j X)) + (p - p0) = Phi_pointer (fst X)"
      "Phi_scan_dp (initial_report_dp_on A j X) \<le> Phi_scan_dp X"
      "Phi_stack (fst (initial_report_dp_on A j X)) \<le> Suc (Phi_stack (fst X))"
      "Phi_settle (fst (initial_report_dp_on A j X)) = Phi_settle (fst X)" by auto
  qed
qed

lemma initial_report_dp_on_frame:
  "settled_order (fst (initial_report_dp_on A j X)) = settled_order (fst X)"
  "settled (fst (initial_report_dp_on A j X)) = settled (fst X)"
proof -
  have T: "settled_order (fst (deliver_dp j s u t Y)) = settled_order (fst Y) \<and> settled (fst (deliver_dp j s u t Y)) = settled (fst Y)" for s u t Y
    using deliver_dp_eq[of j s u t Y] try_dp_frame(1,2) by metis
  show "settled_order (fst (initial_report_dp_on A j X)) = settled_order (fst X)"
    "settled (fst (initial_report_dp_on A j X)) = settled (fst X)"
    using T by (cases X; simp add: initial_report_dp_on_def Let_def)+
qed

lemma fold_initial_report_dp_on_frame:
  "settled_order (fst (fold (initial_report_dp_on A) l X)) = settled_order (fst X)"
  "settled (fst (fold (initial_report_dp_on A) l X)) = settled (fst X)"
  by (induction l arbitrary: X) (simp_all add: initial_report_dp_on_frame)

end

end
