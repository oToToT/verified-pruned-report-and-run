section \<open>The Bulldoze Variation\<close>
theory PRR_Bulldoze
  imports "PRR_Generic.PRR_Abstract" "HOL-Library.While_Combinator"
begin

text \<open>
  The Bulldoze variation of PR\&R (Section 6.2 of the paper). Each source settles
  vertices for as long as the next one can be read off the settled lists \<open>L\<close> of its
  out-neighbours (Bulldoze Phase). Report then runs only for the set \<open>A\<close> of unfinished
  sources with the fewest settled vertices, and each of them settles one vertex or is
  marked finished (Report-and-Run Phase). The two phases alternate until every source
  is finished.

  Sources now run at different speeds, so the round invariant of theory
  \<open>PRR_Abstract\<close>, which fixes one number of settled vertices for all of them, is
  replaced by the same invariant checked row by row (\<open>inv_row\<close>). The proof of
  Report needs the rows to agree only along the selected paths of the sources in \<open>A\<close>:
  that is the condition \<open>report_set\<close>, which the choice of \<open>A\<close> establishes (the paper's
  argument that ``the Additional Report propagation needed to settle \<open>t\<close> is
  self-contained within \<open>A\<close>'').
\<close>

text \<open>The outcome of one Bulldoze step for a source.\<close>
datatype bulldoze_result = Settled | Blocked | Finished

context prr_algo
begin

subsection \<open>Invariants of single rows\<close>

definition inv_row :: "'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "inv_row st v \<longleftrightarrow> inv_settled_order (length (settled_order st v)) st v \<and> inv_distance st v \<and> inv_stack st v
     \<and> v \<in> set (settled_order st v)"

lemma inv_settled_order_length:
  "inv_settled_order k st v \<Longrightarrow> inv_settled_order (length (settled_order st v)) st v"
  by (auto simp: inv_settled_order_def min_def)

lemma inv_row_D:
  assumes "inv_row st v"
  shows "inv_settled_order (length (settled_order st v)) st v" "inv_distance st v" "inv_stack st v"
    "length (settled_order st v) \<ge> 1" "v \<in> set (settled_order st v)"
  using assms length_pos_if_in_set[of v "settled_order st v"] by (auto simp: inv_row_def Suc_le_eq)

lemma inv_round_row: "inv_round k st \<Longrightarrow> k \<ge> 1 \<Longrightarrow> v < n \<Longrightarrow> inv_row st v"
  using inv_settled_order_self inv_settled_order_length by (auto simp: inv_round_def inv_row_def)

lemma same_row_inv_row: "same_row st st' v \<Longrightarrow> inv_row st' v = inv_row st v"
  using same_row_inv[of st st' v] by (simp add: inv_row_def same_row_def)

text \<open>Along the selected path to the target of \<open>v\<close>, a vertex that has not settled
  the target has settled only vertices settled from \<open>v\<close> (first half of Lemma 3).\<close>
lemma path_prefix:
  assumes Lv: "inv_settled_order kv st v" and Lz: "inv_settled_order kz st z"
    and v: "unsettled st v \<noteq> {}" and t: "t = next_target st v"
    and z: "on_tree_path v t z" "t \<notin> set (settled_order st z)"
  shows "set (settled_order st z) \<subseteq> set (settled_order st v)" "t \<in> unsettled st z"
proof -
  note T = next_target_props[OF v, folded t]
  have tz: "reachable z t" using on_tree_path_reachable_mid[OF z(1)] .
  show "t \<in> unsettled st z" using tz z(2) inv_settled_order_unsettled[OF Lz] by simp
  have key: "reachable v y \<and> \<kappa> v y < \<kappa> v t" if "reachable z y" "\<kappa> z y < \<kappa> z t" for y
    using kappa_on_tree_path[OF z(1) that] .
  show "set (settled_order st z) \<subseteq> set (settled_order st v)"
  proof
    fix y assume y: "y \<in> set (settled_order st z)"
    have ry: "reachable z y" using y Lz by (auto simp: inv_settled_order_def)
    have "y \<noteq> t" using y z(2) by auto
    then have ne: "\<kappa> z y \<noteq> \<kappa> z t" by (auto dest: kappa_inj)
    have "\<not> \<kappa> z t < \<kappa> z y" using Lz y tz z(2) by (auto simp: inv_settled_order_def)
    then have "\<kappa> z y < \<kappa> z t" using ne by auto
    from key[OF ry this] have "reachable v y" "\<kappa> v y < \<kappa> v t" by auto
    then show "y \<in> set (settled_order st v)" using T(2)[of y] inv_settled_order_unsettled[OF Lv] by (auto simp: not_le[symmetric])
  qed
qed

text \<open>Lemma 3 for rows of different lengths: if \<open>z\<close> has settled at least as many
  vertices as \<open>v\<close>, it has settled the same ones and has the same target.\<close>
lemma path_prop_rows:
  assumes Lv: "inv_settled_order kv st v" and Lz: "inv_settled_order kz st z"
    and v: "unsettled st v \<noteq> {}" and t: "t = next_target st v"
    and z: "on_tree_path v t z" "t \<notin> set (settled_order st z)"
    and len: "length (settled_order st v) \<le> length (settled_order st z)"
  shows "set (settled_order st z) = set (settled_order st v)" "unsettled st z \<noteq> {}" "next_target st z = t"
proof -
  note PF = path_prefix[OF Lv Lz v t z]
  note T = next_target_props[OF v, folded t]
  have "card (set (settled_order st v)) \<le> card (set (settled_order st z))"
    using len inv_settled_order_card[OF Lz] inv_settled_order_card[OF Lv] by simp
  moreover have "card (set (settled_order st z)) \<le> card (set (settled_order st v))"
    using card_mono[OF finite_set PF(1)] .
  ultimately show eq: "set (settled_order st z) = set (settled_order st v)"
    using card_subset_eq[OF finite_set PF(1)] by simp
  have tun_z: "t \<in> unsettled st z" by (fact PF(2))
  show "unsettled st z \<noteq> {}" using tun_z by blast
  have key: "reachable v y \<and> \<kappa> v y < \<kappa> v t" if "reachable z y" "\<kappa> z y < \<kappa> z t" for y
    using kappa_on_tree_path[OF z(1) that] .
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

lemma inv_settled_order_len_eq:
  assumes "inv_settled_order k st v" "inv_settled_order k' st z" "set (settled_order st z) = set (settled_order st v)"
  shows "length (settled_order st z) = length (settled_order st v)"
  using inv_settled_order_card[OF assms(1)] inv_settled_order_card[OF assms(2)] assms(3) by simp


subsection \<open>Report restricted to a set of sources\<close>

text \<open>Initial Report scans only the out-edges of sources in \<open>A\<close>, and Additional
  Report offers only to sources in \<open>A\<close>. With \<open>A\<close> the set of all sources these are
  the steps of PR\&R.\<close>
definition initial_report_on :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "initial_report_on A e st = (if A (fst (es!e)) then initial_report_edge e st else st)"

definition additional_report_step_on :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "additional_report_step_on A st = (let u = hd (queue st); st1 = st\<lparr>queue := tl (queue st)\<rparr>;
     t = hd (stack st u); x = parent st u t in
     fold (\<lambda>s. offer s t) (filter A (sources_via st x u)) st1)"

definition report_on :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "report_on A st = while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) (fold (initial_report_on A) [0..<m] st)"

text \<open>The condition on \<open>A\<close>: every source with an unsettled vertex has settled at
  least as many vertices as an unfinished source of \<open>A\<close>, and if exactly as many, it is
  in \<open>A\<close> itself.\<close>
definition report_set :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "report_set A st \<longleftrightarrow> (\<forall>v. A v \<longrightarrow> v < n) \<and> (\<forall>v z. A v \<longrightarrow> unsettled st v \<noteq> {} \<longrightarrow> z < n \<longrightarrow> unsettled st z \<noteq> {} \<longrightarrow>
     length (settled_order st v) \<le> length (settled_order st z)
     \<and> (length (settled_order st z) = length (settled_order st v) \<longrightarrow> A z))"

lemma report_set_D:
  assumes "report_set A st" "A v"
  shows "v < n"
    "unsettled st v \<noteq> {} \<Longrightarrow> z < n \<Longrightarrow> unsettled st z \<noteq> {} \<Longrightarrow> length (settled_order st v) \<le> length (settled_order st z)"
    "unsettled st v \<noteq> {} \<Longrightarrow> z < n \<Longrightarrow> unsettled st z \<noteq> {} \<Longrightarrow> length (settled_order st z) = length (settled_order st v) \<Longrightarrow> A z"
  using assms unfolding report_set_def by blast+

definition inv_report_on :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "inv_report_on A j st \<longleftrightarrow> (\<forall>v<n. inv_row st v) \<and> inv_sources_via st \<and> inv_edge_pointer st \<and> inv_outside st
     \<and> inv_queue st \<and> report_set A st
     \<and> (\<forall>e<j. \<forall>v<n. A v \<longrightarrow> unsettled st v \<noteq> {} \<longrightarrow> es!e = (v, tree_first_hop v (next_target st v)) \<longrightarrow> obligation st v)"

text \<open>The invariant between Bulldoze and Report: rows, and an empty queue.\<close>
definition inv_rows :: "'w prr_state \<Rightarrow> bool" where
  "inv_rows st \<longleftrightarrow> (\<forall>v<n. inv_row st v) \<and> inv_sources_via st \<and> inv_edge_pointer st \<and> inv_outside st \<and> queue st = []"

lemma inv_rows_report_on: "inv_rows st \<Longrightarrow> report_set A st \<Longrightarrow> inv_report_on A 0 st"
  by (simp add: inv_rows_def inv_report_on_def inv_queue_def)

lemma inv_round_rows: "inv_round k st \<Longrightarrow> k \<ge> 1 \<Longrightarrow> inv_rows st"
  using inv_round_row by (auto simp: inv_rows_def inv_round_def)

lemma report_set_same:
  assumes "report_set A st" "settled_order st' = settled_order st" "settled st' = settled st"
  shows "report_set A st'"
proof -
  have u: "unsettled st' = unsettled st" using assms(3) by (simp add: unsettled'_def fun_eq_iff)
  show ?thesis using assms(1) unfolding report_set_def u assms(2) .
qed

lemma inv_report_on_D:
  assumes "inv_report_on A j st"
  shows "\<And>y. y < n \<Longrightarrow> inv_settled_order (length (settled_order st y)) st y"
    "\<And>y. y < n \<Longrightarrow> length (settled_order st y) \<ge> 1"
    "\<And>y. y < n \<Longrightarrow> inv_distance st y" "\<And>y. y < n \<Longrightarrow> inv_stack st y"
    "inv_sources_via st" "inv_edge_pointer st" "inv_outside st" "inv_queue st" "report_set A st"
  using assms inv_row_D by (auto simp: inv_report_on_def)

text \<open>Initial Report for one edge, for a source in \<open>A\<close> or not.\<close>
lemma initial_report_on_inv:
  assumes I: "inv_report_on A j st" and j: "j < m"
  shows "inv_report_on A (Suc j) (initial_report_on A j st)"
proof (cases "A (fst (es!j))")
  case False
  then have res: "initial_report_on A j st = st" by (simp add: initial_report_on_def)
  have "obligation st v" if "e < Suc j" "v < n" "A v" "unsettled st v \<noteq> {}" "es!e = (v, tree_first_hop v (next_target st v))" for e v
  proof (cases "e < j")
    case True then show ?thesis using I that by (auto simp: inv_report_on_def)
  next
    case False
    then have "e = j" using that(1) by simp
    then show ?thesis using \<open>\<not> A (fst (es!j))\<close> that(3,5) by simp
  qed
  then show ?thesis using I res by (auto simp: inv_report_on_def)
next
  case True
  have res0: "initial_report_on A j st = initial_report_edge j st" using True by (simp add: initial_report_on_def)
  define s where "s = fst (es!j)"
  define u where "u = snd (es!j)"
  have As: "A s" using True by (simp add: s_def)
  have esj: "es!j = (s,u)" by (simp add: s_def u_def)
  have sn: "s < n" and un: "u < n" using es_nth_V[OF j] by (auto simp: s_def u_def)
  note D = inv_report_on_D[OF I]
  note L = D(1) and K = D(2) and DS = D(3) and Hall = D(4)
  have P0: "edge_pointer st j \<le> length (settled_order st u)" "\<And>i. i < edge_pointer st j \<Longrightarrow> settled st s (settled_order st u ! i)"
    using D(6) j by (auto simp: inv_edge_pointer_def s_def u_def)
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
  have tgtn: "settled_order st u ! p < n" if "p < length (settled_order st u)" using L_V[OF L[OF un] un] that by simp
  have hdn: "hd (stack st u) < n" if "stack st u \<noteq> []" using H_V[OF Hall[OF un]] that by simp
  have Hs: "inv_stack (initial_report_edge j st) y" if "y < n" for y
  proof -
    have "inv_stack st1 y" using Hall[OF that] by (simp add: inv_stack_def)
    then show ?thesis unfolding res using tgtn hdn by (auto intro: offer_inv_stack)
  qed
  have Qs: "inv_queue (initial_report_edge j st)"
  proof -
    have "inv_queue st1" using D(8) by (simp add: inv_queue_def)
    then show ?thesis unfolding res using sn by (auto intro: offer_inv_queue)
  qed
  have ptr_res: "edge_pointer (initial_report_edge j st) = (edge_pointer st)(j := p)"
    unfolding res by (simp add: st1_def)
  have Ps: "inv_edge_pointer (initial_report_edge j st)"
  proof -
    have old: "\<forall>e<m. edge_pointer st e \<le> length (settled_order st (snd (es!e)))
       \<and> (\<forall>i<edge_pointer st e. settled st (fst (es!e)) (settled_order st (snd (es!e)) ! i))"
      using D(6) by (simp add: inv_edge_pointer_def)
    have "edge_pointer st j \<le> i \<Longrightarrow> i < p \<Longrightarrow> settled st s (settled_order st u ! i)" for i using SK(3) by simp
    then have "\<forall>i<p. settled st s (settled_order st u ! i)" using P0(2) by (metis not_le)
    then show ?thesis using old SK(2) M unfolding inv_edge_pointer_def ptr_res
      by (auto simp: mono_step_def s_def u_def)
  qed
  have RS: "report_set A (initial_report_edge j st)"
    by (rule report_set_same[OF D(9)]) (use M in \<open>auto simp: mono_step_def\<close>)
  have IRs: "\<forall>e<Suc j. \<forall>v<n. A v \<longrightarrow> unsettled (initial_report_edge j st) v \<noteq> {} \<longrightarrow>
      es!e = (v, tree_first_hop v (next_target (initial_report_edge j st) v)) \<longrightarrow> obligation (initial_report_edge j st) v"
  proof (intro allI impI)
    fix e v
    assume e: "e < Suc j" and v: "v < n" and Av: "A v" and ne': "unsettled (initial_report_edge j st) v \<noteq> {}"
      and ee': "es!e = (v, tree_first_hop v (next_target (initial_report_edge j st) v))"
    have tg: "next_target (initial_report_edge j st) = next_target st" "unsettled (initial_report_edge j st) = unsettled st"
      using mono_step_next_target[OF M] by auto
    have ne: "unsettled st v \<noteq> {}" and ee: "es!e = (v, tree_first_hop v (next_target st v))" using ne' ee' tg by auto
    show "obligation (initial_report_edge j st) v"
    proof (cases "e < j")
      case True
      then have "obligation st v" using I v Av ne ee by (auto simp: inv_report_on_def)
      then show ?thesis using mono_step_obligation[OF M] by blast
    next
      case False
      then have [simp]: "e = j" using e by simp
      have [simp]: "s = v" and uu: "u = tree_first_hop v (next_target st v)" using ee esj by auto
      define t where "t = next_target st v"
      note TE = next_target_exact[OF L[OF v] K[OF v] DS[OF v] ne t_def]
      have tv: "t \<noteq> v" "reachable v t" "t \<notin> set (settled_order st v)" using TE by auto
      note SP = tree_first_hop_props[OF tv(2) tv(1)]
      have on_tree_path: "on_tree_path v t u" using SP(1) uu t_def by simp
      have uv: "u \<noteq> v" using SP(3) uu t_def by simp
      have Dt: "distance st v t = Some (the (\<delta> v t))" using TE(3) tv(2) reachable_delta by fastforce
      have unv: "\<not> settled st v t" using tv(3) inv_settled_order_settled[OF L[OF v]] by simp
      have goal_from_offer: "top_le_target (offer v t st1) v"
      proof -
        have "key_le (top_key (offer v t st1) v) (Some (the (distance st v t), t))"
          using offer_top_key_le[of st1 v t] unv Dt by simp
        moreover have "mono_step st (offer v t st1)" by (rule mono_step_trans[OF M1 mono_step_offer])
        ultimately show ?thesis using top_le_target_of_offer_next_target[OF L[OF v] K[OF v] DS[OF v] ne] t_def by simp
      qed
      show ?thesis
      proof (cases "t \<in> set (settled_order st u)")
        case True
        obtain i where i: "i < length (settled_order st u)" "settled_order st u ! i = t" using True by (auto simp: in_set_conv_nth)
        have before: "settled st v (settled_order st u ! i')" if "i' < i" for i'
        proof -
          have "\<kappa> u (settled_order st u ! i') < \<kappa> u (settled_order st u ! i)"
            using L[OF un] that i(1) by (auto simp: inv_settled_order_def sorted_wrt_iff_nth_less)
          moreover have "reachable u (settled_order st u ! i')"
          proof -
            have "settled_order st u ! i' \<in> set (settled_order st u)" using that i(1) by simp
            then show ?thesis using L[OF un] by (auto simp: inv_settled_order_def reachable_set_def)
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
        have tu: "t \<in> unsettled st u" using path_prefix(2)[OF L[OF v] L[OF un] ne t_def on_tree_path False] .
        have len: "length (settled_order st v) \<le> length (settled_order st u)"
          using report_set_D(2)[OF D(9) Av ne un] tu by blast
        note PP = path_prop_rows[OF L[OF v] L[OF un] ne t_def on_tree_path False len]
        have allset: "settled st v (settled_order st u ! i)" if "i < length (settled_order st u)" for i
          using that PP(1) inv_settled_order_settled[OF L[OF v]] by (metis nth_mem)
        have "p = length (settled_order st u)" unfolding p_def
          by (rule skip_settled_eq) (use P0(1) allset in auto)
        then have res': "initial_report_edge j st = (if stack st u \<noteq> [] then offer v (hd (stack st u)) st1 else st1)"
          using res by simp
        have "top_le_target (initial_report_edge j st) v \<or> \<not> top_le_target (initial_report_edge j st) u"
        proof (cases "top_le_target st u")
          case True
          note GH = top_le_target_hd[OF L[OF un] DS[OF un] Hall[OF un] True]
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
  have Rs: "inv_row (initial_report_edge j st) y" if "y < n" for y
    using I that Hs[OF that] unfolding inv_report_on_def inv_row_def inv_settled_order_def inv_distance_def fr by blast
  have Os: "inv_outside (initial_report_edge j st)"
  proof -
    have "stack (initial_report_edge j st) y = stack st y" if "y \<ge> n" for y
      unfolding res using sn that by (auto simp: offer_def st1_def split: option.splits)
    then show ?thesis using D(7) by (simp add: inv_outside_def)
  qed
  have Cs: "inv_sources_via (initial_report_edge j st)" using D(5) by (simp add: inv_sources_via_def)
  show ?thesis unfolding res0 inv_report_on_def using Rs Cs Ps Os Qs RS IRs by blast
qed

lemma fold_initial_report_on_inv:
  assumes "inv_report_on A 0 st"
  shows "inv_report_on A m (fold (initial_report_on A) [0..<m] st)"
proof -
  have "inv_report_on A j (fold (initial_report_on A) [0..<j] st)" if "j \<le> m" for j
    using that
  proof (induction j)
    case 0 then show ?case using assms by simp
  next
    case (Suc j) then show ?case using initial_report_on_inv by simp
  qed
  then show ?thesis by simp
qed

text \<open>One iteration of Additional Report, offering only to sources in \<open>A\<close>.\<close>
lemma additional_report_step_on_inv:
  assumes I: "inv_report_on A m st" and Q: "queue st \<noteq> []"
  shows "inv_report_on A m (additional_report_step_on A st)"
proof -
  define u where "u = hd (queue st)"
  define st1 where "st1 = st\<lparr>queue := tl (queue st)\<rparr>"
  define t where "t = hd (stack st u)"
  define x where "x = parent st u t"
  have res: "additional_report_step_on A st = fold (\<lambda>s. offer s t) (filter A (sources_via st x u)) st1"
    by (simp add: additional_report_step_on_def Let_def u_def st1_def t_def x_def)
  note D = inv_report_on_D[OF I]
  note L = D(1) and K = D(2) and DS = D(3) and Hall = D(4) and IC = D(5) and IQ = D(8)
  have Qd: "queue st = u # tl (queue st)" "distinct (queue st)" using Q IQ by (auto simp: u_def inv_queue_def)
  have uQ: "u \<in> set (queue st)" using Qd(1) by (metis list.set_intros(1))
  have un: "u < n" "stack st u \<noteq> []" using IQ uQ by (auto simp: inv_queue_def)
  have tn: "t < n" using H_V[OF Hall[OF un(1)]] un(2) by (simp add: t_def)
  have st1_simps[simp]: "settled_order st1 = settled_order st" "settled st1 = settled st" "stack st1 = stack st" "queue st1 = tl (queue st)"
    "distance st1 = distance st" "stack_key st1 = stack_key st" "parent st1 = parent st" "first_hop st1 = first_hop st" "sources_via st1 = sources_via st"
    "edge_pointer st1 = edge_pointer st"
    by (simp_all add: st1_def)
  have topk1: "top_key st1 = top_key st" by (simp add: top_key_def fun_eq_iff split: list.splits)
  have M2: "mono_step st1 (additional_report_step_on A st)" unfolding res by (rule mono_step_fold_offer)
  have Csub: "set (filter A (sources_via st x u)) \<subseteq> {..<n}" using IC by (auto simp: inv_sources_via_def)
  have Hs: "inv_stack (additional_report_step_on A st) y" if "y < n" for y
  proof -
    have "inv_stack st1 y" using Hall[OF that] by (simp add: inv_stack_def)
    then show ?thesis unfolding res using tn by (rule fold_offer_inv_stack)
  qed
  have Qs: "inv_queue (additional_report_step_on A st)"
  proof -
    have tlsub: "set (tl (queue st)) \<subseteq> set (queue st)" by (cases "queue st") auto
    have "inv_queue st1" using IQ Qd(2) tlsub by (auto simp: inv_queue_def distinct_tl)
    then show ?thesis unfolding res using Csub by (rule fold_offer_inv_queue)
  qed
  have tg: "next_target (additional_report_step_on A st) = next_target st" "unsettled (additional_report_step_on A st) = unsettled st"
    using M2 by (auto simp: mono_step_def)
  have so: "settled_order (additional_report_step_on A st) = settled_order st" using M2 by (simp add: mono_step_def)
  have RS: "report_set A (additional_report_step_on A st)"
    by (rule report_set_same[OF D(9)]) (use M2 in \<open>auto simp: mono_step_def\<close>)
  have IRs: "\<forall>e<m. \<forall>v<n. A v \<longrightarrow> unsettled (additional_report_step_on A st) v \<noteq> {} \<longrightarrow>
      es!e = (v, tree_first_hop v (next_target (additional_report_step_on A st) v)) \<longrightarrow> obligation (additional_report_step_on A st) v"
  proof (intro allI impI)
    fix e v
    assume e: "e < m" and v: "v < n" and Av: "A v" and ne': "unsettled (additional_report_step_on A st) v \<noteq> {}"
      and ee': "es!e = (v, tree_first_hop v (next_target (additional_report_step_on A st) v))"
    have ne: "unsettled st v \<noteq> {}" and ee: "es!e = (v, tree_first_hop v (next_target st v))" using ne' ee' tg by auto
    have O: "obligation st v" using I e v Av ne ee by (auto simp: inv_report_on_def)
    define tv where "tv = next_target st v"
    define uv where "uv = tree_first_hop v tv"
    have top_le_target_mono: "top_le_target st z \<Longrightarrow> top_le_target (additional_report_step_on A st) z" for z
      using mono_step_top_le_target[OF M2] by (simp add: top_le_target_iff topk1)
    have ng: "\<not> top_le_target st z \<Longrightarrow> \<not> top_le_target (additional_report_step_on A st) z \<or> z \<in> set (queue (additional_report_step_on A st))" for z
    proof -
      assume ngz: "\<not> top_le_target st z"
      then have "\<not> top_le_target st1 z" by (simp add: top_le_target_iff topk1)
      show ?thesis
      proof (cases "top_key (additional_report_step_on A st) z = top_key st1 z")
        case True then show ?thesis using \<open>\<not> top_le_target st1 z\<close> mono_step_next_target[OF M2] by (simp add: top_le_target_iff)
      next
        case False then show ?thesis using M2 by (auto simp: mono_step_def)
      qed
    qed
    have Qm: "set (tl (queue st)) \<subseteq> set (queue (additional_report_step_on A st))"
      using M2 by (simp add: mono_step_def)
    show "obligation (additional_report_step_on A st) v"
    proof (cases "tv \<in> set (settled_order st uv)")
      case True
      then have "top_le_target st v" using O by (simp add: obligation_def Let_def tv_def uv_def)
      then show ?thesis using top_le_target_mono True tg so by (simp add: obligation_def Let_def tv_def uv_def)
    next
      case False
      have disj: "top_le_target st v \<or> \<not> top_le_target st uv \<or> uv \<in> set (queue st)"
        using O False by (simp add: obligation_def Let_def tv_def uv_def)
      have "top_le_target (additional_report_step_on A st) v \<or> \<not> top_le_target (additional_report_step_on A st) uv \<or> uv \<in> set (queue (additional_report_step_on A st))"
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
            note TE = next_target_exact[OF L[OF v] K[OF v] DS[OF v] ne tv_def]
            have tvv: "tv \<noteq> v" "reachable v tv" using TE by auto
            note SP = tree_first_hop_props[OF tvv(2) tvv(1)]
            have on_tree_path: "on_tree_path v tv uv" using SP(1) uv_def by simp
            have uvn: "uv < n" using tree_first_hop_edge[OF tvv(2) tvv(1)] E_V uv_def by auto
            have tu: "tv \<in> unsettled st uv" using path_prefix(2)[OF L[OF v] L[OF uvn] ne tv_def on_tree_path False] .
            have len: "length (settled_order st v) \<le> length (settled_order st uv)"
              using report_set_D(2)[OF D(9) Av ne uvn] tu by blast
            note PP = path_prop_rows[OF L[OF v] L[OF uvn] ne tv_def on_tree_path False len]
            note GH = top_le_target_hd[OF L[OF uvn] DS[OF uvn] Hall[OF uvn] gu]
            have ttv: "t = tv" using GH(3) PP(3) True t_def by simp
            have ne_u: "unsettled st u \<noteq> {}" using PP(2) True by simp
            have "parent st u tv = tree_parent u tv"
              using next_target_exact(4)[OF L[OF un(1)] K[OF un(1)] DS[OF un(1)] ne_u] PP(3) True by simp
            then have xx: "x = tree_parent u tv" using x_def ttv by simp
            have uvt: "u \<noteq> tv" using GH(1) PP(3) True next_target_exact(1)[OF L[OF un(1)] K[OF un(1)] DS[OF un(1)] ne_u]
              by simp
            note PK = pruning_key[OF tvv(2) tvv(1) uv_def[folded True] uvt[folded True]]
            have xv: "x = tree_parent v tv" "x \<noteq> v" "tree_first_hop v x = u"
              using PK True xx by auto
            have xL: "x \<in> set (settled_order st v)"
            proof (rule ccontr)
              assume "x \<notin> set (settled_order st v)"
              then have "x \<in> unsettled st v" using PK(4) xv(1) inv_settled_order_unsettled[OF L[OF v]] by simp
              moreover have "\<kappa> v x < \<kappa> v tv" using PK(5) xv(1) by (simp add: kappa_def key_less_iff)
              ultimately show False using next_target_props(2)[OF ne] tv_def by (simp add: not_le[symmetric])
            qed
            have vC: "v \<in> set (filter A (sources_via st x u))" using IC v xv xL Av by (auto simp: inv_sources_via_def)
            have Dt: "distance st1 v t = Some (the (distance st v tv))"
              using TE(3) tvv(2) reachable_delta ttv by fastforce
            have unv: "\<not> settled st1 v t" using TE(6) inv_settled_order_settled[OF L[OF v]] ttv by simp
            have "key_le (top_key (additional_report_step_on A st) v) (Some (the (distance st v tv), tv))"
              unfolding res using fold_offer_top_le_target[OF vC unv Dt] ttv by simp
            moreover have "next_target (additional_report_step_on A st) v = next_target st v"
              using mono_step_next_target[OF M2] by simp
            ultimately have "top_le_target (additional_report_step_on A st) v"
              using top_le_target_of_offer_next_target'[OF L[OF v] K[OF v] DS[OF v] ne] tv_def by simp
            then show ?thesis by simp
          qed }
        ultimately show ?thesis using disj by blast
      qed
      then show ?thesis using False by (simp add: obligation_def Let_def tv_def uv_def tg so)
    qed
  qed
  have fr: "settled_order (additional_report_step_on A st) = settled_order st" "settled (additional_report_step_on A st) = settled st"
    "distance (additional_report_step_on A st) = distance st" "parent (additional_report_step_on A st) = parent st" "first_hop (additional_report_step_on A st) = first_hop st"
    "sources_via (additional_report_step_on A st) = sources_via st" "edge_pointer (additional_report_step_on A st) = edge_pointer st"
  proof -
    have "first_hop (fold (\<lambda>s. offer s t) ss st1) = first_hop st1" "edge_pointer (fold (\<lambda>s. offer s t) ss st1) = edge_pointer st1"
      "sources_via (fold (\<lambda>s. offer s t) ss st1) = sources_via st1" for ss
      by (induction ss arbitrary: st1) (auto simp: offer_def split: option.splits)
    then show "first_hop (additional_report_step_on A st) = first_hop st" "sources_via (additional_report_step_on A st) = sources_via st"
      "edge_pointer (additional_report_step_on A st) = edge_pointer st"
      unfolding res by simp_all
  qed (use M2 in \<open>auto simp: mono_step_def\<close>)
  have Rs: "inv_row (additional_report_step_on A st) y" if "y < n" for y
    using I that Hs[OF that] unfolding inv_report_on_def inv_row_def inv_settled_order_def inv_distance_def fr by blast
  have Os: "inv_outside (additional_report_step_on A st)"
  proof -
    have "stack (additional_report_step_on A st) y = stack st y" if "y \<ge> n" for y
    proof -
      have "stack (fold (\<lambda>s. offer s t) ss st1) y = stack st1 y" if "set ss \<subseteq> {..<n}" for ss
        using that \<open>y \<ge> n\<close> by (induction ss arbitrary: st1) (auto simp: offer_def split: option.splits)
      then show ?thesis unfolding res using Csub by simp
    qed
    then show ?thesis using D(7) fr(1,2) by (simp add: inv_outside_def)
  qed
  have Cs: "inv_sources_via (additional_report_step_on A st)" using IC fr by (simp add: inv_sources_via_def)
  have Ps: "inv_edge_pointer (additional_report_step_on A st)" using D(6) fr by (simp add: inv_edge_pointer_def)
  show ?thesis unfolding inv_report_on_def using Rs Cs Ps Os Qs RS IRs by blast
qed

text \<open>Lemmas 4 and 7 for \<open>A\<close>: when \<open>Q\<close> is empty, every source of \<open>A\<close> with an
  unsettled vertex has its target at the top of its stack.\<close>
lemma report_on_end_top_le_target:
  assumes I: "inv_report_on A m st" and Q: "queue st = []"
  shows "A v \<Longrightarrow> unsettled st v \<noteq> {} \<Longrightarrow> top_le_target st v"
proof (induction "edge_count v (next_target st v)" arbitrary: v rule: less_induct)
  case less
  note D = inv_report_on_D[OF I]
  note L = D(1) and K = D(2) and DS = D(3)
  have v: "v < n" using report_set_D(1)[OF D(9) less.prems(1)] .
  define t where "t = next_target st v"
  define u where "u = tree_first_hop v t"
  note TE = next_target_exact[OF L[OF v] K[OF v] DS[OF v] less.prems(2) t_def]
  have tv: "t \<noteq> v" "reachable v t" using TE by auto
  note SE = tree_first_hop_edge[OF tv(2) tv(1)]
  obtain e where e: "e < m" "es!e = (v,u)" using SE(1) u_def by (auto simp: in_set_conv_nth)
  have O: "obligation st v" using I e v less.prems by (auto simp: inv_report_on_def u_def t_def)
  show ?case
  proof (cases "t \<in> set (settled_order st u)")
    case True then show ?thesis using O by (simp add: obligation_def Let_def t_def u_def)
  next
    case False
    have disj: "top_le_target st v \<or> \<not> top_le_target st u" using O False Q by (simp add: obligation_def Let_def t_def u_def)
    have un: "u < n" using SE(1) E_V u_def by auto
    have on_tree_path: "on_tree_path v t u" using tree_first_hop_props(1)[OF tv(2) tv(1)] u_def by simp
    have tu: "t \<in> unsettled st u" using path_prefix(2)[OF L[OF v] L[OF un] less.prems(2) t_def on_tree_path False] .
    have len: "length (settled_order st v) \<le> length (settled_order st u)"
      using report_set_D(2)[OF D(9) less.prems un] tu by blast
    note PP = path_prop_rows[OF L[OF v] L[OF un] less.prems(2) t_def on_tree_path False len]
    have Au: "A u"
    proof -
      have "length (settled_order st u) = length (settled_order st v)"
        using inv_settled_order_len_eq[OF L[OF v] L[OF un] PP(1)] .
      then show ?thesis using report_set_D(3)[OF D(9) less.prems un PP(2)] by blast
    qed
    have "edge_count u t < edge_count v t"
    proof -
      have "the (\<delta> v t) = the (\<delta> v u) \<oplus> the (\<delta> u t)" using on_tree_path_split[OF on_tree_path] by simp
      then show ?thesis using SE(2) u_def by (simp add: edge_count_def edge_dist_pair_def dist_pair_add_def)
    qed
    then have "top_le_target st u" using less.hyps[OF _ Au PP(2)] PP(3) t_def by simp
    then show ?thesis using disj by simp
  qed
qed

lemma report_on_end:
  assumes I: "inv_report_on A m st" and Q: "queue st = []" and Av: "A v"
  shows "unsettled st v \<noteq> {} \<Longrightarrow> stack st v \<noteq> [] \<and> hd (stack st v) = next_target st v"
    "unsettled st v = {} \<Longrightarrow> stack st v = []"
proof -
  note D = inv_report_on_D[OF I]
  have v: "v < n" using report_set_D(1)[OF D(9) Av] .
  show "unsettled st v \<noteq> {} \<Longrightarrow> stack st v \<noteq> [] \<and> hd (stack st v) = next_target st v"
    using top_le_target_hd[OF D(1)[OF v] D(3)[OF v] D(4)[OF v] report_on_end_top_le_target[OF I Q Av]] by simp
  show "unsettled st v = {} \<Longrightarrow> stack st v = []"
    using top_lower(3)[OF D(1)[OF v] D(3)[OF v] D(4)[OF v]] by blast
qed

subsection \<open>Settling the target of a source\<close>

text \<open>Settling the target of one source keeps all rows correct, wherever the target is
  in the stack.\<close>
lemma settle_next_target_rows:
  assumes I: "inv_rows st" and s: "s < n" and ne: "unsettled st s \<noteq> {}"
  shows "inv_rows (settle s (next_target st s) st)"
    "settled_order (settle s (next_target st s) st) s = settled_order st s @ [next_target st s]"
    "\<And>v. v \<noteq> s \<Longrightarrow> settled_order (settle s (next_target st s) st) v = settled_order st v"
proof -
  have R: "inv_row st s" using I s by (simp add: inv_rows_def)
  note RD = inv_row_D[OF R]
  let ?st' = "settle s (next_target st s) st"
  show L': "settled_order ?st' s = settled_order st s @ [next_target st s]" by (simp add: settle_simps)
  show "\<And>v. v \<noteq> s \<Longrightarrow> settled_order ?st' v = settled_order st v" by (simp add: settle_simps)
  have new: "inv_row ?st' s"
  proof -
    have len: "length (settled_order ?st' s) = Suc (length (settled_order st s))" using L' by simp
    have SO: "inv_settled_order (length (settled_order ?st' s)) ?st' s"
      unfolding len by (rule settle_next_target_inv_settled_order[OF RD(1-3) RD(4) ne])
    have mem: "s \<in> set (settled_order ?st' s)" using L' RD(5) by simp
    show ?thesis unfolding inv_row_def
      using SO settle_next_target_inv_distance[OF RD(1-3) RD(4) ne] settle_next_target_inv_stack[OF RD(1-3) RD(4) ne] mem
      by blast
  qed
  have others: "inv_row ?st' v" if "v < n" "v \<noteq> s" for v
    using same_row_inv_row[OF settle_row_other[OF that(2)]] I that by (simp add: inv_rows_def)
  have C: "inv_sources_via st" "inv_edge_pointer st" "inv_outside st" "queue st = []" using I by (auto simp: inv_rows_def)
  show "inv_rows ?st'"
    unfolding inv_rows_def
    using new others settle_next_target_inv_sources_via[OF RD(1-3) RD(4) ne C(1) s]
      settle_inv_edge_pointer[OF C(2)] settle_inv_outside[OF s C(3)] C(4)
    by (auto simp: settle_simps)
qed


subsection \<open>The Bulldoze Phase\<close>

definition out_edges :: "nat \<Rightarrow> nat list" where
  "out_edges s = filter (\<lambda>e. fst (es!e) = s) [0..<m]"

lemma out_edges_iff: "e \<in> set (out_edges s) \<longleftrightarrow> e < m \<and> fst (es!e) = s"
  by (auto simp: out_edges_def)

lemma distinct_out_edges: "distinct (out_edges s)"
  by (simp add: out_edges_def)

text \<open>Advance the pointer of edge \<open>e = (s,u)\<close> to the first vertex of \<open>L[u]\<close> not settled
  from \<open>s\<close>.\<close>
definition advance_edge :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "advance_edge e st = st\<lparr>edge_pointer := (edge_pointer st)(e := skip_settled st (fst (es!e)) (snd (es!e)) (edge_pointer st e))\<rparr>"

text \<open>An edge is \<^emph>\<open>Found\<close> if the pointer is inside \<open>L[u]\<close>; then its candidate is the
  vertex there. It is \<^emph>\<open>NotFound\<close> (blocking) if \<open>L[u]\<close> is exhausted but \<open>u\<close> is not
  finished. A self-loop is never on a selected path, so it never blocks.\<close>
definition edge_found :: "'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "edge_found st e \<longleftrightarrow> edge_pointer st e < length (settled_order st (snd (es!e)))"

definition edge_candidate :: "'w prr_state \<Rightarrow> nat \<Rightarrow> nat" where
  "edge_candidate st e = settled_order st (snd (es!e)) ! edge_pointer st e"

definition edge_blocked :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "edge_blocked fin st e \<longleftrightarrow> \<not> edge_found st e \<and> snd (es!e) \<noteq> fst (es!e) \<and> \<not> fin (snd (es!e))"

definition bulldoze_candidates :: "'w prr_state \<Rightarrow> nat \<Rightarrow> nat set" where
  "bulldoze_candidates st s = {edge_candidate st e | e. e \<in> set (out_edges s) \<and> edge_found st e
     \<and> distance st s (edge_candidate st e) \<noteq> None}"

text \<open>The Found candidate minimizing \<open>(D[s,v], v)\<close>.\<close>
definition bulldoze_choice :: "'w prr_state \<Rightarrow> nat \<Rightarrow> nat" where
  "bulldoze_choice st s = snd (Min ((\<lambda>v. (the (distance st s v), v)) ` bulldoze_candidates st s))"

lemma finite_bulldoze_candidates[simp, intro!]: "finite (bulldoze_candidates st s)"
proof -
  have "bulldoze_candidates st s \<subseteq> edge_candidate st ` set (out_edges s)" by (auto simp: bulldoze_candidates_def)
  then show ?thesis by (rule finite_subset) simp
qed

lemma skip_settled_cong:
  "settled st' = settled st \<Longrightarrow> settled_order st' = settled_order st \<Longrightarrow> skip_settled st' = skip_settled st"
  by (simp add: fun_eq_iff skip_settled_def)

lemma fold_advance_edge:
  assumes "distinct es'"
  shows "fold advance_edge es' st = st\<lparr>edge_pointer := (\<lambda>e. if e \<in> set es'
      then skip_settled st (fst (es!e)) (snd (es!e)) (edge_pointer st e) else edge_pointer st e)\<rparr>"
  using assms
proof (induction es' arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons a es')
  let ?st = "advance_edge a st"
  have sk: "skip_settled ?st = skip_settled st" by (rule skip_settled_cong) (simp_all add: advance_edge_def)
  have "fold advance_edge (a # es') st = fold advance_edge es' ?st" by simp
  also have "\<dots> = ?st\<lparr>edge_pointer := (\<lambda>e. if e \<in> set es'
      then skip_settled ?st (fst (es!e)) (snd (es!e)) (edge_pointer ?st e) else edge_pointer ?st e)\<rparr>"
    using Cons by simp
  also have "\<dots> = st\<lparr>edge_pointer := (\<lambda>e. if e \<in> set (a # es')
      then skip_settled st (fst (es!e)) (snd (es!e)) (edge_pointer st e) else edge_pointer st e)\<rparr>"
    using Cons.prems unfolding sk by (auto simp: advance_edge_def fun_eq_iff)
  finally show ?case .
qed

definition advanced :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state" where
  "advanced s st = fold advance_edge (out_edges s) st"

lemma advanced_simps:
  "settled_order (advanced s st) = settled_order st" "settled (advanced s st) = settled st"
  "distance (advanced s st) = distance st" "parent (advanced s st) = parent st" "first_hop (advanced s st) = first_hop st"
  "stack (advanced s st) = stack st" "stack_key (advanced s st) = stack_key st" "sources_via (advanced s st) = sources_via st"
  "queue (advanced s st) = queue st"
  "edge_pointer (advanced s st) e = (if e \<in> set (out_edges s)
      then skip_settled st (fst (es!e)) (snd (es!e)) (edge_pointer st e) else edge_pointer st e)"
  unfolding advanced_def fold_advance_edge[OF distinct_out_edges] by simp_all

text \<open>The facts about pointers and candidates depend only on the settled orders and the
  pointers; they are stated for any state with these invariants, so that theory
  \<open>PRR_Bulldoze_Double_Pruned\<close> can reuse them.\<close>
definition inv_orders :: "'w prr_state \<Rightarrow> bool" where
  "inv_orders st \<longleftrightarrow> (\<forall>v<n. inv_settled_order (length (settled_order st v)) st v \<and> v \<in> set (settled_order st v))
     \<and> inv_edge_pointer st"

lemma advanced_pointer:
  assumes P: "inv_edge_pointer st" and e: "e \<in> set (out_edges s)"
  defines "u \<equiv> snd (es!e)" and "p \<equiv> edge_pointer (advanced s st) e"
  shows "p \<le> length (settled_order st u)" "\<And>i. i < p \<Longrightarrow> settled st s (settled_order st u ! i)"
    "p < length (settled_order st u) \<Longrightarrow> \<not> settled st s (settled_order st u ! p)"
proof -
  have em: "e < m" and es: "fst (es!e) = s" using e by (auto simp: out_edges_iff)
  have P0: "edge_pointer st e \<le> length (settled_order st u)"
    "\<And>i. i < edge_pointer st e \<Longrightarrow> settled st s (settled_order st u ! i)"
    using P em es by (auto simp: inv_edge_pointer_def u_def)
  have pp: "p = skip_settled st s u (edge_pointer st e)" using e es by (simp add: p_def advanced_simps u_def)
  note SK = skip_settled_props[where s=s, OF P0(1), folded pp]
  show "p \<le> length (settled_order st u)" by (fact SK(2))
  show "\<And>i. i < p \<Longrightarrow> settled st s (settled_order st u ! i)" using SK(3) P0(2) by (metis not_less)
  show "p < length (settled_order st u) \<Longrightarrow> \<not> settled st s (settled_order st u ! p)" by (fact SK(4))
qed

lemma advanced_edge_pointer:
  assumes P: "inv_edge_pointer st"
  shows "inv_edge_pointer (advanced s st)"
  unfolding inv_edge_pointer_def
proof (intro allI impI conjI)
  fix e i assume e: "e < m"
  have P0: "edge_pointer st e \<le> length (settled_order st (snd (es!e)))"
    "\<And>i. i < edge_pointer st e \<Longrightarrow> settled st (fst (es!e)) (settled_order st (snd (es!e)) ! i)"
    using P e by (auto simp: inv_edge_pointer_def)
  note SK = skip_settled_props[where s="fst (es!e)", OF P0(1)]
  show "edge_pointer (advanced s st) e \<le> length (settled_order (advanced s st) (snd (es!e)))"
    using SK(2) P0(1) by (simp add: advanced_simps)
  show "settled (advanced s st) (fst (es!e)) (settled_order (advanced s st) (snd (es!e)) ! i)"
    if "i < edge_pointer (advanced s st) e" for i
    using that P0(2) SK(3) by (cases "e \<in> set (out_edges s)"; cases "i < edge_pointer st e") (auto simp: advanced_simps not_less)
qed

lemma advanced_rows:
  assumes I: "inv_rows st"
  shows "inv_rows (advanced s st)"
proof -
  have row: "inv_row (advanced s st) v = inv_row st v" for v
    by (simp add: inv_row_def inv_settled_order_def inv_distance_def inv_stack_def advanced_simps)
  have P: "inv_edge_pointer (advanced s st)" using advanced_edge_pointer I by (simp add: inv_rows_def)
  have O: "inv_outside (advanced s st)" "inv_sources_via (advanced s st)"
    using I by (simp_all add: inv_rows_def inv_outside_def inv_sources_via_def advanced_simps)
  show ?thesis using I row P O by (simp add: inv_rows_def advanced_simps)
qed

text \<open>A Found candidate is an unsettled vertex of \<open>L[u]\<close>, reachable from \<open>s\<close>.\<close>
lemma found_candidate:
  assumes O: "inv_orders st" and s: "s < n" and e: "e \<in> set (out_edges s)" and f: "edge_found (advanced s st) e"
  defines "c \<equiv> edge_candidate (advanced s st) e"
  shows "c \<in> unsettled st s" "c \<in> set (settled_order st (snd (es!e)))"
proof -
  define u where "u = snd (es!e)"
  have em: "e < m" and es: "es!e = (s,u)" using e by (auto simp: out_edges_iff u_def prod_eq_iff)
  have un: "u < n" and su: "(s,u) \<in> set es" using es_nth_V[OF em] es nth_mem[OF em] by auto
  have P: "inv_edge_pointer st" using O by (simp add: inv_orders_def)
  note AP = advanced_pointer[OF P e, folded u_def]
  have p: "edge_pointer (advanced s st) e < length (settled_order st u)" using f by (simp add: edge_found_def advanced_simps u_def)
  show cu: "c \<in> set (settled_order st (snd (es!e)))" using p by (simp add: c_def edge_candidate_def advanced_simps u_def)
  have Lu: "inv_settled_order (length (settled_order st u)) st u" using O un by (simp add: inv_orders_def)
  have "reachable u c" using cu Lu by (auto simp: inv_settled_order_def u_def)
  then have rc: "reachable s c" using reachable_trans[OF reachable_edge[OF reachable_refl su]] by blast
  have nc: "\<not> settled st s c" using AP(3)[OF p] by (simp add: c_def edge_candidate_def advanced_simps u_def)
  show "c \<in> unsettled st s" using rc nc by (simp add: unsettled'_def)
qed

text \<open>A finished source has no unsettled vertex left.\<close>
definition fin_sound :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<Rightarrow> bool" where
  "fin_sound fin st \<longleftrightarrow> (\<forall>u<n. fin u \<longrightarrow> unsettled st u = {})"

text \<open>If no out-edge of \<open>s\<close> is NotFound, the edge to the first vertex of the selected
  path to the target is Found, with the target as candidate.\<close>
lemma target_edge_found:
  assumes O: "inv_orders st" and F: "fin_sound fin st" and s: "s < n"
    and ne: "unsettled st s \<noteq> {}" and nb: "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin (advanced s st) e)"
  obtains e where "e \<in> set (out_edges s)" "snd (es!e) = tree_first_hop s (next_target st s)"
    "edge_found (advanced s st) e" "edge_candidate (advanced s st) e = next_target st s"
proof -
  define t where "t = next_target st s"
  define u where "u = tree_first_hop s t"
  have Ls: "inv_settled_order (length (settled_order st s)) st s" "s \<in> set (settled_order st s)" using O s by (auto simp: inv_orders_def)
  have P: "inv_edge_pointer st" using O by (simp add: inv_orders_def)
  have tu: "t \<in> unsettled st s" using next_target_props(1)[OF ne] t_def by simp
  have tv: "reachable s t" "t \<notin> set (settled_order st s)" using tu inv_settled_order_unsettled[OF Ls(1)] by auto
  have ts: "t \<noteq> s" using tv Ls(2) by auto
  note SP = tree_first_hop_props[OF tv(1) ts]
  note SE = tree_first_hop_edge[OF tv(1) ts]
  have otp: "on_tree_path s t u" using SP(1) u_def by simp
  have us: "u \<noteq> s" using SP(3) u_def by simp
  obtain e where e: "e < m" "es!e = (s,u)" using SE(1) u_def by (auto simp: in_set_conv_nth)
  have eo: "e \<in> set (out_edges s)" using e by (simp add: out_edges_iff)
  have un: "u < n" using SE(1) E_V u_def by auto
  have Lu: "inv_settled_order (length (settled_order st u)) st u" using O un by (simp add: inv_orders_def)
  have ue: "snd (es!e) = u" using e by simp
  note AP = advanced_pointer[OF P eo, unfolded ue]
  have unt: "\<not> settled st s t" using tv(2) inv_settled_order_settled[OF Ls(1)] by simp
  have tL: "t \<in> set (settled_order st u)"
  proof (rule ccontr)
    assume tn: "t \<notin> set (settled_order st u)"
    note PF = path_prefix[OF Ls(1) Lu ne t_def otp tn]
    have all: "settled st s (settled_order st u ! i)" if "i < length (settled_order st u)" for i
      using PF(1) that inv_settled_order_settled[OF Ls(1)] by (metis nth_mem subsetD)
    have np: "\<not> edge_pointer (advanced s st) e < length (settled_order st u)" using AP(3) all by blast
    have "\<not> edge_found (advanced s st) e" using np by (simp add: edge_found_def advanced_simps(1) ue)
    moreover have "\<not> fin u" using F un PF(2) by (auto simp: fin_sound_def)
    ultimately have "edge_blocked fin (advanced s st) e" using us e by (simp add: edge_blocked_def)
    then show False using nb eo by blast
  qed
  obtain i where i: "i < length (settled_order st u)" "settled_order st u ! i = t" using tL by (auto simp: in_set_conv_nth)
  have before: "settled st s (settled_order st u ! i')" if "i' < i" for i'
  proof -
    have "\<kappa> u (settled_order st u ! i') < \<kappa> u (settled_order st u ! i)"
      using Lu that i(1) by (auto simp: inv_settled_order_def sorted_wrt_iff_nth_less)
    moreover have "reachable u (settled_order st u ! i')"
    proof -
      have "settled_order st u ! i' \<in> set (settled_order st u)" using that i(1) by simp
      then show ?thesis using Lu by (auto simp: inv_settled_order_def reachable_set_def)
    qed
    ultimately have "reachable s (settled_order st u ! i') \<and> \<kappa> s (settled_order st u ! i') < \<kappa> s t"
      using kappa_on_tree_path[OF otp] i(2) by auto
    then show ?thesis using next_target_props(2)[OF ne, of "settled_order st u ! i'"] t_def
      by (auto simp: unsettled'_def not_le[symmetric])
  qed
  have pi: "edge_pointer (advanced s st) e = i"
  proof -
    have "\<not> i < edge_pointer (advanced s st) e" using AP(2)[of i] i unt by auto
    moreover have "\<not> edge_pointer (advanced s st) e < i" using AP(3) before i(1) by (meson less_trans)
    ultimately show ?thesis by simp
  qed
  show ?thesis
    by (rule that[OF eo]) (use pi i ue u_def t_def in \<open>simp_all add: edge_found_def edge_candidate_def advanced_simps(1)\<close>)
qed

lemma inv_rows_orders: "inv_rows st \<Longrightarrow> inv_orders st"
  using inv_row_D by (auto simp: inv_rows_def inv_orders_def)

text \<open>Every candidate is an unsettled vertex reachable from \<open>s\<close>, and its tentative
  distance is at least the true one.\<close>
lemma bulldoze_candidate_props:
  assumes I: "inv_rows st" and s: "s < n" and c: "c \<in> bulldoze_candidates (advanced s st) s"
  shows "c \<in> unsettled st s" "\<kappa> s c \<le> (the (distance st s c), c)"
proof -
  obtain e where e: "e \<in> set (out_edges s)" "edge_found (advanced s st) e" "c = edge_candidate (advanced s st) e"
    "distance st s c \<noteq> None"
    using c by (auto simp: bulldoze_candidates_def advanced_simps)
  show U: "c \<in> unsettled st s" using found_candidate(1)[OF inv_rows_orders[OF I] s e(1,2)] e(3) by simp
  have Rs: "inv_row st s" using I s by (simp add: inv_rows_def)
  have cL: "c \<notin> set (settled_order st s)" using U inv_settled_order_settled[OF inv_row_D(1)[OF Rs]] by (simp add: unsettled'_def)
  have Dc: "distance st s c = map_option fst (relax_min (settled_order st s) s c)"
    using inv_row_D(2)[OF Rs] cL by (simp add: inv_distance_def)
  obtain d x where dx: "relax_min (settled_order st s) s c = Some (d,x)" using Dc e(4)
    by (cases "relax_min (settled_order st s) s c") auto
  have sub: "set (settled_order st s) \<subseteq> reachable_set s" using inv_row_D(1)[OF Rs] by (simp add: inv_settled_order_def)
  have "the (\<delta> s c) \<le> d" using relax_min_lower(3)[OF sub dx] .
  then show "\<kappa> s c \<le> (the (distance st s c), c)" using Dc dx by (simp add: kappa_def key_le_iff le_less)
qed

text \<open>The paper's correctness argument for the Bulldoze Phase: if no out-edge of \<open>s\<close> is
  NotFound, the target of \<open>s\<close> is the minimum Found candidate, with its exact distance.\<close>
lemma bulldoze_choice_next_target:
  assumes I: "inv_rows st" and F: "fin_sound fin st" and s: "s < n"
    and ne: "unsettled st s \<noteq> {}" and nb: "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin (advanced s st) e)"
  shows "next_target st s \<in> bulldoze_candidates (advanced s st) s" "bulldoze_choice (advanced s st) s = next_target st s"
proof -
  define t where "t = next_target st s"
  have Rs: "inv_row st s" using I s by (simp add: inv_rows_def)
  note RD = inv_row_D[OF Rs]
  note TE = next_target_exact[OF RD(1) RD(4) RD(2) ne t_def]
  have tv: "t \<noteq> s" "reachable s t" "t \<notin> set (settled_order st s)" using TE by auto
  obtain e where eo: "e \<in> set (out_edges s)" and found: "edge_found (advanced s st) e" "edge_candidate (advanced s st) e = t"
    using target_edge_found[OF inv_rows_orders[OF I] F s ne nb] t_def by blast
  have Dt: "distance st s t = Some (the (\<delta> s t))" using TE(3) tv(2) reachable_delta by fastforce
  show tc: "next_target st s \<in> bulldoze_candidates (advanced s st) s"
    unfolding t_def[symmetric] bulldoze_candidates_def using eo found Dt by (auto simp: advanced_simps)
  let ?K = "(\<lambda>v. (the (distance (advanced s st) s v), v)) ` bulldoze_candidates (advanced s st) s"
  have kt: "(the (distance st s t), t) = \<kappa> s t" using Dt by (simp add: kappa_def)
  have least: "(the (distance st s t), t) \<le> k" if kK: "k \<in> ?K" for k
  proof -
    obtain c where c: "c \<in> bulldoze_candidates (advanced s st) s" "k = (the (distance (advanced s st) s c), c)"
      using kK by blast
    then have c2: "k = (the (distance st s c), c)" by (simp add: advanced_simps(3))
    note CP = bulldoze_candidate_props[OF I s c(1)]
    have "\<kappa> s t \<le> \<kappa> s c" using next_target_props(2)[OF ne CP(1)] t_def by simp
    then show ?thesis using CP(2) kt c2 by simp
  qed
  have "Min ?K = (the (distance st s t), t)"
  proof (rule Min_eqI)
    show "finite ?K" by simp
    show "(the (distance st s t), t) \<in> ?K" using tc t_def by (force simp: advanced_simps)
  qed (use least in blast)
  then show "bulldoze_choice (advanced s st) s = next_target st s" by (simp add: bulldoze_choice_def t_def)
qed

lemma bulldoze_candidates_empty:
  assumes I: "inv_rows st" and s: "s < n" and fin: "unsettled st s = {}"
  shows "bulldoze_candidates (advanced s st) s = {}"
  using bulldoze_candidate_props(1)[OF I s] fin by blast

subsection \<open>One Bulldoze step\<close>

definition bulldoze_step :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state \<times> bulldoze_result" where
  "bulldoze_step fin s st = (let st1 = advanced s st in
     if \<exists>e\<in>set (out_edges s). edge_blocked fin st1 e then (st1, Blocked)
     else if bulldoze_candidates st1 s = {} then (st1, Finished)
     else (settle s (bulldoze_choice st1 s) st1, Settled))"

lemma fin_sound_same: "fin_sound fin st \<Longrightarrow> settled st' = settled st \<Longrightarrow> fin_sound fin st'"
  by (simp add: fin_sound_def unsettled'_def)

lemma unsettled_advanced[simp]: "unsettled (advanced s st) = unsettled st" "next_target (advanced s st) = next_target st"
  by (simp_all add: advanced_simps)

text \<open>What a step guarantees, for any type of states \<open>'s\<close> with a projection to the PR\&R
  state: \<open>Finished\<close> means the source has nothing left, \<open>Blocked\<close> settles nothing, and
  \<open>Settled\<close> settles the target of the source.\<close>
definition step_post :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> bulldoze_result \<Rightarrow> bool" where
  "step_post proj s S S' r \<longleftrightarrow> (r = Finished \<longrightarrow> unsettled (proj S) s = {})
     \<and> (r \<noteq> Settled \<longrightarrow> settled_order (proj S') = settled_order (proj S) \<and> settled (proj S') = settled (proj S))
     \<and> (r = Settled \<longrightarrow> unsettled (proj S) s \<noteq> {}
        \<and> settled_order (proj S') = (settled_order (proj S))(s := settled_order (proj S) s @ [next_target (proj S) s])
        \<and> settled (proj S') = update2 (settled (proj S)) s (next_target (proj S) s) True)"

lemma bulldoze_step_correct:
  assumes I: "inv_rows st" and F: "fin_sound fin st" and s: "s < n"
  defines "r \<equiv> bulldoze_step fin s st"
  shows "inv_rows (fst r) \<and> step_post id s st (fst r) (snd r)"
proof -
  let ?st1 = "advanced s st"
  have I1: "inv_rows ?st1" by (rule advanced_rows[OF I])
  consider (blocked) "\<exists>e\<in>set (out_edges s). edge_blocked fin ?st1 e"
    | (finished) "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin ?st1 e)" "bulldoze_candidates ?st1 s = {}"
    | (settled) "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin ?st1 e)" "bulldoze_candidates ?st1 s \<noteq> {}"
    by blast
  then have all: "inv_rows (fst r) \<and> (snd r = Finished \<longrightarrow> unsettled st s = {})
    \<and> (snd r \<noteq> Settled \<longrightarrow> settled_order (fst r) = settled_order st \<and> settled (fst r) = settled st)
    \<and> (snd r = Settled \<longrightarrow> unsettled st s \<noteq> {} \<and> settled_order (fst r) = (settled_order st)(s := settled_order st s @ [next_target st s])
       \<and> settled (fst r) = update2 (settled st) s (next_target st s) True)"
  proof cases
    case blocked
    then have "r = (?st1, Blocked)" by (simp add: r_def bulldoze_step_def)
    then show ?thesis using I1 by (simp add: advanced_simps)
  next
    case finished
    then have rr: "r = (?st1, Finished)" by (simp add: r_def bulldoze_step_def)
    have "unsettled st s = {}"
    proof (rule ccontr)
      assume "unsettled st s \<noteq> {}"
      then show False using bulldoze_choice_next_target(1)[OF I F s _ finished(1)] finished(2) by blast
    qed
    then show ?thesis using I1 rr by (simp add: advanced_simps)
  next
    case settled
    have ne: "unsettled st s \<noteq> {}" using bulldoze_candidates_empty[OF I s] settled(2) by blast
    have ch: "bulldoze_choice ?st1 s = next_target ?st1 s" using bulldoze_choice_next_target(2)[OF I F s ne settled(1)] by simp
    have rr: "r = (settle s (next_target ?st1 s) ?st1, Settled)" using settled ch by (simp add: r_def bulldoze_step_def)
    have ne1: "unsettled ?st1 s \<noteq> {}" using ne by simp
    note SR = settle_next_target_rows[OF I1 s ne1]
    show ?thesis using SR(1) rr ne by (simp add: settle_simps advanced_simps)
  qed
  then show ?thesis by (simp add: step_post_def)
qed

text \<open>A step function for the Bulldoze Phase: its invariant \<open>I\<close> keeps the settled
  orders well-formed, and it is preserved by steps that meet \<open>step_post\<close>.\<close>
definition step_spec :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ((nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<times> bulldoze_result) \<Rightarrow> bool" where
  "step_spec proj I step \<longleftrightarrow> (\<forall>S v. I S \<longrightarrow> v < n \<longrightarrow> inv_settled_order (length (settled_order (proj S) v)) (proj S) v)
     \<and> (\<forall>fin s S. I S \<longrightarrow> fin_sound fin (proj S) \<longrightarrow> s < n \<longrightarrow>
          I (fst (step fin s S)) \<and> step_post proj s S (fst (step fin s S)) (snd (step fin s S)))"

lemma step_specD:
  assumes SP: "step_spec proj I step" and I: "I S"
  shows "v < n \<Longrightarrow> inv_settled_order (length (settled_order (proj S) v)) (proj S) v"
    "fin_sound fin (proj S) \<Longrightarrow> s < n \<Longrightarrow> step fin s S = (S', r) \<Longrightarrow> I S' \<and> step_post proj s S S' r"
proof -
  show "v < n \<Longrightarrow> inv_settled_order (length (settled_order (proj S) v)) (proj S) v" using SP I by (simp add: step_spec_def)
  assume "fin_sound fin (proj S)" "s < n" "step fin s S = (S', r)"
  then show "I S' \<and> step_post proj s S S' r" using SP I unfolding step_spec_def by (metis fst_conv snd_conv)
qed

lemma inv_rows_order: "inv_rows st \<Longrightarrow> v < n \<Longrightarrow> inv_settled_order (length (settled_order st v)) st v"
  using inv_row_D(1) by (auto simp: inv_rows_def)

lemma bulldoze_step_spec: "step_spec id inv_rows bulldoze_step"
  using bulldoze_step_correct inv_rows_order by (simp add: step_spec_def)

lemma length_settled_order_le:
  assumes L: "inv_settled_order (length (settled_order st v)) st v" and v: "v < n"
  shows "length (settled_order st v) \<le> n" "unsettled st v \<noteq> {} \<Longrightarrow> length (settled_order st v) < n"
proof -
  have sub: "set (settled_order st v) \<subseteq> reachable_set v" using L by (simp add: inv_settled_order_def)
  have c: "card (set (settled_order st v)) = length (settled_order st v)" using inv_settled_order_card[OF L] .
  have "card (set (settled_order st v)) \<le> card (reachable_set v)" using card_mono[OF finite_reachable_set sub] .
  then show "length (settled_order st v) \<le> n" using c card_reachable_set_le[OF v] by simp
  assume "unsettled st v \<noteq> {}"
  then have "set (settled_order st v) \<subset> reachable_set v" using sub inv_settled_order_full_iff[OF L] by auto
  then have "card (set (settled_order st v)) < card (reachable_set v)" by (rule psubset_card_mono[OF finite_reachable_set])
  then show "length (settled_order st v) < n" using c card_reachable_set_le[OF v] by simp
qed


subsection \<open>The Bulldoze Phase\<close>

text \<open>Repeat the step for one source until it is blocked or finished; the result tells
  whether it is finished. The phase is stated for any step meeting \<open>step_spec\<close>, so
  that theory \<open>PRR_Bulldoze_Double_Pruned\<close> can reuse it.\<close>
definition bulldoze_source :: "((nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<times> bulldoze_result) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<times> bool" where
  "bulldoze_source step fin s S = (case while (\<lambda>(S, r). r = Settled) (\<lambda>(S, r). step fin s S) (S, Settled) of
     (S', r) \<Rightarrow> (S', r = Finished))"

definition phase_step :: "((nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<times> bulldoze_result) \<Rightarrow> nat \<Rightarrow> 's \<times> (nat \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)" where
  "phase_step step s X = (case X of (S, fin) \<Rightarrow> if fin s then (S, fin) else
     (case bulldoze_source step fin s S of (S', f) \<Rightarrow> (S', fin(s := f))))"

definition bulldoze_phase :: "((nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<times> bulldoze_result) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)" where
  "bulldoze_phase step X = fold (phase_step step) [0..<n] X"

text \<open>The number of vertices the unfinished sources may still settle.\<close>
definition remaining :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool) \<Rightarrow> nat" where
  "remaining proj X = (\<Sum>s<n. if snd X s then 0 else Suc n - length (settled_order (proj (fst X)) s))"

definition inv_bulldoze :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "inv_bulldoze proj I X \<longleftrightarrow> I (fst X) \<and> fin_sound (snd X) (proj (fst X))"

lemma bulldoze_source_correct:
  fixes S :: 's
  assumes SP: "step_spec proj I step" and I: "I S" and F: "fin_sound fin (proj S)" and s: "s < n"
  obtains S' f where "bulldoze_source step fin s S = (S', f)" "I S'" "fin_sound fin (proj S')"
    "f \<Longrightarrow> unsettled (proj S') s = {}"
    "\<And>v. v \<noteq> s \<Longrightarrow> settled_order (proj S') v = settled_order (proj S) v"
    "length (settled_order (proj S) s) \<le> length (settled_order (proj S') s)"
proof -
  define P where "P Y \<longleftrightarrow> (case Y of (S', r) \<Rightarrow> I S' \<and> fin_sound fin (proj S')
     \<and> (r = Finished \<longrightarrow> unsettled (proj S') s = {}) \<and> (\<forall>v. v \<noteq> s \<longrightarrow> settled_order (proj S') v = settled_order (proj S) v)
     \<and> length (settled_order (proj S) s) \<le> length (settled_order (proj S') s))" for Y :: "'s \<times> bulldoze_result"
  define \<mu> where "\<mu> Y = (case Y of (S', r) \<Rightarrow> 2 * (n - length (settled_order (proj S') s)) + (if r = Settled then 1 else 0))"
    for Y :: "'s \<times> bulldoze_result"
  have "P (while (\<lambda>(S, r). r = Settled) (\<lambda>(S, r). step fin s S) (S, Settled))
     \<and> (case while (\<lambda>(S, r). r = Settled) (\<lambda>(S, r). step fin s S) (S, Settled) of (_, r) \<Rightarrow> r \<noteq> Settled)"
  proof (rule while_rule[where P = P and r = "measure \<mu>"])
    show "P (S, Settled)" using I F by (simp add: P_def)
  next
    fix Y assume PY: "P Y" and c: "case Y of (S, r) \<Rightarrow> r = Settled"
    obtain S1 r where Y: "Y = (S1, r)" by (cases Y)
    have I': "I S1" "fin_sound fin (proj S1)" "\<forall>v. v \<noteq> s \<longrightarrow> settled_order (proj S1) v = settled_order (proj S) v"
      "length (settled_order (proj S) s) \<le> length (settled_order (proj S1) s)"
      using PY by (auto simp: P_def Y)
    obtain S2 r' where R: "step fin s S1 = (S2, r')" by (cases "step fin s S1")
    have BS: "I S2" "step_post proj s S1 S2 r'" using step_specD(2)[OF SP I'(1,2) s R] by auto
    note BP = BS(2)[unfolded step_post_def]
    have so: "settled_order (proj S2) v = settled_order (proj S1) v" if "v \<noteq> s" for v
      using BP that by (cases "r' = Settled") auto
    have len: "length (settled_order (proj S1) s) \<le> length (settled_order (proj S2) s)"
      using BP by (cases "r' = Settled") auto
    have F'': "fin_sound fin (proj S2)"
    proof (cases "r' = Settled")
      case True
      then have "settled (proj S2) = update2 (settled (proj S1)) s (next_target (proj S1) s) True" using BP by simp
      then show ?thesis using I'(2) by (auto simp: fin_sound_def unsettled'_def)
    next
      case False then show ?thesis using BP I'(2) fin_sound_same by fastforce
    qed
    have us: "r' \<noteq> Settled \<Longrightarrow> unsettled (proj S2) s = unsettled (proj S1) s" using BP by (simp add: unsettled'_def)
    show "P ((\<lambda>(S, r). step fin s S) Y)"
      using BS(1) BP R I' so len F'' us by (auto simp: P_def Y)
    have "\<mu> (S2, r') < \<mu> (S1, r)"
    proof (cases "r' = Settled")
      case True
      then have ne: "unsettled (proj S1) s \<noteq> {}"
        and l: "length (settled_order (proj S2) s) = Suc (length (settled_order (proj S1) s))"
        using BP by auto
      have "length (settled_order (proj S1) s) < n" using length_settled_order_le(2)[OF step_specD(1)[OF SP I'(1) s] s ne] .
      then show ?thesis using c l True by (simp add: \<mu>_def Y)
    next
      case False
      then have "settled_order (proj S2) = settled_order (proj S1)" using BP by simp
      then show ?thesis using c False by (simp add: \<mu>_def Y)
    qed
    then show "((\<lambda>(S, r). step fin s S) Y, Y) \<in> measure \<mu>" using R by (simp add: Y)
  next
    fix Y assume "P Y" "\<not> (case Y of (S, r) \<Rightarrow> r = Settled)"
    then show "P Y \<and> (case Y of (_, r) \<Rightarrow> r \<noteq> Settled)" by (auto split: prod.splits)
  qed simp
  then obtain S' r where W: "while (\<lambda>(S, r). r = Settled) (\<lambda>(S, r). step fin s S) (S, Settled) = (S', r)" "P (S', r)"
    by (cases "while (\<lambda>(S, r). r = Settled) (\<lambda>(S, r). step fin s S) (S, Settled)") auto
  show ?thesis
    by (rule that[of S' "r = Finished"]) (use W in \<open>auto simp: bulldoze_source_def P_def\<close>)
qed

lemma remaining_upd:
  assumes s: "s < n" "\<not> fin s" and so: "\<And>v. v \<noteq> s \<Longrightarrow> settled_order (proj S') v = settled_order (proj S) v"
    and len: "length (settled_order (proj S) s) \<le> length (settled_order (proj S') s)"
  shows "remaining proj (S', fin(s := f)) \<le> remaining proj (S, fin)"
  unfolding remaining_def
  by (rule sum_mono) (use s so len in auto)

lemma phase_step_correct:
  fixes Y :: "'s \<times> (nat \<Rightarrow> bool)"
  assumes SP: "step_spec proj I step" and IY: "inv_bulldoze proj I Y" and sn: "s < n"
  shows "inv_bulldoze proj I (phase_step step s Y)" "remaining proj (phase_step step s Y) \<le> remaining proj Y"
    "\<And>v. snd Y v \<Longrightarrow> snd (phase_step step s Y) v"
    "\<And>v. length (settled_order (proj (fst Y)) v) \<le> length (settled_order (proj (fst (phase_step step s Y))) v)"
proof -
  obtain S fin where Y: "Y = (S, fin)" by (cases Y)
  have "inv_bulldoze proj I (phase_step step s Y) \<and> remaining proj (phase_step step s Y) \<le> remaining proj Y
    \<and> (\<forall>v. snd Y v \<longrightarrow> snd (phase_step step s Y) v)
    \<and> (\<forall>v. length (settled_order (proj (fst Y)) v) \<le> length (settled_order (proj (fst (phase_step step s Y))) v))"
  proof (cases "fin s")
    case True then show ?thesis using IY by (simp add: phase_step_def Y)
  next
    case False
    have I': "I S" "fin_sound fin (proj S)" using IY by (auto simp: inv_bulldoze_def Y)
    obtain S' f where B: "bulldoze_source step fin s S = (S', f)" "I S'" "fin_sound fin (proj S')"
      "f \<Longrightarrow> unsettled (proj S') s = {}" "\<And>v. v \<noteq> s \<Longrightarrow> settled_order (proj S') v = settled_order (proj S) v"
      "length (settled_order (proj S) s) \<le> length (settled_order (proj S') s)"
      using bulldoze_source_correct[OF SP I' sn] by blast
    have res: "phase_step step s (S, fin) = (S', fin(s := f))" using False B(1) by (simp add: phase_step_def)
    have "fin_sound (fin(s := f)) (proj S')" using B(3,4) by (auto simp: fin_sound_def)
    moreover have "remaining proj (S', fin(s := f)) \<le> remaining proj (S, fin)"
      by (rule remaining_upd) (use sn False B(5,6) in auto)
    moreover have "length (settled_order (proj S) v) \<le> length (settled_order (proj S') v)" for v
      using B(5,6) by (cases "v = s") auto
    ultimately show ?thesis using B(2) False by (auto simp: res inv_bulldoze_def Y)
  qed
  then show "inv_bulldoze proj I (phase_step step s Y)" "remaining proj (phase_step step s Y) \<le> remaining proj Y"
    "\<And>v. snd Y v \<Longrightarrow> snd (phase_step step s Y) v"
    "\<And>v. length (settled_order (proj (fst Y)) v) \<le> length (settled_order (proj (fst (phase_step step s Y))) v)" by auto
qed

lemma bulldoze_phase_correct:
  fixes X :: "'s \<times> (nat \<Rightarrow> bool)"
  assumes SP: "step_spec proj I step" and I: "inv_bulldoze proj I X"
  shows "inv_bulldoze proj I (bulldoze_phase step X)" "remaining proj (bulldoze_phase step X) \<le> remaining proj X"
    "\<And>v. snd X v \<Longrightarrow> snd (bulldoze_phase step X) v"
    "\<And>v. length (settled_order (proj (fst X)) v) \<le> length (settled_order (proj (fst (bulldoze_phase step X))) v)"
proof -
  define mono where "mono Y Y' \<longleftrightarrow> (\<forall>v. snd Y v \<longrightarrow> snd Y' v)
    \<and> (\<forall>v. length (settled_order (proj (fst Y)) v) \<le> length (settled_order (proj (fst Y')) v))" for Y Y' :: "'s \<times> (nat \<Rightarrow> bool)"
  have "inv_bulldoze proj I (fold (phase_step step) [0..<i] X) \<and> remaining proj (fold (phase_step step) [0..<i] X) \<le> remaining proj X
    \<and> mono X (fold (phase_step step) [0..<i] X)" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0 then show ?case using I by (simp add: mono_def)
  next
    case (Suc i)
    then have IH: "inv_bulldoze proj I (fold (phase_step step) [0..<i] X)" "remaining proj (fold (phase_step step) [0..<i] X) \<le> remaining proj X"
      "mono X (fold (phase_step step) [0..<i] X)" and i: "i < n" by auto
    note PS = phase_step_correct[OF SP IH(1) i]
    show ?case using IH PS by (auto simp: mono_def intro: order_trans)
  qed
  then show "inv_bulldoze proj I (bulldoze_phase step X)" "remaining proj (bulldoze_phase step X) \<le> remaining proj X"
    "\<And>v. snd X v \<Longrightarrow> snd (bulldoze_phase step X) v"
    "\<And>v. length (settled_order (proj (fst X)) v) \<le> length (settled_order (proj (fst (bulldoze_phase step X))) v)"
    by (simp_all add: bulldoze_phase_def mono_def)
qed


subsection \<open>Termination of Report\<close>

lemma additional_report_step_on_Phi:
  assumes I: "inv_report_on A m st" and Q: "queue st \<noteq> []"
  defines "u \<equiv> hd (queue st)"
  defines "x \<equiv> parent st u (hd (stack st u))"
  shows "Phi_scan (additional_report_step_on A st) + Suc (length (sources_via st x u)) \<le> Phi_scan st"
    "Phi_stack (additional_report_step_on A st) \<le> Phi_stack st + length (sources_via st x u)"
    "Phi_settle (additional_report_step_on A st) = Phi_settle st" "Phi_pointer (additional_report_step_on A st) = Phi_pointer st"
proof -
  define t where "t = hd (stack st u)"
  define st1 where "st1 = st\<lparr>queue := tl (queue st)\<rparr>"
  have res: "additional_report_step_on A st = fold (\<lambda>s. offer s t) (filter A (sources_via st x u)) st1"
    by (simp add: additional_report_step_on_def Let_def u_def st1_def t_def x_def)
  note D = inv_report_on_D[OF I]
  note L = D(1) and DS = D(3) and Hall = D(4) and IC = D(5) and IQ = D(8)
  have Qd: "queue st = u # tl (queue st)" "distinct (queue st)" using Q IQ by (auto simp: u_def inv_queue_def)
  have un: "u < n" "stack st u \<noteq> []" "distance st u t = Some (stack_key st u t)"
    using IQ Qd(1) list.set_intros(1)[of u "tl (queue st)"] by (auto simp: inv_queue_def t_def)
  have tn: "t < n" using H_V[OF Hall[OF un(1)]] un(2) by (simp add: t_def)
  have unsettled_t: "\<not> settled st u t" using Hall[OF un(1)] un(2) by (simp add: inv_stack_def t_def)
  have tL: "t \<notin> set (settled_order st u)" using unsettled_t inv_settled_order_settled[OF L[OF un(1)]] by simp
  have Dt: "distance st u t = map_option fst (relax_min (settled_order st u) u t)" "relax_min (settled_order st u) u t \<noteq> None \<longrightarrow> parent st u t = snd (the (relax_min (settled_order st u) u t))"
    using DS[OF un(1)] tL by (auto simp: inv_distance_def)
  obtain d0 x0 where r: "relax_min (settled_order st u) u t = Some (d0,x0)" using Dt(1) un(3) by (cases "relax_min (settled_order st u) u t") auto
  have xx: "x = x0" using Dt(2) r by (simp add: x_def t_def)
  note RS = relax_min_SomeD[OF r]
  have rx: "reachable u x" using RS(1) L[OF un(1)] xx by (auto simp: inv_settled_order_def)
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
  have Csub: "set (filter A (sources_via st x u)) \<subseteq> {..<n}" using IC by (auto simp: inv_sources_via_def)
  note FO = fold_offer_Phi[OF H1 tn Csub]
  ultimately show "Phi_scan (additional_report_step_on A st) + Suc (length (sources_via st x u)) \<le> Phi_scan st"
    unfolding res by (meson add_le_mono1 order_trans)
  have "Phi_stack st1 = Phi_stack st" by (simp add: Phi_stack_def)
  moreover have "length (filter A (sources_via st x u)) \<le> length (sources_via st x u)" by simp
  ultimately show "Phi_stack (additional_report_step_on A st) \<le> Phi_stack st + length (sources_via st x u)"
    unfolding res using FO(2) by linarith
  show "Phi_settle (additional_report_step_on A st) = Phi_settle st" "Phi_pointer (additional_report_step_on A st) = Phi_pointer st"
    unfolding res using FO(3,4) by (simp_all add: st1_def Phi_settle_def Phi_pointer_def)
qed

lemma report_on_correct:
  assumes I: "inv_report_on A 0 st"
  shows "inv_report_on A m (report_on A st)" "queue (report_on A st) = []"
proof -
  have "inv_report_on A m (report_on A st) \<and> queue (report_on A st) = []"
    unfolding report_on_def
  proof (rule while_rule[where P = "inv_report_on A m" and r = "measure Phi_scan"])
    show "inv_report_on A m (fold (initial_report_on A) [0..<m] st)" by (rule fold_initial_report_on_inv[OF I])
  next
    fix st' assume "inv_report_on A m st'" "queue st' \<noteq> []"
    then show "inv_report_on A m (additional_report_step_on A st')" "(additional_report_step_on A st', st') \<in> measure Phi_scan"
      using additional_report_step_on_inv additional_report_step_on_Phi(1) by fastforce+
  qed auto
  then show "inv_report_on A m (report_on A st)" "queue (report_on A st) = []" by auto
qed

lemma report_on_frame:
  assumes I: "inv_report_on A 0 st"
  shows "settled_order (report_on A st) = settled_order st" "settled (report_on A st) = settled st"
    "\<And>v. \<not> A v \<Longrightarrow> stack (report_on A st) v = stack st v"
proof -
  have offer_frame: "settled_order (offer s t st) = settled_order st" "settled (offer s t st) = settled st"
    "A s \<Longrightarrow> \<not> A v \<Longrightarrow> stack (offer s t st) v = stack st v" for s t st v
    by (auto simp: offer_def split: option.splits)
  have fo: "settled_order (fold (\<lambda>s. offer s t) ss st) = settled_order st" "settled (fold (\<lambda>s. offer s t) ss st) = settled st"
    "(\<forall>s\<in>set ss. A s) \<Longrightarrow> \<not> A v \<Longrightarrow> stack (fold (\<lambda>s. offer s t) ss st) v = stack st v" for ss t st v
    by (induction ss arbitrary: st) (auto simp: offer_frame)
  have ir: "settled_order (initial_report_on A e st) = settled_order st" "settled (initial_report_on A e st) = settled st"
    "\<not> A v \<Longrightarrow> stack (initial_report_on A e st) v = stack st v" for e st v
    by (auto simp: initial_report_on_def initial_report_edge_def Let_def offer_frame)
  have fi: "settled_order (fold (initial_report_on A) es' st) = settled_order st" "settled (fold (initial_report_on A) es' st) = settled st"
    "\<not> A v \<Longrightarrow> stack (fold (initial_report_on A) es' st) v = stack st v" for es' st v
    by (induction es' arbitrary: st) (auto simp: ir)
  have ar: "settled_order (additional_report_step_on A st) = settled_order st" "settled (additional_report_step_on A st) = settled st"
    "\<not> A v \<Longrightarrow> stack (additional_report_step_on A st) v = stack st v" for st v
    by (simp_all add: additional_report_step_on_def Let_def fo)
  define P where "P st' \<longleftrightarrow> settled_order st' = settled_order st \<and> settled st' = settled st \<and> (\<forall>v. \<not> A v \<longrightarrow> stack st' v = stack st v)"
    for st' :: "'w prr_state"
  have "P (report_on A st) \<and> inv_report_on A m (report_on A st)" unfolding report_on_def
  proof (rule while_rule[where P = "\<lambda>st'. P st' \<and> inv_report_on A m st'" and r = "measure Phi_scan"])
    show "P (fold (initial_report_on A) [0..<m] st) \<and> inv_report_on A m (fold (initial_report_on A) [0..<m] st)"
      using fold_initial_report_on_inv[OF I] by (auto simp: P_def fi)
  next
    fix st' assume "P st' \<and> inv_report_on A m st'" "queue st' \<noteq> []"
    then show "P (additional_report_step_on A st') \<and> inv_report_on A m (additional_report_step_on A st')"
      "(additional_report_step_on A st', st') \<in> measure Phi_scan"
      using additional_report_step_on_inv additional_report_step_on_Phi(1) by (fastforce simp: P_def ar)+
  qed auto
  then show "settled_order (report_on A st) = settled_order st" "settled (report_on A st) = settled st"
    "\<And>v. \<not> A v \<Longrightarrow> stack (report_on A st) v = stack st v" by (auto simp: P_def)
qed

subsection \<open>The Report-and-Run Phase\<close>

text \<open>\<open>A\<close>: the unfinished sources with the fewest settled vertices.\<close>
definition min_len :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool) \<Rightarrow> nat" where
  "min_len proj X = Min {length (settled_order (proj (fst X)) v) | v. v < n \<and> \<not> snd X v}"

definition active :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool" where
  "active proj X s \<longleftrightarrow> s < n \<and> \<not> snd X s \<and> length (settled_order (proj (fst X)) s) = min_len proj X"

text \<open>Run for a source of \<open>A\<close>: settle the top of its stack, or mark it finished if the
  stack is empty.\<close>
definition run_active :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w prr_state \<times> (nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<times> (nat \<Rightarrow> bool)" where
  "run_active A s X = (case X of (st, fin) \<Rightarrow> if A s then
     (if stack st s \<noteq> [] then (settle s (hd (stack st s)) st, fin) else (st, fin(s := True))) else (st, fin))"

definition report_run_phase :: "'w prr_state \<times> (nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<times> (nat \<Rightarrow> bool)" where
  "report_run_phase X = (case X of (st, fin) \<Rightarrow> fold (run_active (active id X)) [0..<n] (report_on (active id X) st, fin))"

lemma active_exists:
  assumes "\<exists>s<n. \<not> snd X s"
  shows "\<exists>s. active proj X s"
proof -
  let ?U = "{length (settled_order (proj (fst X)) v) | v. v < n \<and> \<not> snd X v}"
  have "finite ?U" by simp
  moreover have "?U \<noteq> {}" using assms by auto
  ultimately have "Min ?U \<in> ?U" by (rule Min_in)
  then show ?thesis by (auto simp: active_def min_len_def)
qed

lemma report_set_active:
  assumes F: "fin_sound (snd X) (proj (fst X))"
  shows "report_set (active proj X) (proj (fst X))"
  unfolding report_set_def
proof (intro conjI allI impI)
  fix v assume "active proj X v" then show "v < n" by (simp add: active_def)
next
  fix v z assume Av: "active proj X v" and nev: "unsettled (proj (fst X)) v \<noteq> {}" and z: "z < n"
    and nez: "unsettled (proj (fst X)) z \<noteq> {}"
  let ?U = "{length (settled_order (proj (fst X)) v) | v. v < n \<and> \<not> snd X v}"
  have fz: "\<not> snd X z" using F z nez by (auto simp: fin_sound_def)
  have "length (settled_order (proj (fst X)) z) \<in> ?U" using z fz by auto
  then have "Min ?U \<le> length (settled_order (proj (fst X)) z)" by (intro Min_le) auto
  then show "length (settled_order (proj (fst X)) v) \<le> length (settled_order (proj (fst X)) z)" using Av by (simp add: active_def min_len_def)
next
  fix v z assume Av: "active proj X v" and nev: "unsettled (proj (fst X)) v \<noteq> {}" and z: "z < n"
    and nez: "unsettled (proj (fst X)) z \<noteq> {}" and eq: "length (settled_order (proj (fst X)) z) = length (settled_order (proj (fst X)) v)"
  have fz: "\<not> snd X z" using F z nez by (auto simp: fin_sound_def)
  show "active proj X z" using Av z fz eq by (simp add: active_def)
qed

lemma fin_sound_mono:
  assumes "fin_sound fin st" "\<And>v z. settled st v z \<Longrightarrow> settled st' v z"
  shows "fin_sound fin st'"
  using assms by (fastforce simp: fin_sound_def unsettled'_def)

text \<open>The invariant of the Run loop of the Report-and-Run Phase, after the sources
  below \<open>i\<close>: the sources of \<open>A\<close> among them have settled their target or are finished,
  and every other row is as Report left it.\<close>
definition run_inv :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<Rightarrow> 'w prr_state \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w prr_state \<times> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "run_inv A st st' fin i Y \<longleftrightarrow> inv_rows (fst Y) \<and> fin_sound (snd Y) (fst Y)
     \<and> (\<forall>v. (\<not> A v \<or> i \<le> v) \<longrightarrow> same_row st' (fst Y) v \<and> snd Y v = fin v)
     \<and> (\<forall>v<i. A v \<longrightarrow> snd Y v \<or> settled_order (fst Y) v = settled_order st v @ [next_target st v])"

lemma report_run_setup:
  assumes I: "inv_bulldoze id inv_rows (st, fin)"
  defines "A \<equiv> active id (st, fin)"
  defines "st' \<equiv> report_on A st"
  shows "inv_report_on A 0 st" "inv_rows st'" "fin_sound fin st'" "settled_order st' = settled_order st" "settled st' = settled st"
    "\<And>v. \<not> A v \<Longrightarrow> stack st' v = stack st v"
    "\<And>v. A v \<Longrightarrow> unsettled st' v \<noteq> {} \<Longrightarrow> stack st' v \<noteq> [] \<and> hd (stack st' v) = next_target st' v"
    "\<And>v. A v \<Longrightarrow> unsettled st' v = {} \<Longrightarrow> stack st' v = []" "\<And>v. A v \<Longrightarrow> v < n"
    "queue st' = []" "inv_report_on A m st'"
proof -
  have IR: "inv_rows st" "fin_sound fin st" using I by (auto simp: inv_bulldoze_def)
  have RS: "report_set A st" using report_set_active[of "(st, fin)" id] IR(2) by (simp add: A_def)
  show I0: "inv_report_on A 0 st" by (rule inv_rows_report_on[OF IR(1) RS])
  note RC = report_on_correct[OF I0, folded st'_def]
  note RF = report_on_frame[OF I0, folded st'_def]
  show "inv_rows st'" using RC by (auto simp: inv_rows_def inv_report_on_def)
  show "fin_sound fin st'" using fin_sound_same[OF IR(2) RF(2)] .
  show "settled_order st' = settled_order st" "settled st' = settled st" "\<And>v. \<not> A v \<Longrightarrow> stack st' v = stack st v"
    using RF by simp_all
  show "\<And>v. A v \<Longrightarrow> unsettled st' v \<noteq> {} \<Longrightarrow> stack st' v \<noteq> [] \<and> hd (stack st' v) = next_target st' v"
    "\<And>v. A v \<Longrightarrow> unsettled st' v = {} \<Longrightarrow> stack st' v = []"
    using report_on_end[OF RC] by blast+
  show "\<And>v. A v \<Longrightarrow> v < n" by (simp add: A_def active_def)
  show "queue st' = []" "inv_report_on A m st'" using RC by simp_all
qed

lemma run_inv_step:
  assumes I: "inv_bulldoze id inv_rows (st, fin)"
  defines "A \<equiv> active id (st, fin)"
  defines "st' \<equiv> report_on A st"
  assumes JY: "run_inv A st st' fin i Y" and i: "i < n"
  shows "run_inv A st st' fin (Suc i) (run_active A i Y)"
proof -
  note SU = report_run_setup[OF I, folded A_def st'_def]
  have RF: "settled_order st' = settled_order st" "settled st' = settled st" using SU(4,5) .
  have END: "A v \<Longrightarrow> unsettled st' v \<noteq> {} \<Longrightarrow> stack st' v \<noteq> [] \<and> hd (stack st' v) = next_target st' v"
    "A v \<Longrightarrow> unsettled st' v = {} \<Longrightarrow> stack st' v = []" for v using SU(7,8) by blast+
  have An: "A v \<Longrightarrow> v < n" for v using SU(9) .

  obtain st'' fin'' where Y: "Y = (st'', fin'')" by (cases Y)
  have J1: "inv_rows st''" "fin_sound fin'' st''"
    "\<And>v. \<not> A v \<or> i \<le> v \<Longrightarrow> same_row st' st'' v \<and> fin'' v = fin v"
    "\<And>v. v < i \<Longrightarrow> A v \<Longrightarrow> fin'' v \<or> settled_order st'' v = settled_order st v @ [next_target st v]"
    using JY by (auto simp: run_inv_def Y)
  show ?thesis
  proof (cases "A i")
    case False
    then have "run_active A i Y = Y" by (simp add: run_active_def Y)
    then show ?thesis using JY False by (auto simp: run_inv_def Y less_Suc_eq)
  next
    case True
    have row: "same_row st' st'' i" "fin'' i = fin i" using J1(3)[of i] by auto
    have so: "settled_order st'' i = settled_order st i" "settled st'' i = settled st i" "stack st'' i = stack st' i"
      using row(1) RF(1,2) by (auto simp: same_row_def)
    have tg: "next_target st'' i = next_target st i" "unsettled st'' i = unsettled st i"
      using so(2) by (simp_all add: next_target'_def unsettled'_def)
    have tg': "next_target st' i = next_target st i" "unsettled st' i = unsettled st i"
      using RF(2) by (simp_all add: next_target'_def unsettled'_def)
    show ?thesis
    proof (cases "unsettled st i = {}")
      case True': True
      then have "stack st'' i = []" using END(2)[OF True] so(3) tg' by simp
      then have res: "run_active A i Y = (st'', fin''(i := True))" using \<open>A i\<close> by (simp add: run_active_def Y)
      have "fin_sound (fin''(i := True)) st''" using J1(2) True' tg(2) by (auto simp: fin_sound_def)
      then show ?thesis using J1 res \<open>A i\<close> by (auto simp: run_inv_def less_Suc_eq)
    next
      case False
      have h: "stack st'' i \<noteq> []" "hd (stack st'' i) = next_target st'' i"
        using END(1)[OF True] False so(3) tg tg' by simp_all
      have res: "run_active A i Y = (settle i (next_target st'' i) st'', fin'')" using \<open>A i\<close> h by (simp add: run_active_def Y)
      have ne: "unsettled st'' i \<noteq> {}" using False tg by simp
      note SR = settle_next_target_rows[OF J1(1) An[OF \<open>A i\<close>] ne]
      have F'': "fin_sound fin'' (settle i (next_target st'' i) st'')"
        by (rule fin_sound_mono[OF J1(2)]) (simp add: settle_simps)
      have others: "same_row st' (settle i (next_target st'' i) st'') v \<and> fin'' v = fin v" if "\<not> A v \<or> Suc i \<le> v" for v
      proof -
        have vi: "v \<noteq> i" using that \<open>A i\<close> by auto
        have "same_row st' st'' v \<and> fin'' v = fin v" using J1(3) that by auto
        moreover have "same_row st'' (settle i (next_target st'' i) st'') v" by (rule settle_row_other[OF vi])
        ultimately show ?thesis by (simp add: same_row_def)
      qed
      have old: "fin'' v \<or> settled_order (settle i (next_target st'' i) st'') v = settled_order st v @ [next_target st v]"
        if "v < Suc i" "A v" for v
      proof (cases "v = i")
        case True then show ?thesis using SR(2) so(1) tg(1) by simp
      next
        case False then show ?thesis using J1(4)[of v] that SR(3)[OF False] by simp
      qed
      show ?thesis unfolding run_inv_def res using SR(1) F'' others old by auto
    qed
  qed
qed

lemma run_inv_0: "inv_bulldoze id inv_rows (st, fin) \<Longrightarrow> run_inv (active id (st, fin)) st (report_on (active id (st, fin)) st) fin 0 (report_on (active id (st, fin)) st, fin)"
  using report_run_setup[of st fin] by (simp add: run_inv_def same_row_def)

lemma report_run_phase_correct:
  assumes I: "inv_bulldoze id inv_rows X" and U: "\<exists>s<n. \<not> snd X s"
  shows "inv_bulldoze id inv_rows (report_run_phase X) \<and> remaining id (report_run_phase X) < remaining id X"
    "v < n \<Longrightarrow> \<not> snd (report_run_phase X) v \<Longrightarrow> min_len id X < length (settled_order (fst (report_run_phase X)) v)"
proof -
  obtain st fin where X: "X = (st, fin)" by (cases X)
  define A where "A = active id X"
  have IR: "inv_rows st" "fin_sound fin st" using I by (auto simp: inv_bulldoze_def X)
  have RS: "report_set A st" using report_set_active[of X id] IR(2) by (simp add: A_def X)
  have I0: "inv_report_on A 0 st" by (rule inv_rows_report_on[OF IR(1) RS])
  define st' where "st' = report_on A st"
  note RC = report_on_correct[OF I0, folded st'_def]
  note RF = report_on_frame[OF I0, folded st'_def]
  have IR': "inv_rows st'" using RC by (auto simp: inv_rows_def inv_report_on_def)
  have F': "fin_sound fin st'" using fin_sound_same[OF IR(2) RF(2)] .
  have END: "A v \<Longrightarrow> unsettled st' v \<noteq> {} \<Longrightarrow> stack st' v \<noteq> [] \<and> hd (stack st' v) = next_target st' v"
    "A v \<Longrightarrow> unsettled st' v = {} \<Longrightarrow> stack st' v = []" for v
    using report_on_end[OF RC] by blast+
  have An: "A v \<Longrightarrow> v < n" for v by (simp add: A_def active_def)
  define J where "J = run_inv A st st' fin"
  have step: "J (Suc i) (run_active A i Y)" if "J i Y" "i < n" for i Y
    using run_inv_step[of st fin i Y] that I by (simp add: J_def A_def st'_def X)
  have "J i (fold (run_active A) [0..<i] (st', fin))" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0 show ?case using run_inv_0[of st fin] I by (simp add: J_def A_def st'_def X)
  next
    case (Suc i) then show ?case using step by simp
  qed
  then have JN: "J n (report_run_phase X)" by (simp add: report_run_phase_def X A_def st'_def)
  obtain stf finf where R: "report_run_phase X = (stf, finf)" by (cases "report_run_phase X")
  have JF: "inv_rows stf" "fin_sound finf stf"
    "\<And>v. \<not> A v \<Longrightarrow> same_row st' stf v \<and> finf v = fin v"
    "\<And>v. v < n \<Longrightarrow> A v \<Longrightarrow> finf v \<or> settled_order stf v = settled_order st v @ [next_target st v]"
    using JN by (auto simp: J_def run_inv_def R)
  have inv: "inv_bulldoze id inv_rows (report_run_phase X)" using JF by (simp add: R inv_bulldoze_def)
  obtain a where a: "A a" using active_exists[OF U] by (auto simp: A_def)
  have term_le: "(if finf v then 0 else Suc n - length (settled_order stf v)) \<le> (if fin v then 0 else Suc n - length (settled_order st v))"
    if v: "v < n" for v
  proof (cases "A v")
    case False
    then show ?thesis using JF(3)[OF False] RF(1) by (simp add: same_row_def)
  next
    case True
    then have "\<not> fin v" by (simp add: A_def active_def X)
    then show ?thesis using JF(4)[OF v True] by auto
  qed
  have term_less: "(if finf a then 0 else Suc n - length (settled_order stf a)) < (if fin a then 0 else Suc n - length (settled_order st a))"
  proof -
    have an: "a < n" "\<not> fin a" using a by (auto simp: A_def active_def X)
    have "length (settled_order st a) \<le> n" using length_settled_order_le(1)[OF inv_rows_order[OF IR(1) an(1)] an(1)] .
    then show ?thesis using JF(4)[OF an(1) a] an(2) by auto
  qed
  have an: "a < n" using a by (simp add: A_def active_def)
  have "remaining id (stf, finf) < remaining id (st, fin)"
    unfolding remaining_def fst_conv snd_conv id_apply
    apply (rule sum_strict_mono_ex1)
      apply simp
    using term_le apply simp
    using term_less an by blast
  then have "remaining id (report_run_phase X) < remaining id X" unfolding R by (simp add: X)
  then show "inv_bulldoze id inv_rows (report_run_phase X) \<and> remaining id (report_run_phase X) < remaining id X" using inv by simp
  assume v: "v < n" and nf': "\<not> snd (report_run_phase X) v"
  then have nf: "\<not> finf v" by (simp add: R)
  have "min_len id X < length (settled_order stf v)"
  proof (cases "A v")
    case True
    then have "settled_order stf v = settled_order st v @ [next_target st v]" using JF(4)[OF v True] nf by blast
    moreover have "length (settled_order st v) = min_len id X" using True by (simp add: A_def active_def X)
    ultimately show ?thesis by simp
  next
    case False
    have sr: "same_row st' stf v" "finf v = fin v" using JF(3)[OF False] by auto
    then have len: "length (settled_order stf v) = length (settled_order st v)" using RF(1) by (simp add: same_row_def)
    have fv: "\<not> fin v" using sr(2) nf by simp
    have fin_set: "finite {length (settled_order st v) | v. v < n \<and> \<not> fin v}" by simp
    have "min_len id X \<le> length (settled_order st v)" unfolding min_len_def X fst_conv snd_conv id_apply using v fv by (intro Min_le[OF fin_set]) auto
    moreover have "length (settled_order st v) \<noteq> min_len id X" using False v fv by (auto simp: A_def active_def X)
    ultimately show ?thesis using len by simp
  qed
  then show "min_len id X < length (settled_order (fst (report_run_phase X)) v)" by (simp add: R)
qed


subsection \<open>The whole algorithm\<close>

text \<open>Initialization as in PR\&R, then the two phases alternate until every source is
  finished. Stated for any step and Report-and-Run phase meeting their specifications.\<close>
definition bulldoze_round :: "((nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<times> bulldoze_result)
    \<Rightarrow> ('s \<times> (nat \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)" where
  "bulldoze_round step rr X = (let Y = bulldoze_phase step X in if \<forall>s<n. snd Y s then Y else rr Y)"

definition bulldoze_run :: "((nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's \<times> bulldoze_result)
    \<Rightarrow> ('s \<times> (nat \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)) \<Rightarrow> 's \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)" where
  "bulldoze_run step rr S = while (\<lambda>X. \<exists>s<n. \<not> snd X s) (bulldoze_round step rr) (S, \<lambda>_. False)"

definition rr_spec :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<times> (nat \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)) \<Rightarrow> bool" where
  "rr_spec proj I rr \<longleftrightarrow> (\<forall>X. inv_bulldoze proj I X \<longrightarrow> (\<exists>s<n. \<not> snd X s) \<longrightarrow>
     inv_bulldoze proj I (rr X) \<and> remaining proj (rr X) < remaining proj X)"

lemma report_run_spec: "rr_spec id inv_rows report_run_phase"
  using report_run_phase_correct(1) by (simp add: rr_spec_def)

lemma remaining_pos:
  assumes SP: "step_spec proj I step" and I: "inv_bulldoze proj I X" and U: "\<exists>s<n. \<not> snd X s"
  shows "0 < remaining proj X"
proof -
  obtain s where s: "s < n" "\<not> snd X s" using U by blast
  have "I (fst X)" using I by (simp add: inv_bulldoze_def)
  then have "length (settled_order (proj (fst X)) s) \<le> n" using length_settled_order_le(1)[OF step_specD(1)[OF SP _ s(1)] s(1)] by blast
  then have "0 < (if snd X s then 0 else Suc n - length (settled_order (proj (fst X)) s))" using s by simp
  then show ?thesis unfolding remaining_def using s
    by (metis (no_types, lifting) finite_lessThan lessThan_iff sum_pos2 zero_le)
qed

lemma bulldoze_round_correct:
  assumes SP: "step_spec proj I step" and RR: "rr_spec proj I rr" and I: "inv_bulldoze proj I X" and U: "\<exists>s<n. \<not> snd X s"
  shows "inv_bulldoze proj I (bulldoze_round step rr X) \<and> remaining proj (bulldoze_round step rr X) < remaining proj X"
proof -
  define Y where "Y = bulldoze_phase step X"
  note BP = bulldoze_phase_correct[OF SP I, folded Y_def]
  show ?thesis
  proof (cases "\<forall>s<n. snd Y s")
    case True
    then have r: "bulldoze_round step rr X = Y" by (simp add: bulldoze_round_def Y_def)
    have "remaining proj Y = 0" using True by (simp add: remaining_def)
    then show ?thesis using r BP remaining_pos[OF SP I U] by simp
  next
    case False
    have r: "bulldoze_round step rr X = rr Y" using False unfolding bulldoze_round_def Y_def[symmetric] Let_def by auto
    have "inv_bulldoze proj I (rr Y) \<and> remaining proj (rr Y) < remaining proj Y" using RR BP(1) False unfolding rr_spec_def by blast
    then show ?thesis using r BP(2) by auto
  qed
qed

lemma bulldoze_run_correct:
  assumes SP: "step_spec proj I step" and RR: "rr_spec proj I rr" and I: "I S"
  shows "I (fst (bulldoze_run step rr S))" "v < n \<Longrightarrow> unsettled (proj (fst (bulldoze_run step rr S))) v = {}"
proof -
  have "inv_bulldoze proj I (bulldoze_run step rr S) \<and> \<not> (\<exists>s<n. \<not> snd (bulldoze_run step rr S) s)"
    unfolding bulldoze_run_def
    by (rule while_rule[where P = "inv_bulldoze proj I" and r = "measure (remaining proj)"])
      (use I bulldoze_round_correct[OF SP RR] in \<open>auto simp: inv_bulldoze_def fin_sound_def\<close>)
  then show "I (fst (bulldoze_run step rr S))" "v < n \<Longrightarrow> unsettled (proj (fst (bulldoze_run step rr S))) v = {}"
    by (auto simp: inv_bulldoze_def fin_sound_def)
qed

text \<open>The number of rounds: the least number of vertices settled by an unfinished source
  grows in every round, so there are at most \<open>n\<close> rounds.\<close>
definition rr_progress :: "('s \<Rightarrow> 'w prr_state) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<times> (nat \<Rightarrow> bool) \<Rightarrow> 's \<times> (nat \<Rightarrow> bool)) \<Rightarrow> bool" where
  "rr_progress proj I rr \<longleftrightarrow> (\<forall>X v. inv_bulldoze proj I X \<longrightarrow> (\<exists>s<n. \<not> snd X s) \<longrightarrow> v < n \<longrightarrow> \<not> snd (rr X) v \<longrightarrow>
     min_len proj X < length (settled_order (proj (fst (rr X))) v))"

lemma report_run_progress: "rr_progress id inv_rows report_run_phase"
  using report_run_phase_correct(2) by (simp add: rr_progress_def)

lemma min_len_in:
  assumes "\<exists>s<n. \<not> snd X s"
  obtains v where "v < n" "\<not> snd X v" "min_len proj X = length (settled_order (proj (fst X)) v)"
proof -
  let ?U = "{length (settled_order (proj (fst X)) v) | v. v < n \<and> \<not> snd X v}"
  have "finite ?U" by simp
  moreover have "?U \<noteq> {}" using assms by auto
  ultimately have "Min ?U \<in> ?U" by (rule Min_in)
  then show ?thesis using that by (auto simp: min_len_def)
qed

lemma min_len_le:
  assumes "v < n" "\<not> snd X v"
  shows "min_len proj X \<le> length (settled_order (proj (fst X)) v)"
proof -
  have "finite {length (settled_order (proj (fst X)) v) | v. v < n \<and> \<not> snd X v}" by simp
  then show ?thesis unfolding min_len_def using assms by (intro Min_le) auto
qed

lemma min_len_le_n:
  assumes SP: "step_spec proj I step" and I: "inv_bulldoze proj I X" and U: "\<exists>s<n. \<not> snd X s"
  shows "min_len proj X \<le> n"
proof -
  obtain v where v: "v < n" "\<not> snd X v" "min_len proj X = length (settled_order (proj (fst X)) v)" by (rule min_len_in[OF U])
  have "I (fst X)" using I by (simp add: inv_bulldoze_def)
  then show ?thesis using length_settled_order_le(1)[OF step_specD(1)[OF SP _ v(1)] v(1)] v(3) by simp
qed

lemma bulldoze_round_progress:
  assumes SP: "step_spec proj I step" and RP: "rr_progress proj I rr" and I: "inv_bulldoze proj I X"
    and U: "\<exists>s<n. \<not> snd X s" and U': "\<exists>s<n. \<not> snd (bulldoze_round step rr X) s"
  shows "min_len proj X < min_len proj (bulldoze_round step rr X)"
proof -
  define Y where "Y = bulldoze_phase step X"
  note BP = bulldoze_phase_correct[OF SP I, folded Y_def]
  have UY: "\<exists>s<n. \<not> snd Y s"
  proof (rule ccontr)
    assume "\<not> (\<exists>s<n. \<not> snd Y s)"
    then have "bulldoze_round step rr X = Y" by (simp add: bulldoze_round_def Y_def)
    then show False using U' \<open>\<not> (\<exists>s<n. \<not> snd Y s)\<close> by simp
  qed
  have r: "bulldoze_round step rr X = rr Y" using UY unfolding bulldoze_round_def Y_def[symmetric] Let_def by auto
  obtain y where y: "y < n" "\<not> snd Y y" "min_len proj Y = length (settled_order (proj (fst Y)) y)" by (rule min_len_in[OF UY])
  have "min_len proj X \<le> min_len proj Y" using min_len_le[of y X proj] y BP(3,4) by (metis order_trans)
  moreover obtain z where z: "z < n" "\<not> snd (rr Y) z" "min_len proj (rr Y) = length (settled_order (proj (fst (rr Y))) z)"
    using U' r by (metis min_len_in)
  moreover have "min_len proj Y < length (settled_order (proj (fst (rr Y))) z)" using RP BP(1) UY z(1,2) unfolding rr_progress_def by blast
  ultimately show ?thesis using r by simp
qed

subsection \<open>Potentials for the running time\<close>

text \<open>A Bulldoze step for \<open>s\<close> scans the out-edges of \<open>s\<close>. A step that settles a vertex
  is paid by \<open>Phi_bull\<close>, which charges \<open>outdeg s\<close> for each vertex \<open>s\<close> may still settle;
  the pointer advances are paid by \<open>Phi_pointer\<close>, as in Initial Report.\<close>
definition Phi_bull :: "'w prr_state \<Rightarrow> nat" where
  "Phi_bull st = (\<Sum>s<n. (n - length (settled_order st s)) * out_degree s)"

lemma Phi_bull_same: "settled_order st' = settled_order st \<Longrightarrow> Phi_bull st' = Phi_bull st"
  by (simp add: Phi_bull_def)

lemma Phi_bull_le: "Phi_bull st \<le> n * m"
proof -
  have "Phi_bull st \<le> (\<Sum>s<n. n * out_degree s)" unfolding Phi_bull_def by (intro sum_mono) simp
  also have "\<dots> = n * m" by (simp add: sum_distrib_left[symmetric] sum_out_degree)
  finally show ?thesis .
qed

lemma Phi_bull_settle:
  assumes "v < n" "length (settled_order st v) < n"
  shows "Phi_bull (settle v x st) + out_degree v = Phi_bull st"
proof -
  have "(n - Suc (length (settled_order st v))) * out_degree v + out_degree v = (n - length (settled_order st v)) * out_degree v"
    using assms(2) by (metis Suc_diff_Suc mult_Suc add.commute)
  then show ?thesis
    unfolding Phi_bull_def settle_simps by (intro sum_lessThan_point_eq[OF assms(1)]) simp_all
qed

lemma advance_edge_simps:
  "settled_order (advance_edge e st) = settled_order st" "settled (advance_edge e st) = settled st"
  "distance (advance_edge e st) = distance st" "parent (advance_edge e st) = parent st" "first_hop (advance_edge e st) = first_hop st"
  "stack (advance_edge e st) = stack st" "stack_key (advance_edge e st) = stack_key st" "sources_via (advance_edge e st) = sources_via st"
  "queue (advance_edge e st) = queue st"
  "edge_pointer (advance_edge e st) = (edge_pointer st)(e := skip_settled st (fst (es!e)) (snd (es!e)) (edge_pointer st e))"
  by (simp_all add: advance_edge_def)

lemma advance_edge_inv:
  assumes P: "inv_edge_pointer st"
  shows "inv_edge_pointer (advance_edge e st)"
  unfolding inv_edge_pointer_def
proof (intro allI impI conjI)
  fix e' i assume e': "e' < m"
  have P0: "edge_pointer st e' \<le> length (settled_order st (snd (es!e')))"
    "\<And>i. i < edge_pointer st e' \<Longrightarrow> settled st (fst (es!e')) (settled_order st (snd (es!e')) ! i)"
    using P e' by (auto simp: inv_edge_pointer_def)
  note SK = skip_settled_props[where s="fst (es!e')", OF P0(1)]
  show "edge_pointer (advance_edge e st) e' \<le> length (settled_order (advance_edge e st) (snd (es!e')))"
    using SK(2) P0(1) by (cases "e' = e") (simp_all add: advance_edge_simps)
  show "settled (advance_edge e st) (fst (es!e')) (settled_order (advance_edge e st) (snd (es!e')) ! i)"
    if "i < edge_pointer (advance_edge e st) e'" for i
    using that P0(2) SK(3) by (cases "e' = e"; cases "i < edge_pointer st e'") (auto simp: advance_edge_simps not_less)
qed

lemma advance_edge_Phi:
  assumes P: "inv_edge_pointer st" and e: "e < m" and lenu: "length (settled_order st (snd (es!e))) \<le> n"
  defines "p0 \<equiv> edge_pointer st e" and "p \<equiv> skip_settled st (fst (es!e)) (snd (es!e)) (edge_pointer st e)"
  shows "Phi_pointer (advance_edge e st) + (p - p0) = Phi_pointer st"
    "Phi_scan (advance_edge e st) = Phi_scan st" "Phi_settle (advance_edge e st) = Phi_settle st"
    "Phi_stack (advance_edge e st) = Phi_stack st" "Phi_bull (advance_edge e st) = Phi_bull st"
    "p0 \<le> p" "p \<le> length (settled_order st (snd (es!e)))"
proof -
  have P0: "p0 \<le> length (settled_order st (snd (es!e)))" using P e by (auto simp: inv_edge_pointer_def p0_def)
  note SK = skip_settled_props[OF P0, of "fst (es!e)", folded p0_def p_def]
  show "p0 \<le> p" "p \<le> length (settled_order st (snd (es!e)))" using SK(1,2) by (simp_all add: p_def p0_def)
  show "Phi_pointer (advance_edge e st) + (p - p0) = Phi_pointer st"
    unfolding Phi_pointer_def advance_edge_simps
    by (rule sum_lessThan_point_eq[OF e]) (use SK(1,2) lenu in \<open>auto simp: p_def p0_def\<close>)
  show "Phi_scan (advance_edge e st) = Phi_scan st"
    by (simp add: Phi_scan_def available_def advance_edge_simps cong: if_cong)
  show "Phi_settle (advance_edge e st) = Phi_settle st" "Phi_stack (advance_edge e st) = Phi_stack st"
    "Phi_bull (advance_edge e st) = Phi_bull st"
    by (simp_all add: Phi_settle_def Phi_stack_def Phi_bull_def advance_edge_simps)
qed

text \<open>Initial Report for an edge of a source in \<open>A\<close>.\<close>
lemma initial_report_on_Phi:
  assumes I: "inv_report_on A j st" and j: "j < m"
  shows "Phi_pointer (initial_report_edge j st) + (edge_pointer (initial_report_edge j st) j - edge_pointer st j) = Phi_pointer st"
    "Phi_scan (initial_report_edge j st) \<le> Phi_scan st"
    "Phi_stack (initial_report_edge j st) \<le> Suc (Phi_stack st)"
    "Phi_settle (initial_report_edge j st) = Phi_settle st"
    "Phi_bull (initial_report_edge j st) = Phi_bull st"
    "edge_pointer (initial_report_edge j st) j \<le> n"
proof -
  note D = inv_report_on_D[OF I]
  have sn: "fst (es!j) < n" and un: "snd (es!j) < n" using es_nth_V[OF j] by auto
  have "inv_stack st (fst (es!j))" "inv_edge_pointer st" "length (settled_order st (snd (es!j))) \<le> n"
    using D(4)[OF sn] D(6) length_settled_order_n[OF D(1)[OF un] un] by simp_all
  note PH = initial_report_edge_Phi'[OF this j]
  have pp: "edge_pointer (initial_report_edge j st) j = skip_settled st (fst (es!j)) (snd (es!j)) (edge_pointer st j)"
    by (simp add: initial_report_edge_def Let_def offer_def split: option.splits)
  show "Phi_pointer (initial_report_edge j st) + (edge_pointer (initial_report_edge j st) j - edge_pointer st j) = Phi_pointer st"
    "Phi_scan (initial_report_edge j st) \<le> Phi_scan st"
    "Phi_stack (initial_report_edge j st) \<le> Suc (Phi_stack st)"
    "Phi_settle (initial_report_edge j st) = Phi_settle st"
    "edge_pointer (initial_report_edge j st) j \<le> n"
    using PH unfolding pp by simp_all
  show "Phi_bull (initial_report_edge j st) = Phi_bull st"
    by (rule Phi_bull_same) (simp add: initial_report_edge_def Let_def offer_def split: option.splits)
qed

text \<open>When every source is finished, the rows hold the result.\<close>
lemma rows_final:
  assumes I: "inv_rows st" and un: "unsettled st v = {}" and v: "v < n"
  shows "set (settled_order st v) = reachable_set v" "distance st v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent st v z = tree_parent v z"
proof -
  have L: "inv_settled_order (length (settled_order st v)) st v" and DS: "inv_distance st v"
    using I v inv_row_D by (auto simp: inv_rows_def)
  have sub: "set (settled_order st v) \<subseteq> reachable_set v" using L by (simp add: inv_settled_order_def)
  show eq: "set (settled_order st v) = reachable_set v" using inv_settled_order_full_iff[OF L] un by simp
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

definition prr_bulldoze :: "'w prr_state" where
  "prr_bulldoze = fst (bulldoze_run bulldoze_step report_run_phase (fold init_source [0..<n] initial_state))"

text \<open>The Bulldoze variation computes the distance pairs and the selected shortest-path
  tree, for every weight type.\<close>
theorem prr_bulldoze_correct:
  assumes v: "v < n"
  shows "set (settled_order prr_bulldoze v) = reachable_set v" "distance prr_bulldoze v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent prr_bulldoze v z = tree_parent v z"
proof -
  note R = bulldoze_run_correct[OF bulldoze_step_spec report_run_spec inv_round_rows[OF init_inv order.refl], folded prr_bulldoze_def]
  have un: "unsettled prr_bulldoze v = {}" using R(2) v by simp
  show "set (settled_order prr_bulldoze v) = reachable_set v" "distance prr_bulldoze v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent prr_bulldoze v z = tree_parent v z"
    using rows_final[OF R(1) un v] by simp_all
qed

end

end
