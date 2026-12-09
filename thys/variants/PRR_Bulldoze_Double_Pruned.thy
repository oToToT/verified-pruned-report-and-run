section \<open>The Bulldoze and Double-Pruned Variations Combined\<close>
theory PRR_Bulldoze_Double_Pruned
  imports PRR_Double_Pruned
begin

text \<open>
  Bull+DP (end of Section 6.3 of the paper): the phases of the Bulldoze variation, with
  the deferred relaxations of the Double-Pruned variation. In the Bulldoze Phase, every
  Found candidate of an out-edge gets the guarded relaxation of \<open>Try\<close>, with the cache
  update but without \<open>Offer\<close>, before the candidates are compared. The Report-and-Run
  Phase uses the Double-Pruned Report restricted to \<open>A\<close>.

  Leaving out \<open>Offer\<close> is sound because the Bulldoze Phase runs between Reports, when the
  queue is empty: the relaxations may leave stack keys above the tentative distances,
  which the invariants allow, but they cannot break the agreement between queued
  sources and their stack tops that Additional Report relies on.
\<close>

context prr_algo
begin

subsection \<open>The guarded relaxation of the Bulldoze Phase\<close>

text \<open>For a Found out-edge \<open>e = (s,u)\<close> with candidate \<open>v\<close>: relax the edge \<open>(x,v)\<close> that
  \<open>u\<close> reports (\<open>x = s\<close> if \<open>v = u\<close>, otherwise \<open>P[u,v]\<close>) if \<open>x\<close> is settled from \<open>s\<close> and
  the cache of \<open>e\<close> does not already record it.\<close>
definition guarded_relax_dp :: "nat \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "guarded_relax_dp s e X = (case X of (st, a) \<Rightarrow> if \<not> edge_found st e then X else
     (let u = snd (es!e); v = edge_candidate st e; x = (if v = u then s else parent st u v) in
      if settled st s x \<and> cache a e \<noteq> Some (x, v) then (relax s x v st, a\<lparr>cache := (cache a)(e := Some (x, v))\<rparr>) else X))"

lemma guarded_relax_cases:
  obtains (skip) "guarded_relax_dp s e X = X"
  | (relax) x v where "guarded_relax_dp s e X = (relax s x v (fst X), (snd X)\<lparr>cache := (cache (snd X))(e := Some (x, v))\<rparr>)"
      "edge_found (fst X) e" "v = edge_candidate (fst X) e" "x = (if v = snd (es!e) then s else parent (fst X) (snd (es!e)) v)"
      "settled (fst X) s x" "cache (snd X) e \<noteq> Some (x, v)"
proof -
  obtain st a where X: "X = (st, a)" by (cases X)
  define v0 where "v0 = edge_candidate st e"
  define x0 where "x0 = (if v0 = snd (es!e) then s else parent st (snd (es!e)) v0)"
  show thesis
  proof (cases "edge_found st e \<and> settled st s x0 \<and> cache a e \<noteq> Some (x0, v0)")
    case True
    have "guarded_relax_dp s e X = (relax s x0 v0 (fst X), (snd X)\<lparr>cache := (cache (snd X))(e := Some (x0, v0))\<rparr>)"
      unfolding guarded_relax_dp_def X Let_def prod.case v0_def[symmetric] x0_def[symmetric] using True by simp
    then show thesis by (rule that(2)[of x0 v0]) (use True in \<open>simp_all add: X v0_def x0_def\<close>)
  next
    case False
    then have "guarded_relax_dp s e X = X"
      unfolding guarded_relax_dp_def X Let_def prod.case v0_def[symmetric] x0_def[symmetric] by auto
    then show thesis by (rule that(1))
  qed
qed

lemma guarded_relax_frame:
  "settled (fst (guarded_relax_dp s e X)) = settled (fst X)" "settled_order (fst (guarded_relax_dp s e X)) = settled_order (fst X)"
  "edge_pointer (fst (guarded_relax_dp s e X)) = edge_pointer (fst X)" "stack (fst (guarded_relax_dp s e X)) = stack (fst X)"
  "stack_key (fst (guarded_relax_dp s e X)) = stack_key (fst X)" "queue (fst (guarded_relax_dp s e X)) = queue (fst X)"
  "sources_via (fst (guarded_relax_dp s e X)) = sources_via (fst X)" "stack_pred (snd (guarded_relax_dp s e X)) = stack_pred (snd X)"
  "\<And>v z. v \<noteq> s \<Longrightarrow> entry (fst (guarded_relax_dp s e X)) v z = entry (fst X) v z"
  by (cases rule: guarded_relax_cases[of s e X]; simp add: relax_frame relax_dp_other)+

text \<open>A relaxation with a cache update keeps the rows and the cache; the queue is
  empty, so there is nothing to restore.\<close>
lemma relax_cache_inv:
  assumes R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st, a) v" and C: "inv_cache (st, a)" and s: "s < n"
    and xs: "settled st s x" and nt: "\<not> settled st s t" and e: "(x, t) \<in> set es" and e': "e' < m" "fst (es!e') = s"
  shows relax_cache_rows: "\<And>v. v < n \<Longrightarrow> inv_row_dp (relax s x t st, a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>) v"
    and relax_cache_cache: "inv_cache (relax s x t st, a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>)"
proof -
  let ?Y = "(relax s x t st, a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>)"
  note RS = inv_row_dp_D[OF R[OF s], unfolded fst_conv snd_conv]
  have xL: "x \<in> set (settled_order st s)" using xs inv_settled_order_settled[OF RS(1)] by simp
  have Dx: "distance st s x = \<delta> s x" using RS(2) xL by (auto simp: inv_distance_dp_def)
  note RE = relax_dp_entry[OF nt, where x=x]
  have "inv_row_dp ?Y v" if v: "v < n" for v
    proof (cases "v = s")
      case False
      have "entry (relax s x t st) v z = entry st v z" for z using relax_dp_other[of z t v s x st] False by auto
      then have eqs: "distance (relax s x t st) v = distance st v" "parent (relax s x t st) v = parent st v" "first_hop (relax s x t st) v = first_hop st v"
        by (auto simp: fun_eq_iff)
      have "inv_row_dp ?Y v \<longleftrightarrow> inv_row_dp (st, a) v"
        unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def fst_conv snd_conv relax_frame eqs
        by simp
      then show ?thesis using R[OF v] by simp
    next
      case [simp]: True
      have SO: "inv_settled_order (length (settled_order (relax s x t st) s)) (relax s x t st) s"
        using RS(1) by (simp add: inv_settled_order_def relax_frame)
      have DSr: "inv_distance_dp (relax s x t st) s" using relax_inv_distance_dp[OF RS(2) RS(1) xL e RS(5)] .
      have HS: "inv_stack_dp ?Y s"
      proof -
        have keep: "\<And>z. z \<noteq> t \<Longrightarrow> distance (relax s x t st) s z = distance st s z \<and> parent (relax s x t st) s z = parent st s z"
          using relax_dp_other[of _ t s s x st] by auto
        have H: "\<forall>z\<in>set (stack st s). z < n \<and> (\<not> settled st s z \<longrightarrow> distance st s z \<noteq> None
            \<and> (the (distance st s z), parent st s z) \<le> (stack_key st s z, stack_pred a s z))"
          using RS(3) by (simp add: inv_stack_dp_def Let_def)
        have H': "\<forall>z\<in>set (stack st s). z < n \<and> (\<not> settled st s z \<longrightarrow> distance (relax s x t st) s z \<noteq> None
            \<and> (the (distance (relax s x t st) s z), parent (relax s x t st) s z) \<le> (stack_key st s z, stack_pred a s z))"
        proof
          fix z assume zin: "z \<in> set (stack st s)"
          show "z < n \<and> (\<not> settled st s z \<longrightarrow> distance (relax s x t st) s z \<noteq> None
            \<and> (the (distance (relax s x t st) s z), parent (relax s x t st) s z) \<le> (stack_key st s z, stack_pred a s z))"
          proof (cases "z = t")
            case True
            then have "z < n" "distance st s t \<noteq> None" "(the (distance st s t), parent st s t) \<le> (stack_key st s t, stack_pred a s t)"
              using H zin nt by auto
            then show ?thesis using RE(1) order_trans[OF RE(3)] True by blast
          next
            case False then show ?thesis using H zin keep by auto
          qed
        qed
        show ?thesis using RS(3) H' by (simp add: inv_stack_dp_def Let_def)
      qed
      show ?thesis using SO DSr HS RS(5) by (simp add: inv_row_dp_def relax_frame)
    qed
  then show "\<And>v. v < n \<Longrightarrow> inv_row_dp (relax s x t st, a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>) v"
    by simp
  have "inv_cache ?Y"
    unfolding inv_cache_def
  proof (intro allI impI)
    fix e'' y z assume e'': "e'' < m" and c: "cache (snd ?Y) e'' = Some (y, z)"
    show "let s' = fst (es!e''); st' = fst ?Y in y \<in> set (settled_order st' s') \<and> (y, z) \<in> set es
        \<and> (\<not> settled st' s' z \<longrightarrow> distance st' s' z \<noteq> None
             \<and> (the (distance st' s' z), parent st' s' z) \<le> (the (\<delta> s' y) \<oplus> edge_dist_pair y z, y))"
    proof (cases "e'' = e'")
      case True
      then have yz: "y = x" "z = t" using c by auto
      have new: "(the (distance (relax s x t st) s t), parent (relax s x t st) s t) \<le> (the (\<delta> s x) \<oplus> edge_dist_pair x t, x)"
        using RE(2) Dx by simp
      show ?thesis using yz True e'(2) new xL e RE(1) by (simp add: relax_frame)
    next
      case False
      then have c0: "cache a e'' = Some (y, z)" using c by simp
      have old: "y \<in> set (settled_order st (fst (es!e''))) \<and> (y, z) \<in> set es
        \<and> (\<not> settled st (fst (es!e'')) z \<longrightarrow> distance st (fst (es!e'')) z \<noteq> None
             \<and> (the (distance st (fst (es!e'')) z), parent st (fst (es!e'')) z) \<le> (the (\<delta> (fst (es!e'')) y) \<oplus> edge_dist_pair y z, y))"
        using C e'' c0 by (auto simp: inv_cache_def Let_def)
      show ?thesis
      proof (cases "fst (es!e'') = s \<and> z = t")
        case True
        then have st': "fst (es!e'') = s" "z = t" by auto
        have o: "y \<in> set (settled_order st s)" "(y, t) \<in> set es"
          "(the (distance st s t), parent st s t) \<le> (the (\<delta> s y) \<oplus> edge_dist_pair y t, y)" "distance st s t \<noteq> None"
          using old st' nt by auto
        have le: "(the (distance (relax s x t st) s t), parent (relax s x t st) s t) \<le> (the (\<delta> s y) \<oplus> edge_dist_pair y t, y)"
          using order_trans[OF RE(3)[OF o(4)] o(3)] .
        show ?thesis unfolding Let_def fst_conv relax_frame st' using o(1,2) le RE(1) by blast
      next
        case False
        then have "entry (relax s x t st) (fst (es!e'')) z = entry st (fst (es!e'')) z" using relax_dp_other by blast
        then show ?thesis using old by (simp add: relax_frame Let_def)
      qed
    qed
  qed
  then show "inv_cache (relax s x t st, a\<lparr>cache := (cache a)(e' := Some (x, t))\<rparr>)" by simp
qed

lemma inv_rows_dp_orders: "inv_rows_dp X \<Longrightarrow> inv_orders (fst X)"
  using inv_row_dp_D by (simp add: inv_rows_dp_def inv_orders_def)

text \<open>The state after advancing the pointers: \<open>X\<close> with \<open>advanced s\<close>; the relaxations
  keep its settled sets and pointers, so the candidates are those of the advanced state.\<close>
definition advanced_dp :: "nat \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state" where
  "advanced_dp s X = (advanced s (fst X), snd X)"

lemma advanced_dp_inv:
  assumes I: "inv_rows_dp X"
  shows "inv_rows_dp (advanced_dp s X)"
proof -
  have row: "inv_row_dp (advanced_dp s X) v \<longleftrightarrow> inv_row_dp X v" for v
    unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def advanced_dp_def fst_conv snd_conv
    by (simp add: advanced_simps)
  have C: "inv_cache (advanced_dp s X) \<longleftrightarrow> inv_cache X"
    unfolding inv_cache_def Let_def advanced_dp_def fst_conv snd_conv by (simp add: advanced_simps)
  show ?thesis using I row C advanced_edge_pointer[of "fst X" s]
    by (simp add: inv_rows_dp_def advanced_dp_def advanced_simps inv_sources_via_def inv_outside_def)
qed

text \<open>A state reached from the advanced state by relaxations along out-edges of \<open>s\<close>.\<close>
definition relaxed_from :: "nat \<Rightarrow> 'w prr_state \<Rightarrow> 'w dp_state \<Rightarrow> bool" where
  "relaxed_from s st X \<longleftrightarrow> settled (fst X) = settled (advanced s st) \<and> settled_order (fst X) = settled_order (advanced s st)
     \<and> edge_pointer (fst X) = edge_pointer (advanced s st) \<and> stack (fst X) = stack (advanced s st)
     \<and> sources_via (fst X) = sources_via (advanced s st)"

lemma relaxed_from_guarded: "relaxed_from s st X \<Longrightarrow> relaxed_from s st (guarded_relax_dp s e X)"
  by (simp add: relaxed_from_def guarded_relax_frame)

lemma relaxed_from_found: "relaxed_from s st X \<Longrightarrow> edge_found (fst X) = edge_found (advanced s st)"
  "relaxed_from s st X \<Longrightarrow> edge_candidate (fst X) = edge_candidate (advanced s st)"
  "relaxed_from s st X \<Longrightarrow> edge_blocked fin (fst X) = edge_blocked fin (advanced s st)"
  by (simp_all add: relaxed_from_def fun_eq_iff edge_found_def edge_candidate_def edge_blocked_def)

lemma guarded_relax_inv:
  assumes I: "inv_rows_dp X" and O0: "inv_orders st" and RF: "relaxed_from s st X" and s: "s < n"
    and e: "e \<in> set (out_edges s)"
  shows "inv_rows_dp (guarded_relax_dp s e X)"
proof (cases rule: guarded_relax_cases[of s e X])
  case skip then show ?thesis using I by simp
next
  case (relax x v)
  obtain st1 a where X: "X = (st1, a)" by (cases X)
  have em: "e < m" "fst (es!e) = s" using e by (auto simp: out_edges_iff)
  define u where "u = snd (es!e)"
  have fa: "edge_found (advanced s st) e" "edge_candidate (advanced s st) e = v"
    using relax(2,3) relaxed_from_found[OF RF] by simp_all
  note FC = found_candidate[OF O0 s e fa(1)]
  have vu: "v \<in> unsettled st s" "v \<in> set (settled_order st u)" using FC fa(2) by (simp_all add: u_def)
  have nt: "\<not> settled st1 s v" using vu(1) RF by (simp add: unsettled'_def relaxed_from_def advanced_simps X)
  have xv: "(x, v) \<in> set es"
  proof (cases "v = u")
    case True
    then have "x = s" using relax(4) by (simp add: u_def)
    have "es!e \<in> set es" using es_nth_E[OF em(1)] .
    then show ?thesis using True \<open>x = s\<close> em(2) by (simp add: u_def) (metis prod.collapse)
  next
    case False
    have un: "u < n" using es_nth_V[OF em(1)] by (simp add: u_def)
    have RU: "inv_row_dp X u" using I un by (simp add: inv_rows_dp_def)
    have vL: "v \<in> set (settled_order (fst X) u)" using vu(2) RF by (simp add: relaxed_from_def advanced_simps)
    have "(parent (fst X) u v, v) \<in> set es" by (rule deliver_edge[OF RU _ False un]) (use vL in simp)
    then show ?thesis using relax(4) False by (simp add: u_def)
  qed
  have II: "\<And>w. w < n \<Longrightarrow> inv_row_dp (st1, a) w" "inv_cache (st1, a)" using I by (auto simp: inv_rows_dp_def X)
  note RC = relax_cache_inv[OF II s relax(5)[unfolded X fst_conv] nt xv em]
  have res: "guarded_relax_dp s e X = (relax s x v st1, a\<lparr>cache := (cache a)(e := Some (x, v))\<rparr>)" using relax(1) by (simp add: X)
  show ?thesis using RC I unfolding res inv_rows_dp_def
    by (simp add: X inv_sources_via_def inv_edge_pointer_def inv_outside_def)
qed

text \<open>Once the entry of the target is exact, further relaxations keep it.\<close>
lemma relax_keeps_exact:
  assumes R: "inv_row_dp (st, a) s" and t: "t \<notin> set (settled_order st s)"
    and ex: "distance st s t = Some (the (\<delta> s t))" "parent st s t = tree_parent s t"
    and R': "inv_row_dp (relax s x z st, a') s"
  shows "distance (relax s x z st) s t = Some (the (\<delta> s t)) \<and> parent (relax s x z st) s t = tree_parent s t"
proof (cases "z = t")
  case False then show ?thesis using ex relax_dp_other[of t z s s x st] by simp
next
  case True
  have nt: "\<not> settled st s t" using t inv_settled_order_settled[OF inv_row_dp_D(1)[OF R, unfolded fst_conv]] by simp
  note RE = relax_dp_entry[OF nt, where x=x]
  have le: "(the (distance (relax s x t st) s t), parent (relax s x t st) s t) \<le> (the (\<delta> s t), tree_parent s t)"
    using RE(3) ex by simp
  note R'D = inv_row_dp_D[OF R'[unfolded True], unfolded fst_conv]
  have tL: "t \<notin> set (settled_order (relax s x t st) s)" using t by (simp add: relax_frame)
  have ge: "(the (\<delta> s t), tree_parent s t) \<le> (the (distance (relax s x t st) s t), parent (relax s x t st) s t)"
    using distance_dp_lower(2)[OF R'D(1) R'D(2) tL RE(1)] True by simp
  show ?thesis using antisym[OF le ge] RE(1) True by auto
qed

lemma inv_cache_D:
  assumes "inv_cache X" "e < m" "cache (snd X) e = Some (x, t)" "fst (es!e) = s" "\<not> settled (fst X) s t"
  shows "distance (fst X) s t \<noteq> None"
    "(the (distance (fst X) s t), parent (fst X) s t) \<le> (the (\<delta> s x) \<oplus> edge_dist_pair x t, x)"
  using assms by (auto simp: inv_cache_def Let_def)

lemma relaxed_from_D:
  assumes "relaxed_from s st Y"
  shows "settled (fst Y) = settled st" "settled_order (fst Y) = settled_order st"
    "unsettled (fst Y) = unsettled st" "next_target (fst Y) = next_target st"
  using assms by (simp_all add: relaxed_from_def advanced_simps fun_eq_iff unsettled'_def next_target'_def)

lemma fold_guarded_relax_inv:
  assumes "inv_rows_dp Y" "inv_orders st" "relaxed_from s st Y" "s < n" "set l \<subseteq> set (out_edges s)"
  shows "inv_rows_dp (fold (guarded_relax_dp s) l Y) \<and> relaxed_from s st (fold (guarded_relax_dp s) l Y)"
  using assms
proof (induction l arbitrary: Y)
  case Nil then show ?case by simp
next
  case (Cons e l)
  have "inv_rows_dp (guarded_relax_dp s e Y)" by (rule guarded_relax_inv[OF Cons.prems(1-4)]) (use Cons.prems(5) in simp)
  moreover have "relaxed_from s st (guarded_relax_dp s e Y)" by (rule relaxed_from_guarded[OF Cons.prems(3)])
  ultimately show ?case using Cons.IH Cons.prems(2,4,5) by simp
qed

subsection \<open>The target gets its exact entry\<close>

definition exact_at :: "nat \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> bool" where
  "exact_at s t Y \<longleftrightarrow> distance (fst Y) s t = Some (the (\<delta> s t)) \<and> parent (fst Y) s t = tree_parent s t"

lemma guarded_relax_exact:
  assumes I: "inv_rows_dp Y" "inv_orders st" "relaxed_from s st Y" "s < n" "e \<in> set (out_edges s)"
    and t: "t \<notin> set (settled_order (fst Y) s)" and ex: "exact_at s t Y"
  shows "exact_at s t (guarded_relax_dp s e Y)"
proof (cases rule: guarded_relax_cases[of s e Y])
  case skip then show ?thesis using ex by simp
next
  case (relax x v)
  obtain st1 a where Y: "Y = (st1, a)" by (cases Y)
  have I': "inv_rows_dp (guarded_relax_dp s e Y)" by (rule guarded_relax_inv[OF I])
  have R: "inv_row_dp (st1, a) s" using I(1) I(4) by (simp add: inv_rows_dp_def Y)
  have R': "inv_row_dp (relax s x v st1, a\<lparr>cache := (cache a)(e := Some (x, v))\<rparr>) s"
    using I' relax(1) I(4) by (simp add: inv_rows_dp_def Y)
  have "distance (relax s x v st1) s t = Some (the (\<delta> s t)) \<and> parent (relax s x v st1) s t = tree_parent s t"
    by (rule relax_keeps_exact[OF R _ _ _ R']) (use t ex in \<open>simp_all add: Y exact_at_def\<close>)
  then show ?thesis using relax(1) by (simp add: exact_at_def Y)
qed

text \<open>The guarded relaxation of the edge to the first vertex \<open>u\<close> of the selected path to
  the target \<open>t\<close>: the predecessor that \<open>u\<close> reports is the selected parent of \<open>t\<close>, so
  the relaxation, or the one recorded in the cache, gives the exact entry.\<close>
lemma guarded_relax_target:
  assumes I: "inv_rows_dp Y" and s: "s < n" and ne: "unsettled (fst Y) s \<noteq> {}" and t: "t = next_target (fst Y) s"
    and e: "e \<in> set (out_edges s)" "snd (es!e) = tree_first_hop s t" "edge_found (fst Y) e" "edge_candidate (fst Y) e = t"
  shows "exact_at s t (guarded_relax_dp s e Y)"
proof -
  obtain st1 a where Y: "Y = (st1, a)" by (cases Y)
  define u where "u = snd (es!e)"
  have u: "u = tree_first_hop s t" using e(2) by (simp add: u_def)
  have em: "e < m" "fst (es!e) = s" using e(1) by (auto simp: out_edges_iff)
  have un: "u < n" using es_nth_V[OF em(1)] by (simp add: u_def)
  have R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st1, a) v" "inv_cache (st1, a)" using I by (auto simp: inv_rows_dp_def Y)
  note RS = inv_row_dp_D[OF R(1)[OF s], unfolded fst_conv]
  have ne1: "unsettled st1 s \<noteq> {}" and t1: "t = next_target st1 s" using ne t by (simp_all add: Y)
  have tu: "t \<in> unsettled st1 s" using next_target_props(1)[OF ne1] t1 by simp
  have tL: "t \<notin> set (settled_order st1 s)" "reachable s t" using tu inv_settled_order_unsettled[OF RS(1)] by auto
  have ts: "t \<noteq> s" using tL RS(5) by auto
  have nt: "\<not> settled st1 s t" using tL(1) inv_settled_order_settled[OF RS(1)] by simp
  note TP = target_parent_settled[OF RS(1) ne1 t1 ts]
  define x where "x = (if t = u then s else parent st1 u t)"
  have x: "x = tree_parent s t"
  proof (cases "t = u")
    case True
    then have "tree_first_hop s t = t" using u by simp
    then have "tree_parent s t = s" using tree_first_hop_props(2)[OF tL(2) ts] by simp
    then show ?thesis using True by (simp add: x_def)
  next
    case False
    have "settled_order st1 u ! edge_pointer st1 e \<in> set (settled_order st1 u)" using e(3) by (simp add: edge_found_def Y u_def)
    then have tLu: "t \<in> set (settled_order st1 u)" using e(4) by (simp add: edge_candidate_def Y u_def)
    have "parent st1 u t = tree_parent u t" using inv_row_dp_D(2)[OF R(1)[OF un]] tLu False by (auto simp: inv_distance_dp_def)
    moreover have "tree_parent u t = tree_parent s t" using pruning_key(1)[OF tL(2) ts u] False by simp
    ultimately show ?thesis using False by (simp add: x_def)
  qed
  have xL: "x \<in> set (settled_order st1 s)" using TP(1) x by simp
  have xs: "settled st1 s x" using xL inv_settled_order_settled[OF RS(1)] by simp
  have xe: "(x, t) \<in> set es" using TP(2) x by simp
  have Dx: "distance st1 s x = \<delta> s x" using RS(2) xL by (auto simp: inv_distance_dp_def)
  have kt: "(the (\<delta> s x) \<oplus> edge_dist_pair x t, x) = (the (\<delta> s t), tree_parent s t)" using TP(3) x by simp
  define Z where "Z = guarded_relax_dp s e Y"
  have res: "Z = (if cache a e = Some (x, t) then Y else (relax s x t st1, a\<lparr>cache := (cache a)(e := Some (x, t))\<rparr>))"
    unfolding Z_def guarded_relax_dp_def Y prod.case Let_def e(4)[unfolded Y fst_conv] u_def[symmetric] x_def[symmetric]
    using e(3) xs by (simp add: Y)
  have up: "inv_row_dp Z s \<and> settled_order (fst Z) s = settled_order st1 s \<and> distance (fst Z) s t \<noteq> None
      \<and> (the (distance (fst Z) s t), parent (fst Z) s t) \<le> (the (\<delta> s t), tree_parent s t)"
  proof (cases "cache a e = Some (x, t)")
    case True
    note CD = inv_cache_D[OF R(2) em(1) _ em(2), of x t, unfolded fst_conv snd_conv]
    show ?thesis using CD True nt R(1)[OF s] kt res by (simp add: Y)
  next
    case False
    then have Zr: "Z = (relax s x t st1, a\<lparr>cache := (cache a)(e := Some (x, t))\<rparr>)" using res by simp
    have "inv_row_dp Z s" using relax_cache_rows[OF R(1) R(2) s xs nt xe em(1) em(2) s] Zr by simp
    then show ?thesis using relax_dp_entry(1,2)[OF nt, where x=x] Dx kt Zr by (simp add: relax_frame)
  qed
  note RZ = inv_row_dp_D[OF up[THEN conjunct1]]
  have tZ: "t \<notin> set (settled_order (fst Z) s)" using tL(1) up by simp
  have ge: "(the (\<delta> s t), tree_parent s t) \<le> (the (distance (fst Z) s t), parent (fst Z) s t)"
    using distance_dp_lower(2)[OF RZ(1,2) tZ] up by simp
  have "(the (distance (fst Z) s t), parent (fst Z) s t) = (the (\<delta> s t), tree_parent s t)"
    using antisym[OF up[THEN conjunct2, THEN conjunct2, THEN conjunct2] ge] .
  then show ?thesis using up by (auto simp: exact_at_def Z_def)
qed

lemma fold_guarded_relax_exact:
  assumes I: "inv_rows_dp Y" and O: "inv_orders st" and RF: "relaxed_from s st Y" and s: "s < n"
    and l: "set l \<subseteq> set (out_edges s)" and ne: "unsettled st s \<noteq> {}" and t: "t = next_target st s"
    and e: "e \<in> set (out_edges s)" "snd (es!e) = tree_first_hop s t" "edge_found (advanced s st) e" "edge_candidate (advanced s st) e = t"
    and E: "e \<in> set l \<or> exact_at s t Y"
  shows "exact_at s t (fold (guarded_relax_dp s) l Y)"
  using I RF l E
proof (induction l arbitrary: Y)
  case Nil then show ?case by simp
next
  case (Cons e' l)
  define Y' where "Y' = guarded_relax_dp s e' Y"
  have e'o: "e' \<in> set (out_edges s)" using Cons.prems(3) by simp
  have I': "inv_rows_dp Y'" unfolding Y'_def by (rule guarded_relax_inv[OF Cons.prems(1) O Cons.prems(2) s e'o])
  have RF': "relaxed_from s st Y'" unfolding Y'_def by (rule relaxed_from_guarded[OF Cons.prems(2)])
  note RD = relaxed_from_D[OF Cons.prems(2)]
  have tL: "t \<notin> set (settled_order (fst Y) s)"
  proof -
    have "\<not> settled st s t" using next_target_props(1)[OF ne] t by (simp add: unsettled'_def)
    moreover have "inv_settled_order (length (settled_order (fst Y) s)) (fst Y) s"
      using Cons.prems(1) s inv_row_dp_D(1) by (auto simp: inv_rows_dp_def)
    ultimately show ?thesis using inv_settled_order_settled RD(1) by metis
  qed
  have "e \<in> set l \<or> exact_at s t Y'"
  proof (cases "e' = e")
    case True
    have "exact_at s t Y'" unfolding Y'_def True
      by (rule guarded_relax_target[OF Cons.prems(1) s _ _ e(1,2)]) (use ne t e(3,4) RD relaxed_from_found[OF Cons.prems(2)] in simp_all)
    then show ?thesis ..
  next
    case False
    then have "e \<in> set l \<or> exact_at s t Y" using Cons.prems(4) by simp
    then show ?thesis using guarded_relax_exact[OF Cons.prems(1) O Cons.prems(2) s e'o tL] by (auto simp: Y'_def)
  qed
  then show ?case using Cons.IH[OF I' RF'] Cons.prems(3) by (simp add: Y'_def)
qed

subsection \<open>One Bulldoze step\<close>

text \<open>Advance the pointers, relax the Found candidates, then compare them, as in the
  Bulldoze variation; the chosen vertex is settled without relaxations.\<close>
definition bulldoze_step_dp :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w dp_state \<Rightarrow> 'w dp_state \<times> bulldoze_result" where
  "bulldoze_step_dp fin s X = (let X1 = fold (guarded_relax_dp s) (out_edges s) (advanced_dp s X); st1 = fst X1 in
     if \<exists>e\<in>set (out_edges s). edge_blocked fin st1 e then (X1, Blocked)
     else if bulldoze_candidates st1 s = {} then (X1, Finished)
     else ((settle_dp s (bulldoze_choice st1 s) st1, snd X1), Settled))"

lemma bulldoze_step_dp_correct:
  assumes I: "inv_rows_dp X" and F: "fin_sound fin (fst X)" and s: "s < n"
  defines "r \<equiv> bulldoze_step_dp fin s X"
  shows "inv_rows_dp (fst r) \<and> step_post fst s X (fst r) (snd r)"
proof -
  let ?st = "fst X"
  define X1 where "X1 = fold (guarded_relax_dp s) (out_edges s) (advanced_dp s X)"
  have O: "inv_orders ?st" using inv_rows_dp_orders[OF I] .
  have RF0: "relaxed_from s ?st (advanced_dp s X)" by (simp add: relaxed_from_def advanced_dp_def)
  have FG: "inv_rows_dp X1 \<and> relaxed_from s ?st X1"
    unfolding X1_def by (rule fold_guarded_relax_inv[OF advanced_dp_inv[OF I] O RF0 s]) simp
  note FX = relaxed_from_found[OF FG[THEN conjunct2]]
  note RD = relaxed_from_D[OF FG[THEN conjunct2]]
  have r: "r = (if \<exists>e\<in>set (out_edges s). edge_blocked fin (fst X1) e then (X1, Blocked)
     else if bulldoze_candidates (fst X1) s = {} then (X1, Finished)
     else ((settle_dp s (bulldoze_choice (fst X1) s) (fst X1), snd X1), Settled))"
    by (simp add: r_def bulldoze_step_dp_def X1_def Let_def)
  \<comment> \<open>without a NotFound edge, the target is a candidate with its exact entry\<close>
  have target: "next_target ?st s \<in> bulldoze_candidates (fst X1) s \<and> exact_at s (next_target ?st s) X1"
    if ne: "unsettled ?st s \<noteq> {}" and nb: "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin (fst X1) e)"
  proof -
    define t where "t = next_target ?st s"
    have nb': "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin (advanced s ?st) e)" using nb FX(3) by simp
    obtain e where e: "e \<in> set (out_edges s)" "snd (es!e) = tree_first_hop s t" "edge_found (advanced s ?st) e"
      "edge_candidate (advanced s ?st) e = t"
      using target_edge_found[OF O F s ne nb'] t_def by blast
    have ex: "exact_at s t X1" unfolding X1_def
      by (rule fold_guarded_relax_exact[OF advanced_dp_inv[OF I] O RF0 s _ ne t_def e]) (use e(1) in simp_all)
    have "t \<in> bulldoze_candidates (fst X1) s"
      unfolding bulldoze_candidates_def using e(1,3,4) FX(1,2) ex by (auto simp: exact_at_def)
    then show ?thesis using ex t_def by simp
  qed
  \<comment> \<open>then it is the chosen candidate\<close>
  have choice: "bulldoze_choice (fst X1) s = next_target ?st s"
    if ne: "unsettled ?st s \<noteq> {}" and nb: "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin (fst X1) e)"
  proof -
    define t where "t = next_target ?st s"
    note T = target[OF ne nb, folded t_def]
    have RS: "inv_row_dp X1 s" using FG s by (simp add: inv_rows_dp_def)
    let ?K = "(\<lambda>v. (the (distance (fst X1) s v), v)) ` bulldoze_candidates (fst X1) s"
    have kt: "(the (distance (fst X1) s t), t) = \<kappa> s t" using T by (simp add: exact_at_def kappa_def)
    have least: "(the (distance (fst X1) s t), t) \<le> k" if kK: "k \<in> ?K" for k
    proof -
      obtain c where c: "c \<in> bulldoze_candidates (fst X1) s" "k = (the (distance (fst X1) s c), c)" using kK by blast
      obtain e where e: "e \<in> set (out_edges s)" "edge_found (fst X1) e" "c = edge_candidate (fst X1) e"
        "distance (fst X1) s c \<noteq> None" using c(1) by (auto simp: bulldoze_candidates_def)
      have cu: "c \<in> unsettled ?st s" using found_candidate(1)[OF O s e(1)] e(2,3) FX(1,2) by simp
      have cL: "c \<notin> set (settled_order (fst X1) s)"
        using cu RD(1) inv_settled_order_settled[OF inv_row_dp_D(1)[OF RS]] by (simp add: unsettled'_def)
      have "the (\<delta> s c) \<le> the (distance (fst X1) s c)" using distance_dp_lower(3)[OF inv_row_dp_D(1,2)[OF RS] cL e(4)] .
      then have "\<kappa> s c \<le> k" using c(2) by (auto simp: kappa_def key_le_iff le_less)
      moreover have "\<kappa> s t \<le> \<kappa> s c" using next_target_props(2)[OF ne cu] t_def by simp
      ultimately show ?thesis using kt by simp
    qed
    have "Min ?K = (the (distance (fst X1) s t), t)"
    proof (rule Min_eqI)
      show "finite ?K" by simp
      show "(the (distance (fst X1) s t), t) \<in> ?K" using T by blast
    qed (use least in blast)
    then show ?thesis by (simp add: bulldoze_choice_def t_def)
  qed
  consider (blocked) "\<exists>e\<in>set (out_edges s). edge_blocked fin (fst X1) e"
    | (finished) "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin (fst X1) e)" "bulldoze_candidates (fst X1) s = {}"
    | (settled) "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked fin (fst X1) e)" "bulldoze_candidates (fst X1) s \<noteq> {}"
    by blast
  then have all: "inv_rows_dp (fst r) \<and> (snd r = Finished \<longrightarrow> unsettled ?st s = {})
    \<and> (snd r \<noteq> Settled \<longrightarrow> settled_order (fst (fst r)) = settled_order ?st \<and> settled (fst (fst r)) = settled ?st)
    \<and> (snd r = Settled \<longrightarrow> unsettled ?st s \<noteq> {} \<and> settled_order (fst (fst r)) = (settled_order ?st)(s := settled_order ?st s @ [next_target ?st s])
       \<and> settled (fst (fst r)) = update2 (settled ?st) s (next_target ?st s) True)"
  proof cases
    case blocked
    then show ?thesis using FG RD by (simp add: r)
  next
    case finished
    have "unsettled ?st s = {}" using target finished by blast
    then show ?thesis using FG RD finished by (simp add: r)
  next
    case settled
    obtain st1 a1 where X1: "X1 = (st1, a1)" by (cases X1)
    have ne: "unsettled ?st s \<noteq> {}"
    proof
      assume "unsettled ?st s = {}"
      then have "unsettled st1 s = {}" using RD(3) by (simp add: X1)
      moreover obtain c where "c \<in> bulldoze_candidates st1 s" using settled(2) by (auto simp: X1)
      then obtain e where "e \<in> set (out_edges s)" "edge_found st1 e" "c = edge_candidate st1 e"
        by (auto simp: bulldoze_candidates_def)
      then have "c \<in> unsettled ?st s" using found_candidate(1)[OF O s] FX(1,2) by (simp add: X1)
      ultimately show False using \<open>unsettled ?st s = {}\<close> by simp
    qed
    define t where "t = next_target ?st s"
    have ch: "bulldoze_choice st1 s = t" using choice[OF ne settled(1)] by (simp add: X1 t_def)
    have rr: "r = ((settle_dp s t st1, a1), Settled)" using settled ch by (simp add: r X1)
    have J: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st1, a1) v" "inv_cache (st1, a1)" "inv_sources_via st1" "inv_edge_pointer st1"
      "inv_outside st1" "queue st1 = []" using FG by (auto simp: inv_rows_dp_def X1)
    have ne1: "unsettled st1 s \<noteq> {}" and t1: "t = next_target st1 s" using ne RD(3,4) by (simp_all add: X1 t_def)
    have ex: "exact_at s t X1" using target[OF ne settled(1)] by (simp add: t_def)
    have Dt: "distance st1 s t = Some (the (\<delta> s t))" and Pt: "parent st1 s t = tree_parent s t"
      using ex by (simp_all add: exact_at_def X1)
    note SR = settle_dp_rows[OF J(1) J(2) J(3) J(4) J(5) s ne1 t1 Dt Pt]
    have "inv_rows_dp (settle_dp s t st1, a1)" using SR(1-5) J(6) by (simp add: inv_rows_dp_def settle_dp_simps)
    then show ?thesis using rr SR(6,7) RD(1,2) ne by (simp add: X1 t_def)
  qed
  then show ?thesis by (simp add: step_post_def)
qed

lemma inv_rows_dp_order: "inv_rows_dp X \<Longrightarrow> v < n \<Longrightarrow> inv_settled_order (length (settled_order (fst X) v)) (fst X) v"
  using inv_row_dp_D(1) by (auto simp: inv_rows_dp_def)

lemma bulldoze_step_dp_spec: "step_spec fst inv_rows_dp bulldoze_step_dp"
  using bulldoze_step_dp_correct inv_rows_dp_order by (simp add: step_spec_def)


subsection \<open>The Report-and-Run Phase\<close>

text \<open>As in the Bulldoze variation, with the Double-Pruned Report restricted to \<open>A\<close> and
  Run settling without relaxations.\<close>
definition run_active_dp :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w dp_state \<times> (nat \<Rightarrow> bool) \<Rightarrow> 'w dp_state \<times> (nat \<Rightarrow> bool)" where
  "run_active_dp A s X = (case X of ((st, a), fin) \<Rightarrow> if \<not> A s then X
     else if stack st s \<noteq> [] then ((settle_dp s (hd (stack st s)) st, a), fin) else ((st, a), fin(s := True)))"

definition report_run_phase_dp :: "'w dp_state \<times> (nat \<Rightarrow> bool) \<Rightarrow> 'w dp_state \<times> (nat \<Rightarrow> bool)" where
  "report_run_phase_dp X = (case X of (S, fin) \<Rightarrow> fold (run_active_dp (active fst X)) [0..<n] (report_dp_on (active fst X) S, fin))"

lemma settle_dp_row_other: "v' \<noteq> v \<Longrightarrow> same_row st (settle_dp v x st) v'"
  by (simp add: same_row_def settle_dp_simps)

text \<open>The invariant of Run after the sources \<open>0..<i\<close>: \<open>st\<close> is the state before
  Report, \<open>Y\<close> the state after it.\<close>
definition run_inv_bdp :: "(nat \<Rightarrow> bool) \<Rightarrow> 'w prr_state \<Rightarrow> 'w dp_state \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat
    \<Rightarrow> 'w dp_state \<times> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "run_inv_bdp A st Y fin i Z \<longleftrightarrow> inv_rows_dp (fst Z) \<and> fin_sound (snd Z) (fst (fst Z))
     \<and> (\<forall>v. (\<not> A v \<or> i \<le> v) \<longrightarrow> same_row (fst Y) (fst (fst Z)) v \<and> snd Z v = fin v)
     \<and> (\<forall>v<i. A v \<longrightarrow> snd Z v \<or> settled_order (fst (fst Z)) v = settled_order st v @ [next_target st v])"

lemma report_run_setup_dp:
  assumes I: "inv_bulldoze fst inv_rows_dp (S, fin)"
  defines "A \<equiv> active fst (S, fin)"
  defines "Y \<equiv> report_dp_on A S"
  shows "inv_report_dp_on A 0 S" "inv_report_dp_on A m Y" "queue (fst Y) = []" "inv_rows_dp Y" "fin_sound fin (fst Y)"
    "settled_order (fst Y) = settled_order (fst S)" "settled (fst Y) = settled (fst S)"
    "\<And>v. \<not> A v \<Longrightarrow> same_row (fst S) (fst Y) v"
proof -
  have IR: "inv_rows_dp S" "fin_sound fin (fst S)" using I by (auto simp: inv_bulldoze_def)
  have RS: "report_set A (fst S)" using report_set_active[of "(S, fin)" fst] IR(2) by (simp add: A_def)
  show I0: "inv_report_dp_on A 0 S" using inv_rows_report_dp_on[OF _ RS] IR(1) by simp
  note RC = report_dp_on_correct[OF I0, folded Y_def]
  note RF = report_dp_on_frame[OF I0, folded Y_def]
  note D = inv_report_dp_on_D[OF RC(1)]
  show "inv_report_dp_on A m Y" "queue (fst Y) = []" using RC by auto
  show "inv_rows_dp Y" using D(1,5-8) RC(2) by (simp add: inv_rows_dp_def)
  show "fin_sound fin (fst Y)" using fin_sound_same[OF IR(2) RF(2)] .
  show "settled_order (fst Y) = settled_order (fst S)" "settled (fst Y) = settled (fst S)" using RF(1,2) by auto
  show "\<And>v. \<not> A v \<Longrightarrow> same_row (fst S) (fst Y) v" using RF(1,2) RF(3) by (simp add: same_row_def)
qed

lemma run_inv_bdp_step:
  assumes I: "inv_bulldoze fst inv_rows_dp (S, fin)"
  defines "A \<equiv> active fst (S, fin)"
  defines "Y \<equiv> report_dp_on A S"
  assumes JZ: "run_inv_bdp A (fst S) Y fin i Z" and i: "i < n"
  shows "run_inv_bdp A (fst S) Y fin (Suc i) (run_active_dp A i Z)"
proof -
  let ?st = "fst S"
  have IR: "inv_rows_dp S" "fin_sound fin (fst S)" using I by (auto simp: inv_bulldoze_def)
  have RS: "report_set A ?st" using report_set_active[of "(S, fin)" fst] IR(2) by (simp add: A_def)
  have I0: "inv_report_dp_on A 0 S" using inv_rows_report_dp_on[OF _ RS] IR(1) by simp
  note RC = report_dp_on_correct[OF I0, folded Y_def]
  note RF = report_dp_on_frame[OF I0, folded Y_def]
  note END = report_dp_on_end[OF RC(1) RC(2)]
  obtain st a fin' where Z: "Z = ((st, a), fin')" by (metis prod.collapse)
  have J1: "inv_rows_dp (st, a)" "fin_sound fin' st"
    "\<And>v. \<not> A v \<or> i \<le> v \<Longrightarrow> same_row (fst Y) st v \<and> fin' v = fin v"
    "\<And>v. v < i \<Longrightarrow> A v \<Longrightarrow> fin' v \<or> settled_order st v = settled_order ?st v @ [next_target ?st v]"
    using JZ by (auto simp: run_inv_bdp_def Z)
  show ?thesis
  proof (cases "A i")
    case False
    then have "run_active_dp A i Z = Z" by (simp add: run_active_dp_def Z)
    then show ?thesis using JZ False by (auto simp: run_inv_bdp_def Z less_Suc_eq)
  next
    case True
    have row: "same_row (fst Y) st i" using J1(3)[of i] by auto
    have so: "settled_order st i = settled_order ?st i" "settled st i = settled ?st i" "stack st i = stack (fst Y) i"
      "distance st i = distance (fst Y) i" "parent st i = parent (fst Y) i"
      using row RF(1,2) by (auto simp: same_row_def)
    have tg: "next_target st i = next_target ?st i" "unsettled st i = unsettled ?st i"
      "next_target (fst Y) i = next_target ?st i" "unsettled (fst Y) i = unsettled ?st i"
      using so(2) RF(2) by (simp_all add: next_target'_def unsettled'_def)
    show ?thesis
    proof (cases "unsettled ?st i = {}")
      case True': True
      then have "stack st i = []" using END(2)[OF \<open>A i\<close>] so(3) tg by simp
      then have res: "run_active_dp A i Z = ((st, a), fin'(i := True))" using \<open>A i\<close> by (simp add: run_active_dp_def Z)
      have "fin_sound (fin'(i := True)) st" using J1(2) True' tg(2) by (auto simp: fin_sound_def)
      then show ?thesis using J1 res \<open>A i\<close> by (auto simp: run_inv_bdp_def less_Suc_eq)
    next
      case False
      define t where "t = next_target st i"
      have E: "stack st i \<noteq> []" "hd (stack st i) = t" "distance st i t = Some (the (\<delta> i t))" "parent st i t = tree_parent i t"
        using END(1)[OF \<open>A i\<close>] False so tg by (simp_all add: t_def)
      have res: "run_active_dp A i Z = ((settle_dp i t st, a), fin')" using \<open>A i\<close> E(1,2) by (simp add: run_active_dp_def Z)
      have ne: "unsettled st i \<noteq> {}" using False tg by simp
      have R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (st, a) v" "inv_cache (st, a)" "inv_sources_via st" "inv_edge_pointer st"
        "inv_outside st" "queue st = []" using J1(1) by (auto simp: inv_rows_dp_def)
      note SR = settle_dp_rows[OF R(1) R(2) R(3) R(4) R(5) i ne t_def E(3) E(4)]
      have I'': "inv_rows_dp (settle_dp i t st, a)" using SR(1-5) R(6) by (simp add: inv_rows_dp_def settle_dp_simps)
      have F'': "fin_sound fin' (settle_dp i t st)" by (rule fin_sound_mono[OF J1(2)]) (simp add: settle_dp_simps)
      have others: "same_row (fst Y) (settle_dp i t st) v \<and> fin' v = fin v" if "\<not> A v \<or> Suc i \<le> v" for v
      proof -
        have vi: "v \<noteq> i" using that \<open>A i\<close> by auto
        have "same_row (fst Y) st v \<and> fin' v = fin v" using J1(3) that by auto
        moreover have "same_row st (settle_dp i t st) v" by (rule settle_dp_row_other[OF vi])
        ultimately show ?thesis by (simp add: same_row_def)
      qed
      have old: "fin' v \<or> settled_order (settle_dp i t st) v = settled_order ?st v @ [next_target ?st v]"
        if "v < Suc i" "A v" for v
      proof (cases "v = i")
        case True then show ?thesis using SR(6) so(1) tg(1) by (simp add: t_def)
      next
        case False then show ?thesis using J1(4)[of v] that SR(6) by simp
      qed
      show ?thesis unfolding run_inv_bdp_def res using I'' F'' others old by auto
    qed
  qed
qed

lemma run_inv_bdp_0:
  assumes I: "inv_bulldoze fst inv_rows_dp (S, fin)"
  defines "A \<equiv> active fst (S, fin)"
  defines "Y \<equiv> report_dp_on A S"
  shows "run_inv_bdp A (fst S) Y fin 0 (Y, fin)"
proof -
  note SU = report_run_setup_dp[OF I, folded A_def Y_def]
  have "same_row (fst Y) (fst Y) v" for v by (simp add: same_row_def)
  then show ?thesis using SU(4,5) by (simp add: run_inv_bdp_def Y_def)
qed

lemma report_run_phase_dp_correct:
  assumes I: "inv_bulldoze fst inv_rows_dp X" and U: "\<exists>s<n. \<not> snd X s"
  shows "inv_bulldoze fst inv_rows_dp (report_run_phase_dp X) \<and> remaining fst (report_run_phase_dp X) < remaining fst X"
    "v < n \<Longrightarrow> \<not> snd (report_run_phase_dp X) v \<Longrightarrow> min_len fst X < length (settled_order (fst (fst (report_run_phase_dp X))) v)"
proof -
  obtain S fin where X: "X = (S, fin)" by (cases X)
  let ?st = "fst S"
  define A where "A = active fst X"
  have IR: "inv_rows_dp S" "fin_sound fin ?st" using I by (auto simp: inv_bulldoze_def X)
  have RS: "report_set A ?st" using report_set_active[of X fst] IR(2) by (simp add: A_def X)
  have I0: "inv_report_dp_on A 0 S" using inv_rows_report_dp_on[OF _ RS] IR(1) by simp
  define Y where "Y = report_dp_on A S"
  note RC = report_dp_on_correct[OF I0, folded Y_def]
  note RF = report_dp_on_frame[OF I0, folded Y_def]
  note D = inv_report_dp_on_D[OF RC(1)]
  have IY: "inv_rows_dp Y" using D(1,5-8) RC(2) by (simp add: inv_rows_dp_def)
  have FY: "fin_sound fin (fst Y)" using fin_sound_same[OF IR(2) RF(2)] .
  note END = report_dp_on_end[OF RC(1) RC(2)]
  have An: "A v \<Longrightarrow> v < n" for v by (simp add: A_def active_def)
  have sameY: "same_row ?st (fst Y) v" if "\<not> A v" for v using RF(1,2) RF(3)[OF that] by (simp add: same_row_def)
  have IX: "inv_bulldoze fst inv_rows_dp (S, fin)" using I by (simp add: X)
  have AX: "A = active fst (S, fin)" by (simp add: A_def X)
  have "run_inv_bdp A ?st Y fin i (fold (run_active_dp A) [0..<i] (Y, fin))" if "i \<le> n" for i
    using that
  proof (induction i)
    case 0
    show ?case using run_inv_bdp_0[OF IX] by (simp add: AX Y_def)
  next
    case (Suc i) then show ?case using run_inv_bdp_step[OF IX] by (simp add: AX Y_def)
  qed
  then have JN: "run_inv_bdp A ?st Y fin n (report_run_phase_dp X)" by (simp add: report_run_phase_dp_def X A_def Y_def)
  obtain Sf finf where R: "report_run_phase_dp X = (Sf, finf)" by (cases "report_run_phase_dp X")
  have JF: "inv_rows_dp Sf" "fin_sound finf (fst Sf)"
    "\<And>v. \<not> A v \<Longrightarrow> same_row (fst Y) (fst Sf) v \<and> finf v = fin v"
    "\<And>v. v < n \<Longrightarrow> A v \<Longrightarrow> finf v \<or> settled_order (fst Sf) v = settled_order ?st v @ [next_target ?st v]"
    using JN by (auto simp: run_inv_bdp_def R)
  have inv: "inv_bulldoze fst inv_rows_dp (report_run_phase_dp X)" using JF by (simp add: R inv_bulldoze_def)
  obtain a where a: "A a" using active_exists[OF U] by (auto simp: A_def)
  have term_le: "(if finf v then 0 else Suc n - length (settled_order (fst Sf) v)) \<le> (if fin v then 0 else Suc n - length (settled_order ?st v))"
    if v: "v < n" for v
  proof (cases "A v")
    case False
    then show ?thesis using JF(3)[OF False] RF(1) by (simp add: same_row_def)
  next
    case True
    then have "\<not> fin v" by (simp add: A_def active_def X)
    then show ?thesis using JF(4)[OF v True] by auto
  qed
  have an: "a < n" "\<not> fin a" using a by (auto simp: A_def active_def X)
  have term_less: "(if finf a then 0 else Suc n - length (settled_order (fst Sf) a)) < (if fin a then 0 else Suc n - length (settled_order ?st a))"
  proof -
    have "length (settled_order ?st a) \<le> n" using length_settled_order_le(1)[OF inv_rows_dp_order[OF IR(1) an(1)] an(1)] .
    then show ?thesis using JF(4)[OF an(1) a] an(2) by auto
  qed
  have "remaining fst (Sf, finf) < remaining fst (S, fin)"
    unfolding remaining_def fst_conv snd_conv
    by (rule sum_strict_mono_ex1) (use term_le term_less an in auto)
  then have "remaining fst (report_run_phase_dp X) < remaining fst X" unfolding R by (simp add: X)
  then show "inv_bulldoze fst inv_rows_dp (report_run_phase_dp X) \<and> remaining fst (report_run_phase_dp X) < remaining fst X"
    using inv by simp
  assume v: "v < n" and nf': "\<not> snd (report_run_phase_dp X) v"
  then have nf: "\<not> finf v" by (simp add: R)
  have "min_len fst X < length (settled_order (fst Sf) v)"
  proof (cases "A v")
    case True
    then have "settled_order (fst Sf) v = settled_order ?st v @ [next_target ?st v]" using JF(4)[OF v True] nf by blast
    moreover have "length (settled_order ?st v) = min_len fst X" using True by (simp add: A_def active_def X)
    ultimately show ?thesis by simp
  next
    case False
    have sr: "same_row (fst Y) (fst Sf) v" "finf v = fin v" using JF(3)[OF False] by auto
    then have len: "length (settled_order (fst Sf) v) = length (settled_order ?st v)" using RF(1) by (simp add: same_row_def)
    have fv: "\<not> fin v" using sr(2) nf by simp
    have fin_set: "finite {length (settled_order ?st v) | v. v < n \<and> \<not> fin v}" by simp
    have "min_len fst X \<le> length (settled_order ?st v)" unfolding min_len_def X fst_conv snd_conv using v fv by (intro Min_le[OF fin_set]) auto
    moreover have "length (settled_order ?st v) \<noteq> min_len fst X" using False v fv by (auto simp: A_def active_def X)
    ultimately show ?thesis using len by simp
  qed
  then show "min_len fst X < length (settled_order (fst (fst (report_run_phase_dp X))) v)" by (simp add: R)
qed

lemma report_run_dp_spec: "rr_spec fst inv_rows_dp report_run_phase_dp"
  using report_run_phase_dp_correct(1) by (simp add: rr_spec_def)

lemma report_run_dp_progress: "rr_progress fst inv_rows_dp report_run_phase_dp"
  using report_run_phase_dp_correct(2) by (simp add: rr_progress_def)


subsection \<open>The whole algorithm\<close>

definition prr_bulldoze_double_pruned :: "'w prr_state" where
  "prr_bulldoze_double_pruned = fst (fst (bulldoze_run bulldoze_step_dp report_run_phase_dp
     (fold init_source_dp [0..<n] initial_state, initial_aux)))"

text \<open>Bull+DP computes the distance pairs and the selected shortest-path tree, for every
  weight type.\<close>
theorem prr_bulldoze_double_pruned_correct:
  assumes v: "v < n"
  shows "set (settled_order prr_bulldoze_double_pruned v) = reachable_set v" "distance prr_bulldoze_double_pruned v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent prr_bulldoze_double_pruned v z = tree_parent v z"
proof -
  have I0: "inv_rows_dp (fold init_source_dp [0..<n] initial_state, initial_aux)"
    using init_round_dp by (simp add: inv_round_dp_def)
  note R = bulldoze_run_correct[OF bulldoze_step_dp_spec report_run_dp_spec I0, folded prr_bulldoze_double_pruned_def]
  let ?st = prr_bulldoze_double_pruned
  have un: "unsettled ?st v = {}" using R(2) v by (simp add: prr_bulldoze_double_pruned_def)
  have RV: "inv_row_dp (fst (bulldoze_run bulldoze_step_dp report_run_phase_dp (fold init_source_dp [0..<n] initial_state, initial_aux))) v"
    using R(1) v by (simp add: inv_rows_dp_def)
  note RD = inv_row_dp_D[OF RV, folded prr_bulldoze_double_pruned_def]
  show eq: "set (settled_order ?st v) = reachable_set v" using inv_settled_order_full_iff[OF RD(1)] un by simp
  show "distance ?st v z = \<delta> v z"
  proof (cases "reachable v z")
    case True then show ?thesis using RD(2) eq by (auto simp: inv_distance_dp_def)
  next
    case False
    then have zL: "z \<notin> set (settled_order ?st v)" using eq by simp
    have "distance ?st v z = None" using distance_dp_lower(1)[OF RD(1) RD(2) zL] False by blast
    moreover have "\<delta> v z = None" using False by (simp add: delta_None_iff)
    ultimately show ?thesis by simp
  qed
  show "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent ?st v z = tree_parent v z" using RD(2) eq by (auto simp: inv_distance_dp_def)
qed

end

end
