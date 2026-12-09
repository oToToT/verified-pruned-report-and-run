section \<open>Specifications of the elementary steps\<close>
theory PRR_Impl
  imports PRR_Impl_Base.PRR_Impl_Steps
begin

text \<open>Comparisons of keys stay folded: the program branches on the comparison as a whole.\<close>
declare less_prod_simp[simp del] less_eq_prod_simp[simp del]

context prr_csr
begin

subsection \<open>Branches of the abstract operations\<close>

lemma relax_set: "settled st s t \<Longrightarrow> relax s x t st = st"
  by (simp add: relax_def)

lemma relax_upd:
  assumes "\<not> settled st s t" "distance st s t = None \<or>
    (((fst (the (distance st s x)) + w' x t, snd (the (distance st s x)) + 1), x) < (the (distance st s t), parent st s t))"
  shows "relax s x t st = st\<lparr>distance := update2 (distance st) s t (Some (fst (the (distance st s x)) + w' x t, snd (the (distance st s x)) + 1)),
     parent := update2 (parent st) s t x, first_hop := update2 (first_hop st) s t (if s = x then t else first_hop st s x)\<rparr>"
  using assms by (auto simp: relax_def Let_def dist_pair_add_def edge_dist_pair_def)

lemma relax_keep:
  assumes "\<not> settled st s t" "distance st s t \<noteq> None"
    "\<not> (((fst (the (distance st s x)) + w' x t, snd (the (distance st s x)) + 1), x) < (the (distance st s t), parent st s t))"
  shows "relax s x t st = st"
  using assms by (auto simp: relax_def Let_def dist_pair_add_def edge_dist_pair_def)

lemma offer_set: "settled st s t \<Longrightarrow> offer s t st = st"
  by (simp add: offer_def)

lemma offer_none: "distance st s t = None \<Longrightarrow> offer s t st = st"
  by (simp add: offer_def)

lemma offer_push:
  assumes "\<not> settled st s t" "distance st s t \<noteq> None"
    "stack st s = [] \<or> (the (distance st s t), t) < (stack_key st s (hd (stack st s)), hd (stack st s))"
  shows "offer s t st = st\<lparr>stack := (stack st)(s := t # removeAll t (stack st s)), stack_key := update2 (stack_key st) s t (the (distance st s t)),
     queue := (if s \<in> set (queue st) then queue st else s # queue st)\<rparr>"
  using assms by (cases "stack st s") (auto simp: offer_def top_key_def)

lemma offer_keep:
  assumes "\<not> settled st s t" "distance st s t \<noteq> None" "stack st s \<noteq> []"
    "\<not> (the (distance st s t), t) < (stack_key st s (hd (stack st s)), hd (stack st s))"
  shows "offer s t st = st"
  using assms by (cases "stack st s") (auto simp: offer_def top_key_def)

lemmas relax_branches = relax_set relax_upd relax_keep
lemmas offer_branches = offer_set offer_none offer_push offer_keep

subsection \<open>Specifications\<close>

lemma relax_prog_spec:
  assumes "well_formed_memory mem" "s < n" "x < n" "t < n" "w = w' x t" "distance (alpha mem) s x \<noteq> None"
    "fst (the (distance (alpha mem) s x)) + w < word_bound" "snd (the (distance (alpha mem) s x)) + 2 < word_bound"
  shows "relax_prog n mem s x t w \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = relax s x t (alpha mem)) (\<lambda>_. each_operation 150)"
  unfolding relax_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules)
  using assms apply (all \<open>(not_cost, (simp add: alpha_first_hop_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms relax_branches)?\<close>)
  done

lemma settle_mark_prog_spec:
  assumes "well_formed_memory mem" "s < n" "x < n" "length (settled_order (alpha mem) s) < n"
    "\<And>u'. s \<noteq> x \<Longrightarrow> u' < n \<Longrightarrow> s \<notin> set (sources_via (alpha mem) x u')"
  shows "settle_mark_prog n mem s x \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = settle_mark s x (alpha mem)) (\<lambda>_. each_operation 70)"
  unfolding settle_mark_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules)
  using assms apply (all \<open>(not_cost, (simp add: alpha_first_hop_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms settle_mark_def)?\<close>)
  done

lemma offer_prog_spec:
  assumes "well_formed_memory mem" "s < n" "t < n" "distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
  shows "offer_prog n mem s t \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = offer s t (alpha mem)) (\<lambda>_. each_operation 250)"
  unfolding offer_prog_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules)
  using assms apply (all \<open>(not_cost, (simp add: Htop_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms offer_branches removeAll_id)?\<close>)
  done

end

end
