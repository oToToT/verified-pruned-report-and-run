section \<open>Specifications of the elementary steps\<close>
theory PRR_Impl
  imports PRR_Impl_Base.PRR_Impl_Steps
begin

text \<open>Comparisons of keys stay folded: the program branches on the comparison as a whole.\<close>
declare less_prod_simp[simp del] less_eq_prod_simp[simp del]

context prr_csr
begin

subsection \<open>Branches of the abstract operations\<close>

lemma relax_set: "sset st s t \<Longrightarrow> relax s x t st = st"
  by (simp add: relax_def)

lemma relax_upd:
  assumes "\<not> sset st s t" "sD st s t = None \<or>
    (((fst (the (sD st s x)) + w' x t, snd (the (sD st s x)) + 1), x) < (the (sD st s t), sP st s t))"
  shows "relax s x t st = st\<lparr>sD := upd2 (sD st) s t (Some (fst (the (sD st s x)) + w' x t, snd (the (sD st s x)) + 1)),
     sP := upd2 (sP st) s t x, sS := upd2 (sS st) s t (if s = x then t else sS st s x)\<rparr>"
  using assms by (auto simp: relax_def Let_def dpadd_def edp_def)

lemma relax_keep:
  assumes "\<not> sset st s t" "sD st s t \<noteq> None"
    "\<not> (((fst (the (sD st s x)) + w' x t, snd (the (sD st s x)) + 1), x) < (the (sD st s t), sP st s t))"
  shows "relax s x t st = st"
  using assms by (auto simp: relax_def Let_def dpadd_def edp_def)

lemma offer_set: "sset st s t \<Longrightarrow> offer s t st = st"
  by (simp add: offer_def)

lemma offer_none: "sD st s t = None \<Longrightarrow> offer s t st = st"
  by (simp add: offer_def)

lemma offer_push:
  assumes "\<not> sset st s t" "sD st s t \<noteq> None"
    "sH st s = [] \<or> (the (sD st s t), t) < (sK st s (hd (sH st s)), hd (sH st s))"
  shows "offer s t st = st\<lparr>sH := (sH st)(s := t # removeAll t (sH st s)), sK := upd2 (sK st) s t (the (sD st s t)),
     sQ := (if s \<in> set (sQ st) then sQ st else s # sQ st)\<rparr>"
  using assms by (cases "sH st s") (auto simp: offer_def topkey_def)

lemma offer_keep:
  assumes "\<not> sset st s t" "sD st s t \<noteq> None" "sH st s \<noteq> []"
    "\<not> (the (sD st s t), t) < (sK st s (hd (sH st s)), hd (sH st s))"
  shows "offer s t st = st"
  using assms by (cases "sH st s") (auto simp: offer_def topkey_def)

lemmas relax_br = relax_set relax_upd relax_keep
lemmas offer_br = offer_set offer_none offer_push offer_keep

subsection \<open>Specifications\<close>

lemma relax_c_spec:
  assumes "wf mem" "s < n" "x < n" "t < n" "w = w' x t" "sD (alpha mem) s x \<noteq> None"
    "fst (the (sD (alpha mem) s x)) + w < MAXW" "snd (the (sD (alpha mem) s x)) + 2 < MAXW"
  shows "relax_c n mem s x t w \<le> SPEC (\<lambda>r. wf r \<and> alpha r = relax s x t (alpha mem)) (\<lambda>_. Uc 150)"
  unfolding relax_c_def SPEC_def arith_defs
  apply (spec_vcg rules: rw_rules)
  using assms apply (all \<open>(not_cost, (simp add: aS_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms relax_br)?\<close>)
  done

lemma settle_mark_c_spec:
  assumes "wf mem" "s < n" "x < n" "length (sL (alpha mem) s) < n"
    "\<And>u'. s \<noteq> x \<Longrightarrow> u' < n \<Longrightarrow> s \<notin> set (sC (alpha mem) x u')"
  shows "settle_mark_c n mem s x \<le> SPEC (\<lambda>r. wf r \<and> alpha r = settle_mark s x (alpha mem)) (\<lambda>_. Uc 70)"
  unfolding settle_mark_c_def SPEC_def arith_defs
  apply (spec_vcg rules: rw_rules)
  using assms apply (all \<open>(not_cost, (simp add: aS_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms settle_mark_def)?\<close>)
  done

lemma offer_c_spec:
  assumes "wf mem" "s < n" "t < n" "sD (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (sD (alpha mem) s t)) + 1 < MAXW"
  shows "offer_c n mem s t \<le> SPEC (\<lambda>r. wf r \<and> alpha r = offer s t (alpha mem)) (\<lambda>_. Uc 250)"
  unfolding offer_c_def SPEC_def arith_defs
  apply (spec_vcg rules: rw_rules)
  using assms apply (all \<open>(not_cost, (simp add: Htop_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms offer_br removeAll_id)?\<close>)
  done

end

end
