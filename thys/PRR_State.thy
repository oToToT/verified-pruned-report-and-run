section \<open>Concrete Memory Layout of PR\&R\<close>
theory PRR_State
  imports "PRR_Generic.PRR_Abstract"
begin

text \<open>
  The implementation keeps its whole state in a single array of 64-bit words.
  This theory fixes the layout of that array, defines the abstraction function
  to the abstract state @{typ "nat prr_st"}, and proves how the elementary
  operations of the implementation act on the abstract state.
\<close>

section \<open>Linked lists in arrays\<close>

text \<open>Pointers are encoded as \<open>Suc x\<close> for node \<open>x\<close>, \<open>0\<close> is nil.\<close>

fun seg :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "seg f h [] e \<longleftrightarrow> h = e"
| "seg f h (x # xs) e \<longleftrightarrow> h = Suc x \<and> seg f (f x) xs e"

fun pvs :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "pvs p a [] \<longleftrightarrow> True"
| "pvs p a (x # xs) \<longleftrightarrow> p x = a \<and> pvs p (Suc x) xs"

fun walk :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "walk f h 0 = []"
| "walk f h (Suc k) = (case h of 0 \<Rightarrow> [] | Suc x \<Rightarrow> x # walk f (f x) k)"

lemma seg_append: "seg f h (xs @ ys) e \<longleftrightarrow> (\<exists>c. seg f h xs c \<and> seg f c ys e)"
  by (induction xs arbitrary: h) auto

lemma seg_upd: "a \<notin> set xs \<Longrightarrow> seg (f(a := v)) h xs e \<longleftrightarrow> seg f h xs e"
  by (induction xs arbitrary: h) auto

lemma seg_cong: "(\<And>x. x \<in> set xs \<Longrightarrow> g x = f x) \<Longrightarrow> seg g h xs e \<longleftrightarrow> seg f h xs e"
  by (induction xs arbitrary: h) auto

lemma seg_nil_head: "seg f h xs 0 \<Longrightarrow> h = (case xs of [] \<Rightarrow> 0 | x # _ \<Rightarrow> Suc x)"
  by (cases xs) auto

lemma seg_det: "seg f h xs 0 \<Longrightarrow> seg f h ys 0 \<Longrightarrow> xs = ys"
proof (induction xs arbitrary: h ys)
  case Nil then show ?case by (cases ys) auto
next
  case (Cons x xs) then show ?case by (cases ys) auto
qed

lemma seg_walk: "seg f h xs 0 \<Longrightarrow> length xs \<le> k \<Longrightarrow> walk f h k = xs"
proof (induction xs arbitrary: h k)
  case Nil then show ?case by (cases k) auto
next
  case (Cons x xs) then show ?case by (cases k) auto
qed

lemma pvs_upd: "a \<notin> set xs \<Longrightarrow> pvs (p(a := v)) c xs \<longleftrightarrow> pvs p c xs"
  by (induction xs arbitrary: c) auto

lemma pvs_cong: "(\<And>x. x \<in> set xs \<Longrightarrow> g x = f x) \<Longrightarrow> pvs g c xs \<longleftrightarrow> pvs f c xs"
  by (induction xs arbitrary: c) auto

definition lastp :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "lastp a xs = (if xs = [] then a else Suc (last xs))"

lemma pvs_append: "pvs p a (xs @ ys) \<longleftrightarrow> pvs p a xs \<and> pvs p (lastp a xs) ys"
  by (induction xs arbitrary: a) (auto simp: lastp_def)

definition dll :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "dll f p h xs \<longleftrightarrow> seg f h xs 0 \<and> pvs p 0 xs \<and> distinct xs"

lemma dll_cong:
  "(\<And>x. x \<in> set xs \<Longrightarrow> f' x = f x) \<Longrightarrow> (\<And>x. x \<in> set xs \<Longrightarrow> p' x = p x) \<Longrightarrow>
   dll f' p' h xs \<longleftrightarrow> dll f p h xs"
  unfolding dll_def using seg_cong pvs_cong by metis

text \<open>Pushing a node in front.\<close>
definition dpush_f :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "dpush_f f h t = f(t := h)"
definition dpush_p :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "dpush_p p h t = (case h of 0 \<Rightarrow> p(t := 0) | Suc y \<Rightarrow> (p(t := 0))(y := Suc t))"

lemma dll_push:
  assumes "dll f p h xs" "t \<notin> set xs"
  shows "dll (dpush_f f h t) (dpush_p p h t) (Suc t) (t # xs)"
proof (cases xs)
  case Nil
  then show ?thesis using assms by (auto simp: dll_def dpush_f_def dpush_p_def)
next
  case (Cons y ys)
  have h: "h = Suc y" using assms(1) Cons by (auto simp: dll_def)
  have ty: "t \<noteq> y" "t \<notin> set ys" "y \<notin> set ys" using assms Cons by (auto simp: dll_def)
  have F: "seg (dpush_f f h t) h xs 0" using assms seg_upd by (auto simp: dll_def dpush_f_def)
  have P0: "pvs p (Suc y) ys" using assms(1) Cons by (auto simp: dll_def)
  have "pvs (dpush_p p h t) (Suc y) ys"
    using P0 ty by (simp add: dpush_p_def h pvs_upd)
  then have P: "pvs (dpush_p p h t) 0 (t # xs)"
    using ty by (simp add: Cons dpush_p_def h)
  show ?thesis using F P assms by (auto simp: dll_def dpush_f_def)
qed

text \<open>Unlinking a node.\<close>
definition drem_f :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "drem_f f p t = (case p t of 0 \<Rightarrow> f | Suc x \<Rightarrow> f(x := f t))"
definition drem_p :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "drem_p f p t = (case f t of 0 \<Rightarrow> p | Suc y \<Rightarrow> p(y := p t))"
definition drem_h :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "drem_h f p h t = (case p t of 0 \<Rightarrow> f t | Suc _ \<Rightarrow> h)"

lemma dll_remove:
  assumes D: "dll f p h xs" and t: "t \<in> set xs"
  shows "dll (drem_f f p t) (drem_p f p t) (drem_h f p h t) (removeAll t xs)"
proof -
  obtain as bs where xs: "xs = as @ t # bs" using t by (metis split_list)
  have dist: "distinct xs" using D by (simp add: dll_def)
  then have nas: "t \<notin> set as" "t \<notin> set bs" "set as \<inter> set bs = {}" "distinct as" "distinct bs"
    by (auto simp: xs)
  have rem: "removeAll t xs = as @ bs" using nas by (simp add: xs)
  from D obtain c where c1: "seg f h as c" and c2: "seg f c (t # bs) 0"
    by (auto simp: dll_def xs seg_append)
  have ct: "c = Suc t" and ft: "seg f (f t) bs 0" using c2 by auto
  have P: "pvs p 0 as" "p t = lastp 0 as" "pvs p (Suc t) bs"
    using D by (auto simp: dll_def xs pvs_append)
  have fbs: "f t = (case bs of [] \<Rightarrow> 0 | y # _ \<Rightarrow> Suc y)" using seg_nil_head[OF ft] .
  \<comment> \<open>forward chain\<close>
  have Fw: "seg (drem_f f p t) (drem_h f p h t) (as @ bs) 0"
  proof (cases "as = []")
    case True
    then have "p t = 0" using P by (simp add: lastp_def)
    then show ?thesis using True ft by (simp add: drem_f_def drem_h_def)
  next
    case False
    then obtain as' a where as: "as = as' @ [a]" by (metis rev_exhaust)
    have pt: "p t = Suc a" using P False by (simp add: lastp_def as)
    have na: "a \<notin> set as'" "a \<notin> set bs" using nas by (auto simp: as)
    have s1: "seg f h as' (Suc a)" using c1 ct by (auto simp: as seg_append)
    have "seg (f(a := f t)) h as' (Suc a)" using s1 na by (simp add: seg_upd)
    moreover have "seg (f(a := f t)) (f t) bs 0" using ft na by (simp add: seg_upd)
    ultimately show ?thesis by (auto simp: drem_f_def drem_h_def pt as seg_append)
  qed
  \<comment> \<open>backward chain\<close>
  have Bw: "pvs (drem_p f p t) 0 (as @ bs)"
  proof (cases bs)
    case Nil
    then show ?thesis using P fbs by (simp add: drem_p_def)
  next
    case (Cons b bs')
    have nb: "b \<notin> set as" "b \<notin> set bs'" using nas by (auto simp: Cons)
    have fb: "f t = Suc b" using fbs Cons by simp
    have "pvs (p(b := p t)) 0 as" using P(1) nb by (simp add: pvs_upd)
    moreover have "pvs (p(b := p t)) (Suc b) bs'" using P(3) nb by (simp add: Cons pvs_upd)
    ultimately show ?thesis using P(2) by (simp add: drem_p_def fb pvs_append Cons)
  qed
  show ?thesis unfolding dll_def rem using Fw Bw nas by auto
qed

lemma dll_hd: "dll f p h xs \<Longrightarrow> h = (case xs of [] \<Rightarrow> 0 | x # _ \<Rightarrow> Suc x)"
  by (auto simp: dll_def dest: seg_nil_head)

lemma dll_walk: "dll f p h xs \<Longrightarrow> length xs \<le> k \<Longrightarrow> walk f h k = xs"
  by (auto simp: dll_def intro: seg_walk)

lemma dll_set_bound: "dll f p h xs \<Longrightarrow> set xs \<subseteq> {..<n} \<Longrightarrow> length xs \<le> n"
  by (metis card_lessThan card_mono dll_def distinct_card finite_lessThan)

lemma dll_remove_hd:
  assumes "dll f p h (t # xs)"
  shows "drem_h f p h t = f t" "removeAll t (t # xs) = xs"
  using assms by (auto simp: dll_def drem_h_def removeAll_filter_not_eq filter_id_conv)


section \<open>Graphs in compressed sparse row form\<close>

definition csr_src :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "csr_src off j = (LEAST x. j < off ! Suc x)"

definition csr_edges :: "nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list" where
  "csr_edges off dst = map (\<lambda>j. (csr_src off j, dst ! j)) [0..<length dst]"

definition csr_w :: "nat list \<Rightarrow> nat list \<Rightarrow> 'a::zero list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "csr_w off dst wt x t = (if (x,t) \<in> set (csr_edges off dst)
     then wt ! (LEAST j. j < length dst \<and> csr_edges off dst ! j = (x,t)) else 0)"

definition wmax :: "nat list \<Rightarrow> nat" where
  "wmax wt = Max (insert 0 (set wt))"

text \<open>Region sizes of the memory array: 13 regions of size \<open>n\<^sup>2\<close>, four of
  size \<open>n\<close>, one cell, the offsets (\<open>n+1\<close>) and three regions of size \<open>m\<close>.\<close>
definition NR :: nat where "NR = 22"

definition rsize :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rsize n m k = (if k < 13 then n * n else if k < 17 then n else if k = 17 then 1
     else if k = 18 then Suc n else m)"

definition rbase :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rbase n m k = NR + (\<Sum>j<k. rsize n m j)"

definition msize :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "msize n m = rbase n m NR"

lemma rbase_Suc: "rbase n m (Suc k) = rbase n m k + rsize n m k"
  by (simp add: rbase_def)

lemma rbase_mono: "k \<le> k' \<Longrightarrow> rbase n m k \<le> rbase n m k'"
  unfolding rbase_def by (intro add_left_mono sum_mono2) auto

lemma rbase_disj:
  assumes "i < rsize n m k" "i' < rsize n m k'"
  shows "rbase n m k + i = rbase n m k' + i' \<longleftrightarrow> k = k' \<and> i = i'"
proof -
  have *: "rbase n m a + i < rbase n m b + j" if "a < b" "i < rsize n m a" for a b i j
  proof -
    have "rbase n m a + i < rbase n m (Suc a)" using that by (simp add: rbase_Suc)
    also have "\<dots> \<le> rbase n m b" using that by (intro rbase_mono) simp
    finally show ?thesis by simp
  qed
  show ?thesis using *[of k k' i i'] *[of k' k i' i] assms by (cases k k' rule: linorder_cases) auto
qed

lemma rbase_lt_msize: "k < NR \<Longrightarrow> i < rsize n m k \<Longrightarrow> rbase n m k + i < msize n m"
  unfolding msize_def using rbase_mono[of "Suc k" NR n m] by (simp add: rbase_Suc)

lemma rbase_ge_NR: "NR \<le> rbase n m k" by (simp add: rbase_def)

lemma rbase_vals:
  "rbase n m 0 = 22" "rbase n m 1 = 22 + n*n" "rbase n m 2 = 22 + 2*(n*n)"
  "rbase n m 3 = 22 + 3*(n*n)" "rbase n m 4 = 22 + 4*(n*n)" "rbase n m 5 = 22 + 5*(n*n)"
  "rbase n m 6 = 22 + 6*(n*n)" "rbase n m 7 = 22 + 7*(n*n)" "rbase n m 8 = 22 + 8*(n*n)"
  "rbase n m 9 = 22 + 9*(n*n)" "rbase n m 10 = 22 + 10*(n*n)" "rbase n m 11 = 22 + 11*(n*n)"
  "rbase n m 12 = 22 + 12*(n*n)" "rbase n m 13 = 22 + 13*(n*n)"
  "rbase n m 14 = 22 + 13*(n*n) + n" "rbase n m 15 = 22 + 13*(n*n) + 2*n"
  "rbase n m 16 = 22 + 13*(n*n) + 3*n" "rbase n m 17 = 22 + 13*(n*n) + 4*n"
  "rbase n m 18 = 23 + 13*(n*n) + 4*n" "rbase n m 19 = 24 + 13*(n*n) + 5*n"
  "rbase n m 20 = 24 + 13*(n*n) + 5*n + m" "rbase n m 21 = 24 + 13*(n*n) + 5*n + 2*m"
  "msize n m = 24 + 13*(n*n) + 5*n + 3*m"
  by (simp_all add: rbase_def msize_def NR_def rsize_def numeral_eq_Suc lessThan_Suc)

lemma rsize_vals:
  "k < 13 \<Longrightarrow> rsize n m k = n * n" "13 \<le> k \<Longrightarrow> k < 17 \<Longrightarrow> rsize n m k = n"
  "rsize n m 17 = 1" "rsize n m 18 = Suc n" "18 < k \<Longrightarrow> rsize n m k = m"
  by (auto simp: rsize_def)


section \<open>Bounds on distances\<close>

context prr_graph
begin

lemma hop_self[simp]: "hop s s = 0" by (simp add: hop_def)

lemma hop_card_aux:
  "reachable s v \<Longrightarrow> hop s v = k \<Longrightarrow>
    k \<le> card {z. reachable s z \<and> the (\<delta> s z) < the (\<delta> s v)}"
proof (induction k arbitrary: v)
  case 0 then show ?case by simp
next
  case (Suc k)
  have vs: "v \<noteq> s" using Suc.prems by auto
  let ?p = "pred s v"
  have pp: "reachable s ?p" "hop s ?p = k" "the (\<delta> s ?p) < the (\<delta> s v)"
    using pred_props[OF Suc.prems(1) vs] hop_pred[OF Suc.prems(1) vs] Suc.prems(2)
      cand_less[OF pred_cand[OF Suc.prems(1) vs]] by auto
  let ?A = "\<lambda>v. {z. reachable s z \<and> the (\<delta> s z) < the (\<delta> s v)}"
  have fin: "finite (?A v)"
    by (rule finite_subset[of _ "insert s {..<n}"]) (auto dest: reachable_V)
  have sub: "insert ?p (?A ?p) \<subseteq> ?A v" using pp by auto
  have "k \<le> card (?A ?p)" using Suc.IH[OF pp(1,2)] .
  also have "Suc (card (?A ?p)) = card (insert ?p (?A ?p))"
    using finite_subset[OF _ fin] sub by (subst card_insert_disjoint) auto
  also have "\<dots> \<le> card (?A v)" using card_mono[OF fin sub] .
  finally show ?case by simp
qed

lemma hop_lt_n: assumes "s < n" "reachable s v" shows "hop s v < n"
proof -
  let ?A = "{z. reachable s z \<and> the (\<delta> s z) < the (\<delta> s v)}"
  have vn: "v < n" using reachable_V[OF assms(2)] assms(1) by auto
  have "?A \<subseteq> {..<n} - {v}" using assms(1) by (auto dest: reachable_V)
  then have "card ?A \<le> card ({..<n} - {v})" by (intro card_mono) auto
  also have "\<dots> = n - 1" using vn by simp
  finally show ?thesis using hop_card_aux[OF assms(2) HOL.refl] vn by linarith
qed

end

text \<open>The implementation uses natural-number weights.\<close>
locale prr_graph_nat = prr_graph n E w for n E and w :: "nat \<Rightarrow> nat \<Rightarrow> nat"
begin

lemma dist_le_hop:
  assumes W: "\<And>x t. (x,t) \<in> E \<Longrightarrow> w x t \<le> W"
  shows "reachable s v \<Longrightarrow> hop s v = k \<Longrightarrow> fst (the (\<delta> s v)) \<le> k * W"
proof (induction k arbitrary: v)
  case 0
  then have "the (\<delta> s v) = (fst (the (\<delta> s v)), 0)" by (simp add: hop_def prod_eq_iff)
  moreover have "v = s"
  proof (rule ccontr)
    assume "v \<noteq> s"
    then have "snd (the (\<delta> s v)) > 0" using delta_hop_pos reachable_delta[OF 0(1)] by fastforce
    then show False using 0 by (simp add: hop_def)
  qed
  ultimately show ?case by simp
next
  case (Suc k)
  have vs: "v \<noteq> s" using Suc.prems by auto
  let ?p = "pred s v"
  note pp = pred_props[OF Suc.prems(1) vs]
  have "hop s ?p = k" using hop_pred[OF Suc.prems(1) vs] Suc.prems(2) by simp
  then have "fst (the (\<delta> s ?p)) \<le> k * W" using Suc.IH pp(2) by blast
  moreover have "w ?p v \<le> W" using W pp(1) .
  ultimately show ?case using pp(3) by (simp add: edp_def dpadd_def)
qed

end


section \<open>The CSR locale\<close>

locale prr_csr =
  fixes n :: nat and off dst wt :: "nat list"
  assumes off_len: "length off = Suc n"
    and off_0: "off ! 0 = 0"
    and off_mono: "\<And>x. x < n \<Longrightarrow> off ! x \<le> off ! Suc x"
    and off_n: "off ! n = length dst"
    and wt_len: "length wt = length dst"
    and dst_V: "\<And>j. j < length dst \<Longrightarrow> dst ! j < n"
    and csr_distinct: "distinct (csr_edges off dst)"
    and size_ok: "msize n (length dst) < 2^62"
    and weight_ok: "Suc n * wmax wt < 2^62"
begin

abbreviation "m' \<equiv> length dst"
abbreviation "es' \<equiv> csr_edges off dst"
abbreviation "w' \<equiv> csr_w off dst wt"

lemma off_mono': "x \<le> y \<Longrightarrow> y \<le> n \<Longrightarrow> off ! x \<le> off ! y"
proof (induction y)
  case 0 then show ?case by simp
next
  case (Suc y) then show ?case using off_mono[of y] by (cases "x = Suc y") auto
qed

lemma off_le_m: "x \<le> n \<Longrightarrow> off ! x \<le> m'" using off_mono'[of x n] off_n by simp

lemma n_pos_of_edge: "j < m' \<Longrightarrow> 0 < n" using dst_V by fastforce

lemma src_ex: "j < m' \<Longrightarrow> \<exists>x. j < off ! Suc x"
  using off_n n_pos_of_edge[of j] by (intro exI[of _ "n - 1"]) simp

lemma src_props:
  assumes "j < m'"
  shows "csr_src off j < n" "off ! csr_src off j \<le> j" "j < off ! Suc (csr_src off j)"
proof -
  let ?x = "csr_src off j"
  have lt: "j < off ! Suc ?x" unfolding csr_src_def using LeastI_ex[OF src_ex[OF assms]] .
  show "j < off ! Suc ?x" by (fact lt)
  have le: "?x \<le> n - 1" unfolding csr_src_def
    using n_pos_of_edge[OF assms] off_n assms by (intro Least_le) simp
  then show xn: "?x < n" using n_pos_of_edge[OF assms] by simp
  show "off ! ?x \<le> j"
  proof (cases ?x)
    case 0 then show ?thesis using off_0 by simp
  next
    case (Suc y)
    have "\<not> j < off ! Suc y" using not_less_Least[of y "\<lambda>x. j < off ! Suc x"] Suc
      unfolding csr_src_def by simp
    then show ?thesis using Suc by simp
  qed
qed

lemma src_eqI:
  assumes "x < n" "off ! x \<le> j" "j < off ! Suc x"
  shows "csr_src off j = x"
proof -
  have jm: "j < m'" using assms off_le_m[of "Suc x"] by simp
  note S = src_props[OF jm]
  show ?thesis
  proof (rule ccontr)
    assume ne: "csr_src off j \<noteq> x"
    show False
    proof (cases "csr_src off j < x")
      case True
      then have "off ! Suc (csr_src off j) \<le> off ! x" using assms by (intro off_mono') auto
      then show False using S assms by simp
    next
      case False
      then have "Suc x \<le> csr_src off j" using ne by simp
      then have "off ! Suc x \<le> off ! csr_src off j" using S by (intro off_mono') auto
      then show False using S assms by simp
    qed
  qed
qed

lemma src_iff: "j < m' \<Longrightarrow> x < n \<Longrightarrow> csr_src off j = x \<longleftrightarrow> off ! x \<le> j \<and> j < off ! Suc x"
  using src_eqI src_props by blast

lemma length_es'[simp]: "length es' = m'" by (simp add: csr_edges_def)

lemma es'_nth: "j < m' \<Longrightarrow> es' ! j = (csr_src off j, dst ! j)"
  by (simp add: csr_edges_def)

lemma es'_V: "(x,t) \<in> set es' \<Longrightarrow> x < n \<and> t < n"
  by (auto simp: csr_edges_def dst_V src_props)

lemma csr_w_nth: assumes "j < m'" shows "w' (csr_src off j) (dst ! j) = wt ! j"
proof -
  have inset: "(csr_src off j, dst ! j) \<in> set es'" using assms by (auto simp: csr_edges_def)
  have "(LEAST i. i < m' \<and> es' ! i = (csr_src off j, dst ! j)) = j"
  proof (rule Least_equality)
    show "j < m' \<and> es' ! j = (csr_src off j, dst ! j)" using assms es'_nth by simp
  next
    fix y assume "y < m' \<and> es' ! y = (csr_src off j, dst ! j)"
    then have "es' ! y = es' ! j" "y < m'" using es'_nth assms by auto
    then show "j \<le> y" using nth_eq_iff_index_eq[OF csr_distinct] assms by simp
  qed
  then show ?thesis using inset by (simp add: csr_w_def)
qed

lemma wt_le_wmax: "j < m' \<Longrightarrow> wt ! j \<le> wmax wt"
  unfolding wmax_def using wt_len by (intro Max_ge) auto

lemma w'_le_wmax: "(x,t) \<in> set es' \<Longrightarrow> w' x t \<le> wmax wt"
proof -
  assume "(x,t) \<in> set es'"
  then obtain j where "j < m'" "es' ! j = (x,t)" by (auto simp: in_set_conv_nth)
  then show ?thesis using csr_w_nth[of j] es'_nth[of j] wt_le_wmax[of j] by simp
qed

sublocale prr_algo n es' w'
  by unfold_locales (auto simp: csr_distinct dest: es'_V)

sublocale prr_graph_nat n "set es'" w'
  by unfold_locales (auto dest: es'_V)

lemma m_eq[simp]: "m = m'" by simp

lemma filter_upt_interval:
  assumes "a \<le> b" "b \<le> c"
  shows "filter (\<lambda>j. a \<le> j \<and> j < b) [0..<c] = [a..<b]"
proof -
  have "[0..<c] = [0..<a] @ [a..<b] @ [b..<c]" using assms
    by (metis le_trans upt_add_eq_append zero_le add_diff_inverse_nat linorder_not_less
        nat_le_iff_add)
  then show ?thesis by (simp add: filter_id_conv)
qed

lemma out_csr: "x < n \<Longrightarrow> out x = map ((!) dst) [off ! x..<off ! Suc x]"
proof -
  assume xn: "x < n"
  have "filter (\<lambda>e. fst e = x) es' = map (\<lambda>j. (csr_src off j, dst ! j)) (filter (\<lambda>j. csr_src off j = x) [0..<m'])"
    by (simp add: csr_edges_def filter_map comp_def)
  also have "filter (\<lambda>j. csr_src off j = x) [0..<m'] = filter (\<lambda>j. off ! x \<le> j \<and> j < off ! Suc x) [0..<m']"
    using src_iff xn by (intro filter_cong) auto
  also have "\<dots> = [off ! x..<off ! Suc x]"
    using xn off_mono off_le_m by (intro filter_upt_interval) auto
  finally show ?thesis by (simp add: out_def comp_def)
qed

lemma deg_csr: "x < n \<Longrightarrow> deg x = off ! Suc x - off ! x"
  by (simp add: out_csr)

lemma upt_off_concat: "k \<le> n \<Longrightarrow> [0..<off ! k] = concat (map (\<lambda>x. [off ! x..<off ! Suc x]) [0..<k])"
proof (induction k)
  case 0 then show ?case by (simp add: off_0)
next
  case (Suc k)
  then have "[0..<off ! Suc k] = [0..<off ! k] @ [off ! k..<off ! Suc k]"
    using off_mono[of k] by (metis Suc_le_lessD le_add_diff_inverse upt_add_eq_append zero_le)
  then show ?case using Suc by simp
qed

lemma delta_bound:
  assumes "s < n" "\<delta> s v = Some (a, b)"
  shows "a \<le> (n - 1) * wmax wt" "b \<le> n - 1"
proof -
  have r: "reachable s v" using assms by (simp add: reachable_iff)
  have h: "hop s v \<le> n - 1" using hop_lt_n[OF assms(1) r] by simp
  have "a \<le> hop s v * wmax wt"
    using dist_le_hop[OF w'_le_wmax r HOL.refl] assms by simp
  also have "\<dots> \<le> (n - 1) * wmax wt" using h by simp
  finally show "a \<le> (n - 1) * wmax wt" .
  show "b \<le> n - 1" using h assms by (simp add: hop_def)
qed

end


section \<open>The memory array\<close>

context prr_csr
begin

definition G :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "G k i mem = mem ! (rbase n m' k + i)"

definition Sv :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "Sv k i v mem = mem[rbase n m' k + i := v]"

lemma length_Sv[simp]: "length (Sv k i v mem) = length mem"
  by (simp add: Sv_def)

lemma G_Sv:
  assumes "length mem = msize n m'" "k < NR" "k' < NR" "i < rsize n m' k" "i' < rsize n m' k'"
  shows "G k i (Sv k' i' v mem) = (if k = k' \<and> i = i' then v else G k i mem)"
  using assms rbase_disj[of i n m' k i' k'] rbase_lt_msize[of k' i' n m']
  by (auto simp: G_def Sv_def nth_list_update)

lemma Sv_hdr: "j < NR \<Longrightarrow> Sv k i v mem ! j = mem ! j"
  using rbase_ge_NR[of n m' k] by (simp add: Sv_def nth_list_update)

lemma idx_lt[simp]: "s < n \<Longrightarrow> t < n \<Longrightarrow> s * n + t < n * n"
proof -
  assume "s < n" "t < n"
  then have "s * n + t < s * n + n" by simp
  also have "\<dots> = Suc s * n" by simp
  also have "\<dots> \<le> n * n" by (rule mult_le_mono1) (use \<open>s < n\<close> in simp)
  finally show ?thesis .
qed

lemma idx_inj[simp]: "t < n \<Longrightarrow> t' < n \<Longrightarrow> s * n + t = s' * n + t' \<longleftrightarrow> s = s' \<and> t = t'"
proof -
  assume tn: "t < n" "t' < n"
  { assume eq: "s * n + t = s' * n + t'"
    have "(s * n + t) div n = s" "(s' * n + t') div n = s'" using tn by auto
    then have "s = s'" using eq by simp
    then have "t = t'" using eq by simp
    note \<open>s = s'\<close> this }
  then show ?thesis by auto
qed

lemma rsize_simps[simp]:
  "rsize n m' 0 = n*n" "rsize n m' 1 = n*n" "rsize n m' 2 = n*n" "rsize n m' 3 = n*n"
  "rsize n m' 4 = n*n" "rsize n m' 5 = n*n" "rsize n m' 6 = n*n" "rsize n m' 7 = n*n"
  "rsize n m' 8 = n*n" "rsize n m' 9 = n*n" "rsize n m' 10 = n*n" "rsize n m' 11 = n*n"
  "rsize n m' 12 = n*n" "rsize n m' 13 = n" "rsize n m' 14 = n" "rsize n m' 15 = n"
  "rsize n m' 16 = n" "rsize n m' 17 = 1" "rsize n m' 18 = Suc n" "rsize n m' 19 = m'"
  "rsize n m' 20 = m'" "rsize n m' 21 = m'" "rsize n m' (Suc 0) = n*n"
  by (simp_all add: rsize_def)

lemma NR_simps[simp]: "(k::nat) < 22 \<Longrightarrow> k < NR" by (simp add: NR_def)

text \<open>Guarded row access, used for the linked lists.\<close>
definition row :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "row k s mem = (\<lambda>t. if t < n then G k (s * n + t) mem else 0)"

definition aD :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat dp option" where
  "aD mem = (\<lambda>s t. if s < n \<and> t < n \<and> G 1 (s*n+t) mem \<noteq> 0
                then Some (G 0 (s*n+t) mem, G 1 (s*n+t) mem - 1) else None)"
definition aP :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "aP mem = (\<lambda>s t. if s < n \<and> t < n then G 2 (s*n+t) mem else 0)"
definition aS :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "aS mem = (\<lambda>s t. if s < n \<and> t < n then G 3 (s*n+t) mem else 0)"
definition aset :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "aset mem = (\<lambda>s t. s < n \<and> t < n \<and> G 4 (s*n+t) mem \<noteq> 0)"
definition aL :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "aL mem = (\<lambda>s. if s < n then map (\<lambda>j. G 5 (s*n+j) mem) [0..<min n (G 13 s mem)] else [])"
definition aH :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "aH mem = (\<lambda>s. if s < n then walk (row 6 s mem) (G 14 s mem) n else [])"
definition aK :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat dp" where
  "aK mem = (\<lambda>s t. if s < n \<and> t < n then (G 9 (s*n+t) mem, G 10 (s*n+t) mem - 1) else (0,0))"
definition aC :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "aC mem = (\<lambda>x u. if x < n \<and> u < n then walk (row 12 x mem) (G 11 (x*n+u) mem) n else [])"
definition aptr :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "aptr mem = (\<lambda>e. if e < m' then G 21 e mem else 0)"
definition aQ :: "nat list \<Rightarrow> nat list" where
  "aQ mem = rev (map (\<lambda>i. G 15 i mem) [0..<min n (G 17 0 mem)])"

definition alpha :: "nat list \<Rightarrow> nat prr_st" where
  "alpha mem = \<lparr> sD = aD mem, sP = aP mem, sS = aS mem, sset = aset mem, sL = aL mem,
     sH = aH mem, sK = aK mem, sC = aC mem, sptr = aptr mem, sQ = aQ mem \<rparr>"

lemma alpha_sel[simp]:
  "sD (alpha mem) = aD mem" "sP (alpha mem) = aP mem" "sS (alpha mem) = aS mem"
  "sset (alpha mem) = aset mem" "sL (alpha mem) = aL mem" "sH (alpha mem) = aH mem"
  "sK (alpha mem) = aK mem" "sC (alpha mem) = aC mem" "sptr (alpha mem) = aptr mem"
  "sQ (alpha mem) = aQ mem"
  by (simp_all add: alpha_def)

lemmas alpha_defs = alpha_def aD_def aP_def aS_def aset_def aL_def aH_def aK_def aC_def aptr_def aQ_def

definition wf_H :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "wf_H mem s xs \<longleftrightarrow> dll (row 6 s mem) (row 7 s mem) (G 14 s mem) xs \<and> set xs \<subseteq> {..<n}
     \<and> (\<forall>t<n. G 8 (s*n+t) mem \<noteq> 0 \<longleftrightarrow> t \<in> set xs)"

definition wf_C :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "wf_C mem x u ys \<longleftrightarrow> seg (row 12 x mem) (G 11 (x*n+u) mem) ys 0 \<and> distinct ys \<and> set ys \<subseteq> {..<n}"

definition wf_G :: "nat list \<Rightarrow> bool" where
  "wf_G mem \<longleftrightarrow> (\<forall>x\<le>n. G 18 x mem = off ! x) \<and> (\<forall>j<m'. G 19 j mem = dst ! j \<and> G 20 j mem = wt ! j)"

definition wf_PS :: "nat list \<Rightarrow> bool" where
  "wf_PS mem \<longleftrightarrow> (\<forall>s<n. \<forall>t<n. G 2 (s*n+t) mem < n \<and> G 3 (s*n+t) mem < n) \<and> (\<forall>e<m'. G 21 e mem \<le> n)"

definition wf_L :: "nat list \<Rightarrow> bool" where
  "wf_L mem \<longleftrightarrow> (\<forall>s<n. G 13 s mem \<le> n \<and> (\<forall>j < G 13 s mem. G 5 (s*n+j) mem < n))"

definition qlist :: "nat list \<Rightarrow> nat list" where
  "qlist mem = map (\<lambda>i. G 15 i mem) [0..<G 17 0 mem]"

definition wf_Q :: "nat list \<Rightarrow> bool" where
  "wf_Q mem \<longleftrightarrow> G 17 0 mem \<le> n \<and> set (qlist mem) \<subseteq> {..<n} \<and> distinct (qlist mem)
     \<and> (\<forall>s<n. G 16 s mem \<noteq> 0 \<longleftrightarrow> s \<in> set (qlist mem))"

definition wf :: "nat list \<Rightarrow> bool" where
  "wf mem \<longleftrightarrow> length mem = msize n m' \<and> (\<forall>k<NR. mem ! k = rbase n m' k)
     \<and> wf_G mem \<and> wf_PS mem \<and> wf_L mem
     \<and> (\<forall>s<n. \<exists>xs. wf_H mem s xs)
     \<and> (\<forall>x<n. \<forall>u<n. \<exists>ys. wf_C mem x u ys)
     \<and> wf_Q mem"

lemma wf_len: "wf mem \<Longrightarrow> length mem = msize n m'" by (simp add: wf_def)
lemma wf_hdr: "wf mem \<Longrightarrow> k < NR \<Longrightarrow> mem ! k = rbase n m' k" by (simp add: wf_def)

lemma wf_H_alpha:
  assumes "wf mem" "s < n"
  shows "wf_H mem s (sH (alpha mem) s)"
proof -
  obtain xs where X: "wf_H mem s xs" using assms by (auto simp: wf_def)
  have "length xs \<le> n" using X by (auto simp: wf_H_def intro: dll_set_bound)
  then have "walk (row 6 s mem) (G 14 s mem) n = xs" using X by (auto simp: wf_H_def intro: dll_walk)
  then show ?thesis using X assms by (simp add: alpha_defs)
qed

lemma wf_C_alpha:
  assumes "wf mem" "x < n" "u < n"
  shows "wf_C mem x u (sC (alpha mem) x u)"
proof -
  obtain ys where X: "wf_C mem x u ys" using assms unfolding wf_def by blast
  have "length ys \<le> n" using X
    by (metis card_lessThan card_mono distinct_card finite_lessThan wf_C_def)
  then have "walk (row 12 x mem) (G 11 (x*n+u) mem) n = ys" using X by (auto simp: wf_C_def intro: seg_walk)
  then show ?thesis using X assms by (simp add: alpha_defs)
qed

lemma wf_H_unique: "wf_H mem s xs \<Longrightarrow> wf_H mem s ys \<Longrightarrow> xs = ys"
  by (auto simp: wf_H_def dll_def intro: seg_det)

lemma wf_H_iff: "wf mem \<Longrightarrow> s < n \<Longrightarrow> wf_H mem s xs \<longleftrightarrow> xs = sH (alpha mem) s"
  using wf_H_alpha wf_H_unique by blast

lemma wf_C_iff: "wf mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> wf_C mem x u ys \<longleftrightarrow> ys = sC (alpha mem) x u"
  using wf_C_alpha by (metis seg_det wf_C_def)

lemma aQ_wf: "wf mem \<Longrightarrow> aQ mem = rev (qlist mem)"
  by (simp add: alpha_defs wf_def wf_Q_def qlist_def min_absorb2)

lemma alpha_simps:
  "s < n \<Longrightarrow> t < n \<Longrightarrow> aD mem s t = (if G 1 (s*n+t) mem \<noteq> 0
      then Some (G 0 (s*n+t) mem, G 1 (s*n+t) mem - 1) else None)"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> aP mem s t = G 2 (s*n+t) mem"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> aS mem s t = G 3 (s*n+t) mem"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> aset mem s t \<longleftrightarrow> G 4 (s*n+t) mem \<noteq> 0"
  "s < n \<Longrightarrow> aL mem s = map (\<lambda>j. G 5 (s*n+j) mem) [0..<min n (G 13 s mem)]"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> aK mem s t = (G 9 (s*n+t) mem, G 10 (s*n+t) mem - 1)"
  "e < m' \<Longrightarrow> aptr mem e = G 21 e mem"
  by (simp_all add: alpha_defs)

lemma alpha_out_of_range:
  "\<not> s < n \<Longrightarrow> aD mem s t = None" "\<not> t < n \<Longrightarrow> aD mem s t = None"
  "\<not> s < n \<Longrightarrow> aset mem s t = False" "\<not> t < n \<Longrightarrow> aset mem s t = False"
  "\<not> s < n \<Longrightarrow> aL mem s = []" "\<not> s < n \<Longrightarrow> aH mem s = []"
  by (simp_all add: alpha_defs)

end


section \<open>Updates of the memory and their abstract effect\<close>

context prr_csr
begin

definition agree :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "agree k mem' mem \<longleftrightarrow> (\<forall>i < rsize n m' k. G k i mem' = G k i mem)"

lemma agree_refl[simp]: "agree k mem mem" by (simp add: agree_def)

lemma agree_Sv[simp]:
  "length mem = msize n m' \<Longrightarrow> k < NR \<Longrightarrow> k' < NR \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i' < rsize n m' k'
   \<Longrightarrow> agree k (Sv k' i' v mem) mem"
  by (simp add: agree_def G_Sv)

lemma agreeD: "agree k mem' mem \<Longrightarrow> i < rsize n m' k \<Longrightarrow> G k i mem' = G k i mem"
  by (simp add: agree_def)

lemma agree_row: "agree k mem' mem \<Longrightarrow> k < 13 \<Longrightarrow> s < n \<Longrightarrow> row k s mem' = row k s mem"
  by (auto simp: row_def agree_def rsize_def intro!: ext)

lemma agree_trans: "agree k m1 m2 \<Longrightarrow> agree k m2 m3 \<Longrightarrow> agree k m1 m3"
  by (simp add: agree_def)

lemma agree_sq: "agree k mem' mem \<Longrightarrow> k < 13 \<Longrightarrow> s < n \<Longrightarrow> t < n
   \<Longrightarrow> G k (s*n+t) mem' = G k (s*n+t) mem"
  by (rule agreeD) (auto simp: rsize_def)

lemma aD_cong: assumes "agree 0 mem' mem" "agree 1 mem' mem" shows "aD mem' = aD mem"
proof (intro ext)
  fix s t
  show "aD mem' s t = aD mem s t"
  proof (cases "s < n \<and> t < n")
    case True
    then show ?thesis unfolding aD_def using agree_sq[OF assms(1)] agree_sq[OF assms(2)] by auto
  qed (auto simp: aD_def)
qed

lemma aP_cong: assumes "agree 2 mem' mem" shows "aP mem' = aP mem"
  by (intro ext) (auto simp: aP_def agree_sq[OF assms(1)])

lemma aS_cong: assumes "agree 3 mem' mem" shows "aS mem' = aS mem"
  by (intro ext) (auto simp: aS_def agree_sq[OF assms(1)])

lemma aset_cong: assumes "agree 4 mem' mem" shows "aset mem' = aset mem"
  by (intro ext) (auto simp: aset_def agree_sq[OF assms(1)])

lemma aK_cong: assumes "agree 9 mem' mem" "agree 10 mem' mem" shows "aK mem' = aK mem"
  by (intro ext) (auto simp: aK_def agree_sq[OF assms(1)] agree_sq[OF assms(2)])

lemma aL_cong: "agree 5 mem' mem \<Longrightarrow> agree 13 mem' mem \<Longrightarrow> aL mem' = aL mem"
proof (rule ext)
  fix s assume A: "agree 5 mem' mem" "agree 13 mem' mem"
  show "aL mem' s = aL mem s"
  proof (cases "s < n")
    case True
    then have "G 13 s mem' = G 13 s mem" using agreeD[OF A(2)] by simp
    moreover have "G 5 (s*n+j) mem' = G 5 (s*n+j) mem" if "j < n" for j
      using agreeD[OF A(1)] that True by simp
    ultimately show ?thesis using True by (simp add: alpha_defs)
  qed (simp add: alpha_defs)
qed

lemma aH_cong: assumes "agree 6 mem' mem" "agree 14 mem' mem" shows "aH mem' = aH mem"
  by (intro ext) (auto simp: aH_def agree_row[OF assms(1)] agreeD[OF assms(2)])

lemma aC_cong: assumes "agree 11 mem' mem" "agree 12 mem' mem" shows "aC mem' = aC mem"
  by (intro ext) (auto simp: aC_def agree_row[OF assms(2)] agree_sq[OF assms(1)])

lemma aptr_cong: assumes "agree 21 mem' mem" shows "aptr mem' = aptr mem"
  by (intro ext) (auto simp: aptr_def agreeD[OF assms(1)])

lemma aQ_cong: "agree 15 mem' mem \<Longrightarrow> agree 17 mem' mem \<Longrightarrow> aQ mem' = aQ mem"
proof -
  assume A: "agree 15 mem' mem" "agree 17 mem' mem"
  have "G 17 0 mem' = G 17 0 mem" using agreeD[OF A(2)] by simp
  moreover have "G 15 i mem' = G 15 i mem" if "i < n" for i using agreeD[OF A(1)] that by simp
  ultimately show ?thesis by (simp add: alpha_defs)
qed

lemma agree_Sv_iff[simp]:
  "length mem = msize n m' \<Longrightarrow> k < NR \<Longrightarrow> k' < NR \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i' < rsize n m' k'
   \<Longrightarrow> agree k (Sv k' i' v mem) mem2 \<longleftrightarrow> agree k mem mem2"
  by (auto simp: agree_def G_Sv)

lemma a_Sv[simp]:
  assumes "length mem = msize n m'" "k < NR" "i < rsize n m' k"
  shows "k \<notin> {0,1} \<Longrightarrow> aD (Sv k i v mem) = aD mem"
    "k \<noteq> 2 \<Longrightarrow> aP (Sv k i v mem) = aP mem"
    "k \<noteq> 3 \<Longrightarrow> aS (Sv k i v mem) = aS mem"
    "k \<noteq> 4 \<Longrightarrow> aset (Sv k i v mem) = aset mem"
    "k \<notin> {5,13} \<Longrightarrow> aL (Sv k i v mem) = aL mem"
    "k \<notin> {6,14} \<Longrightarrow> aH (Sv k i v mem) = aH mem"
    "k \<notin> {9,10} \<Longrightarrow> aK (Sv k i v mem) = aK mem"
    "k \<notin> {11,12} \<Longrightarrow> aC (Sv k i v mem) = aC mem"
    "k \<noteq> 21 \<Longrightarrow> aptr (Sv k i v mem) = aptr mem"
    "k \<notin> {15,17} \<Longrightarrow> aQ (Sv k i v mem) = aQ mem"
  using assms by (auto intro!: aD_cong aP_cong aS_cong aset_cong aL_cong aH_cong aK_cong
      aC_cong aptr_cong aQ_cong simp: NR_def)

lemma G_Sv_other[simp]:
  "length mem = msize n m' \<Longrightarrow> k < NR \<Longrightarrow> k' < NR \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i < rsize n m' k \<Longrightarrow> i' < rsize n m' k'
   \<Longrightarrow> G k i (Sv k' i' v mem) = G k i mem"
  by (simp add: G_Sv)

lemma G_Sv_same[simp]:
  "length mem = msize n m' \<Longrightarrow> k < NR \<Longrightarrow> i < rsize n m' k \<Longrightarrow> i' < rsize n m' k
   \<Longrightarrow> G k i (Sv k i' v mem) = (if i = i' then v else G k i mem)"
  by (simp add: G_Sv)

lemma wf_H_cong:
  assumes "s < n" "agree 6 mem' mem" "agree 7 mem' mem" "agree 8 mem' mem" "agree 14 mem' mem"
  shows "wf_H mem' s xs \<longleftrightarrow> wf_H mem s xs"
proof -
  have "G 14 s mem' = G 14 s mem" "\<forall>t<n. G 8 (s*n+t) mem' = G 8 (s*n+t) mem"
    using assms(1) by (auto simp: agreeD[OF assms(5)] agree_sq[OF assms(4)])
  then show ?thesis using assms by (simp add: wf_H_def agree_row)
qed

lemma wf_C_cong:
  assumes "x < n" "u < n" "agree 11 mem' mem" "agree 12 mem' mem"
  shows "wf_C mem' x u ys \<longleftrightarrow> wf_C mem x u ys"
proof -
  have "G 11 (x*n+u) mem' = G 11 (x*n+u) mem" using assms(1,2) by (simp add: agree_sq[OF assms(3)])
  then show ?thesis using assms by (simp add: wf_C_def agree_row)
qed

lemma wf_G_cong:
  assumes "agree 18 mem' mem" "agree 19 mem' mem" "agree 20 mem' mem" shows "wf_G mem' = wf_G mem"
  by (auto simp: wf_G_def agreeD[OF assms(1)] agreeD[OF assms(2)] agreeD[OF assms(3)] less_Suc_eq_le)

lemma wf_PS_cong:
  assumes "agree 2 mem' mem" "agree 3 mem' mem" "agree 21 mem' mem" shows "wf_PS mem' = wf_PS mem"
  by (auto simp: wf_PS_def agree_sq[OF assms(1)] agree_sq[OF assms(2)] agreeD[OF assms(3)])

lemma wf_L_cong:
  assumes A: "agree 5 mem' mem" "agree 13 mem' mem" shows "wf_L mem' = wf_L mem"
proof -
  have row: "(G 13 s mem' \<le> n \<and> (\<forall>j < G 13 s mem'. G 5 (s*n+j) mem' < n))
      \<longleftrightarrow> (G 13 s mem \<le> n \<and> (\<forall>j < G 13 s mem. G 5 (s*n+j) mem < n))" if s: "s < n" for s
  proof -
    have e: "G 13 s mem' = G 13 s mem" using agreeD[OF A(2)] s by simp
    have f: "G 5 (s*n+j) mem' = G 5 (s*n+j) mem" if "G 13 s mem \<le> n" "j < G 13 s mem" for j
      using agree_sq[OF A(1) _ s, of j] that by simp
    show ?thesis unfolding e using f by auto
  qed
  show ?thesis unfolding wf_L_def using row by auto
qed

lemma qlist_cong:
  assumes "agree 15 mem' mem" "agree 17 mem' mem" "G 17 0 mem \<le> n" shows "qlist mem' = qlist mem"
  using assms(3) by (auto simp: qlist_def agreeD[OF assms(1)] agreeD[OF assms(2)])

lemma wf_Q_cong: "agree 15 mem' mem \<Longrightarrow> agree 16 mem' mem \<Longrightarrow> agree 17 mem' mem \<Longrightarrow> wf_Q mem = wf_Q mem'"
proof -
  assume A: "agree 15 mem' mem" "agree 16 mem' mem" "agree 17 mem' mem"
  have 17: "G 17 0 mem' = G 17 0 mem" using agreeD[OF A(3)] by simp
  have 16: "G 16 s mem' = G 16 s mem" if "s < n" for s using agreeD[OF A(2)] that by simp
  show ?thesis
  proof (cases "G 17 0 mem \<le> n")
    case True
    then show ?thesis using qlist_cong[OF A(1,3) True] 17 16 by (simp add: wf_Q_def)
  next
    case False
    then show ?thesis using 17 by (simp add: wf_Q_def)
  qed
qed

text \<open>A frame lemma for well-formedness: the new memory agrees with the old one
  outside of the regions \<open>K\<close>, and the invariants of the touched regions are
  re-established.\<close>
lemma wf_frame:
  assumes W: "wf mem" and len: "length mem' = length mem" and hdr: "\<forall>j<NR. mem' ! j = mem ! j"
    and ag: "\<And>k. k < NR \<Longrightarrow> k \<notin> K \<Longrightarrow> agree k mem' mem"
    and K: "K \<inter> {18,19,20} = {}"
    and PS: "K \<inter> {2,3,21} \<noteq> {} \<Longrightarrow> wf_PS mem'"
    and L: "K \<inter> {5,13} \<noteq> {} \<Longrightarrow> wf_L mem'"
    and H: "K \<inter> {6,7,8,14} \<noteq> {} \<Longrightarrow> \<forall>s<n. \<exists>xs. wf_H mem' s xs"
    and C: "K \<inter> {11,12} \<noteq> {} \<Longrightarrow> \<forall>x<n. \<forall>u<n. \<exists>ys. wf_C mem' x u ys"
    and Q: "K \<inter> {15,16,17} \<noteq> {} \<Longrightarrow> wf_Q mem'"
  shows "wf mem'"
proof -
  have a: "agree k mem' mem" if "k < 22" "k \<notin> K" for k
    using ag[of k] that by (simp add: NR_def)
  have G: "wf_G mem'"
  proof -
    have "agree 18 mem' mem" "agree 19 mem' mem" "agree 20 mem' mem" using K by (auto intro!: a)
    then show ?thesis using W by (simp add: wf_def wf_G_cong[of mem' mem])
  qed
  have PS': "wf_PS mem'"
  proof (cases "K \<inter> {2,3,21} = {}")
    case True
    then have "agree 2 mem' mem" "agree 3 mem' mem" "agree 21 mem' mem" by (auto intro!: a)
    then show ?thesis using W by (simp add: wf_def wf_PS_cong[of mem' mem])
  qed (use PS in blast)
  have L': "wf_L mem'"
  proof (cases "K \<inter> {5,13} = {}")
    case True
    then have "agree 5 mem' mem" "agree 13 mem' mem" by (auto intro!: a)
    then show ?thesis using W by (simp add: wf_def wf_L_cong[of mem' mem])
  qed (use L in blast)
  have H': "\<forall>s<n. \<exists>xs. wf_H mem' s xs"
  proof (cases "K \<inter> {6,7,8,14} = {}")
    case True
    then have A: "agree 6 mem' mem" "agree 7 mem' mem" "agree 8 mem' mem" "agree 14 mem' mem"
      by (auto intro!: a)
    show ?thesis
    proof (intro allI impI)
      fix s assume "s < n"
      then show "\<exists>xs. wf_H mem' s xs" using W wf_H_cong[OF _ A, of s] by (auto simp: wf_def)
    qed
  qed (use H in blast)
  have C': "\<forall>x<n. \<forall>u<n. \<exists>ys. wf_C mem' x u ys"
  proof (cases "K \<inter> {11,12} = {}")
    case True
    then have A: "agree 11 mem' mem" "agree 12 mem' mem" by (auto intro!: a)
    show ?thesis
    proof (intro allI impI)
      fix x u assume "x < n" "u < n"
      then show "\<exists>ys. wf_C mem' x u ys" using W wf_C_cong[OF _ _ A, of x u] by (auto simp: wf_def)
    qed
  qed (use C in blast)
  have Q': "wf_Q mem'"
  proof (cases "K \<inter> {15,16,17} = {}")
    case True
    then have "agree 15 mem' mem" "agree 16 mem' mem" "agree 17 mem' mem" by (auto intro!: a)
    then show ?thesis using W wf_Q_cong[of mem' mem] by (simp add: wf_def)
  qed (use Q in blast)
  show ?thesis using W len hdr G PS' L' H' C' Q' by (simp add: wf_def)
qed

lemma wf_Sv_hdr: "\<forall>j<NR. Sv k i v mem ! j = mem ! j" by (simp add: Sv_hdr)

lemma Sv_agree_other:
  "length mem = msize n m' \<Longrightarrow> k' < NR \<Longrightarrow> i' < rsize n m' k' \<Longrightarrow> k < NR \<Longrightarrow> k \<noteq> k'
   \<Longrightarrow> agree k (Sv k' i' v mem) mem"
  by simp

text \<open>Writes to regions that hold no structure.\<close>
lemma wf_Sv_plain:
  assumes W: "wf mem" and k: "k \<in> {0,1,4,9,10}" and i: "i < rsize n m' k"
  shows "wf (Sv k i v mem)"
  using k i wf_len[OF W]
  by (intro wf_frame[OF W, where K="{k}"]) (auto simp: Sv_hdr NR_def)

lemma wf_Sv_P:
  assumes W: "wf mem" and k: "k \<in> {2,3}" and s: "s < n" "t < n" and v: "v < n"
  shows "wf (Sv k (s*n+t) v mem)"
proof (rule wf_frame[OF W, where K="{k}"])
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  show "wf_PS (Sv k (s*n+t) v mem)"
    using W k s v len by (auto simp: wf_def wf_PS_def G_Sv NR_def)
qed (use k s wf_len[OF W] in \<open>auto simp: Sv_hdr NR_def\<close>)

lemma wf_Sv_ptr:
  assumes W: "wf mem" and e: "e < m'" and v: "v \<le> n"
  shows "wf (Sv 21 e v mem)"
proof (rule wf_frame[OF W, where K="{21}"])
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  show "wf_PS (Sv 21 e v mem)"
    using W e v len by (auto simp: wf_def wf_PS_def G_Sv NR_def)
qed (use e wf_len[OF W] in \<open>auto simp: Sv_hdr NR_def\<close>)

end


section \<open>Structured updates\<close>

context prr_csr
begin

lemma row_Sv_reg: "length mem = msize n m' \<Longrightarrow> k < 13 \<Longrightarrow> k' < NR \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i' < rsize n m' k'
   \<Longrightarrow> s < n \<Longrightarrow> row k s (Sv k' i' v mem) = row k s mem"
  by (auto simp: row_def rsize_def NR_def intro!: ext)

lemma row_Sv_row: "length mem = msize n m' \<Longrightarrow> k < 13 \<Longrightarrow> s < n \<Longrightarrow> s' < n \<Longrightarrow> t' < n
   \<Longrightarrow> row k s (Sv k (s'*n+t') v mem) = (if s = s' then (row k s mem)(t' := v) else row k s mem)"
  by (auto simp: row_def rsize_def NR_def intro!: ext)

subsection \<open>Appending to \<open>L[s]\<close>\<close>

definition Lpush :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "Lpush s x mem = Sv 13 s (Suc (G 13 s mem)) (Sv 5 (s*n + G 13 s mem) x mem)"

lemma aL_Lpush:
  assumes len: "length mem = msize n m'" and s: "s < n" and l: "G 13 s mem < n"
  shows "aL (Lpush s x mem) = (aL mem)(s := aL mem s @ [x])"
proof (rule ext)
  fix s'
  let ?l = "G 13 s mem"
  show "aL (Lpush s x mem) s' = ((aL mem)(s := aL mem s @ [x])) s'"
  proof (cases "s' < n")
    case True
    have G13: "G 13 s' (Lpush s x mem) = (if s' = s then Suc ?l else G 13 s' mem)"
      using len s l True by (simp add: Lpush_def NR_def)
    have G5: "G 5 (s'*n+j) (Lpush s x mem) = (if s' = s \<and> j = ?l then x else G 5 (s'*n+j) mem)"
      if "j < n" for j using len s l True that by (simp add: Lpush_def NR_def)
    show ?thesis
    proof (cases "s' = s")
      case True
      have "map (\<lambda>j. G 5 (s*n+j) (Lpush s x mem)) [0..<Suc ?l]
          = map (\<lambda>j. G 5 (s*n+j) mem) [0..<?l] @ [x]"
        using G5 l \<open>s' = s\<close> by auto
      then show ?thesis using True G13 l s by (simp add: aL_def min_absorb2)
    next
      case False
      then show ?thesis using True G13 G5 by (auto simp: aL_def)
    qed
  qed (use s in \<open>simp add: aL_def\<close>)
qed

lemma Lpush_other[simp]:
  assumes "length mem = msize n m'" "s < n" "G 13 s mem < n"
  shows "aD (Lpush s x mem) = aD mem" "aP (Lpush s x mem) = aP mem" "aS (Lpush s x mem) = aS mem"
    "aset (Lpush s x mem) = aset mem" "aH (Lpush s x mem) = aH mem" "aK (Lpush s x mem) = aK mem"
    "aC (Lpush s x mem) = aC mem" "aptr (Lpush s x mem) = aptr mem" "aQ (Lpush s x mem) = aQ mem"
    "length (Lpush s x mem) = length mem"
  using assms by (simp_all add: Lpush_def NR_def)

lemma wf_Lpush:
  assumes W: "wf mem" and s: "s < n" and l: "G 13 s mem < n" and x: "x < n"
  shows "wf (Lpush s x mem)"
proof (rule wf_frame[OF W, where K="{5,13}"])
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  show "wf_L (Lpush s x mem)"
    using W len s l x unfolding wf_def wf_L_def Lpush_def
    by (auto simp: NR_def less_Suc_eq)
qed (use s l wf_len[OF W] in \<open>auto simp: Sv_hdr NR_def Lpush_def\<close>)

subsection \<open>The deletable stacks \<open>H[s]\<close>\<close>

definition Hrem :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "Hrem s t mem = (let p = G 7 (s*n+t) mem; f = G 6 (s*n+t) mem;
     mem1 = (if p = 0 then Sv 14 s f mem else Sv 6 (s*n + (p - 1)) f mem);
     mem2 = (if f = 0 then mem1 else Sv 7 (s*n + (f - 1)) p mem1) in
     Sv 8 (s*n+t) 0 mem2)"

definition Hpush :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "Hpush s t mem = (let h = G 14 s mem;
     mem1 = Sv 7 (s*n+t) 0 (Sv 6 (s*n+t) h mem);
     mem2 = (if h = 0 then mem1 else Sv 7 (s*n + (h - 1)) (Suc t) mem1) in
     Sv 8 (s*n+t) 1 (Sv 14 s (Suc t) mem2))"

lemma Hrem_props:
  assumes W: "wf mem" and s: "s < n" and t: "t \<in> set (aH mem s)"
  shows "wf_H (Hrem s t mem) s (removeAll t (aH mem s))"
    "\<And>s'. s' < n \<Longrightarrow> s' \<noteq> s \<Longrightarrow> wf_H (Hrem s t mem) s' xs \<longleftrightarrow> wf_H mem s' xs"
    "\<And>k. k < NR \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> agree k (Hrem s t mem) mem"
    "length (Hrem s t mem) = length mem" "\<forall>j<NR. Hrem s t mem ! j = mem ! j"
proof -
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  let ?xs = "aH mem s"
  have WH: "wf_H mem s ?xs" using wf_H_alpha[OF W s] by simp
  have tn: "t < n" using WH t by (auto simp: wf_H_def)
  let ?f = "row 6 s mem" and ?p = "row 7 s mem" and ?h = "G 14 s mem"
  have D: "dll ?f ?p ?h ?xs" using WH by (simp add: wf_H_def)
  have sub: "set ?xs \<subseteq> {..<n}" using WH by (simp add: wf_H_def)
  have pt: "G 7 (s*n+t) mem = ?p t" "G 6 (s*n+t) mem = ?f t" using tn by (simp_all add: row_def)
  \<comment> \<open>the neighbours are in the list, hence in range\<close>
  obtain as bs where xs: "?xs = as @ t # bs" using t by (metis split_list)
  have Pv: "pvs ?p 0 as" "?p t = lastp 0 as" using D by (auto simp: dll_def xs pvs_append)
  have pr: "?p t = 0 \<or> (\<exists>a. ?p t = Suc a \<and> a < n)"
  proof (cases "as = []")
    case True then show ?thesis using Pv(2) by (simp add: lastp_def)
  next
    case False
    then have "last as \<in> set ?xs" unfolding xs by simp
    then have "last as < n" using sub by auto
    then show ?thesis using Pv(2) False by (simp add: lastp_def)
  qed
  obtain c where "seg ?f ?h as c" "seg ?f c (t # bs) 0" using D by (auto simp: dll_def xs seg_append)
  then have ft: "seg ?f (?f t) bs 0" by auto
  have fr: "?f t = 0 \<or> (\<exists>b. ?f t = Suc b \<and> b < n)"
    using seg_nil_head[OF ft] sub by (cases bs) (auto simp: xs)
  define mem1 where "mem1 = (if ?p t = 0 then Sv 14 s (?f t) mem else Sv 6 (s*n + (?p t - 1)) (?f t) mem)"
  define mem2 where "mem2 = (if ?f t = 0 then mem1 else Sv 7 (s*n + (?f t - 1)) (?p t) mem1)"
  have R: "Hrem s t mem = Sv 8 (s*n+t) 0 mem2"
    by (simp add: Hrem_def Let_def pt mem1_def mem2_def)
  have l1: "length mem1 = msize n m'" "length mem2 = msize n m'"
    using len by (simp_all add: mem1_def mem2_def)
  have sp: "s * n + (a - 1) < n * n" if "a = 0 \<or> (\<exists>b. a = Suc b \<and> b < n)" "a \<noteq> 0" for a
    using that s by auto
  \<comment> \<open>the rows after the update\<close>
  have r6: "row 6 s (Hrem s t mem) = drem_f ?f ?p t"
    using pr fr len l1 s tn
    by (auto simp: R mem2_def mem1_def drem_f_def row_Sv_reg row_Sv_row NR_def split: nat.splits)
  have r7: "row 7 s (Hrem s t mem) = drem_p ?f ?p t"
    using pr fr len l1 s tn
    by (auto simp: R mem2_def mem1_def drem_p_def row_Sv_reg row_Sv_row NR_def split: nat.splits)
  have h14: "G 14 s (Hrem s t mem) = drem_h ?f ?p ?h t"
    using pr fr len l1 s tn
    by (auto simp: R mem2_def mem1_def drem_h_def NR_def split: nat.splits)
  have h8: "G 8 (s*n+t') (Hrem s t mem) = (if t' = t then 0 else G 8 (s*n+t') mem)" if "t' < n" for t'
    using pr fr len l1 s tn that
    by (auto simp: R mem2_def mem1_def NR_def)
  have Dn: "dll (drem_f ?f ?p t) (drem_p ?f ?p t) (drem_h ?f ?p ?h t) (removeAll t ?xs)"
    by (rule dll_remove[OF D t])
  show "wf_H (Hrem s t mem) s (removeAll t ?xs)"
    unfolding wf_H_def r6 r7 h14 using Dn sub WH h8 by (auto simp: wf_H_def)
  show "length (Hrem s t mem) = length mem" by (simp add: R mem2_def mem1_def)
  show "\<forall>j<NR. Hrem s t mem ! j = mem ! j" by (simp add: R mem2_def mem1_def Sv_hdr)
  show "\<And>k. k < NR \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> agree k (Hrem s t mem) mem"
    using pr fr len l1 s tn sp by (auto simp: R mem2_def mem1_def NR_def)
  fix s' assume s': "s' < n" "s' \<noteq> s"
  have "row 6 s' (Hrem s t mem) = row 6 s' mem" "row 7 s' (Hrem s t mem) = row 7 s' mem"
    "G 14 s' (Hrem s t mem) = G 14 s' mem" "\<forall>t'<n. G 8 (s'*n+t') (Hrem s t mem) = G 8 (s'*n+t') mem"
    using pr fr len l1 s tn s'
    by (auto simp: R mem2_def mem1_def row_Sv_reg row_Sv_row NR_def)
  then show "wf_H (Hrem s t mem) s' xs \<longleftrightarrow> wf_H mem s' xs" by (simp add: wf_H_def)
qed

lemma Hpush_props:
  assumes W: "wf mem" and s: "s < n" and tn: "t < n" and t: "t \<notin> set (aH mem s)"
  shows "wf_H (Hpush s t mem) s (t # aH mem s)"
    "\<And>s'. s' < n \<Longrightarrow> s' \<noteq> s \<Longrightarrow> wf_H (Hpush s t mem) s' xs \<longleftrightarrow> wf_H mem s' xs"
    "\<And>k. k < NR \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> agree k (Hpush s t mem) mem"
    "length (Hpush s t mem) = length mem" "\<forall>j<NR. Hpush s t mem ! j = mem ! j"
proof -
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  let ?xs = "aH mem s"
  have WH: "wf_H mem s ?xs" using wf_H_alpha[OF W s] by simp
  let ?f = "row 6 s mem" and ?p = "row 7 s mem" and ?h = "G 14 s mem"
  have D: "dll ?f ?p ?h ?xs" using WH by (simp add: wf_H_def)
  have sub: "set ?xs \<subseteq> {..<n}" using WH by (simp add: wf_H_def)
  have hr: "?h = 0 \<or> (\<exists>b. ?h = Suc b \<and> b < n)"
    using dll_hd[OF D] sub by (cases ?xs) auto
  define mem1 where "mem1 = Sv 7 (s*n+t) 0 (Sv 6 (s*n+t) ?h mem)"
  define mem2 where "mem2 = (if ?h = 0 then mem1 else Sv 7 (s*n + (?h - 1)) (Suc t) mem1)"
  have R: "Hpush s t mem = Sv 8 (s*n+t) 1 (Sv 14 s (Suc t) mem2)"
    by (simp add: Hpush_def Let_def mem1_def mem2_def)
  have l1: "length mem1 = msize n m'" "length mem2 = msize n m'"
    using len by (simp_all add: mem1_def mem2_def)
  have r6: "row 6 s (Hpush s t mem) = dpush_f ?f ?h t"
    using hr len l1 s tn
    by (auto simp: R mem2_def mem1_def dpush_f_def row_Sv_reg row_Sv_row NR_def)
  have r7: "row 7 s (Hpush s t mem) = dpush_p ?p ?h t"
    using hr len l1 s tn
    by (auto simp: R mem2_def mem1_def dpush_p_def row_Sv_reg row_Sv_row NR_def fun_upd_twist)
  have h14: "G 14 s (Hpush s t mem) = Suc t"
    using hr len l1 s tn by (auto simp: R mem2_def mem1_def NR_def)
  have h8: "G 8 (s*n+t') (Hpush s t mem) = (if t' = t then 1 else G 8 (s*n+t') mem)" if "t' < n" for t'
    using hr len l1 s tn that by (auto simp: R mem2_def mem1_def NR_def)
  have Dn: "dll (dpush_f ?f ?h t) (dpush_p ?p ?h t) (Suc t) (t # ?xs)"
    by (rule dll_push[OF D t])
  show "wf_H (Hpush s t mem) s (t # ?xs)"
    unfolding wf_H_def r6 r7 h14 using Dn sub WH h8 tn by (auto simp: wf_H_def)
  show "length (Hpush s t mem) = length mem" by (simp add: R mem2_def mem1_def)
  show "\<forall>j<NR. Hpush s t mem ! j = mem ! j" by (simp add: R mem2_def mem1_def Sv_hdr)
  show "\<And>k. k < NR \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> agree k (Hpush s t mem) mem"
    using hr len l1 s tn by (auto simp: R mem2_def mem1_def NR_def)
  fix s' assume s': "s' < n" "s' \<noteq> s"
  have "row 6 s' (Hpush s t mem) = row 6 s' mem" "row 7 s' (Hpush s t mem) = row 7 s' mem"
    "G 14 s' (Hpush s t mem) = G 14 s' mem" "\<forall>t'<n. G 8 (s'*n+t') (Hpush s t mem) = G 8 (s'*n+t') mem"
    using hr len l1 s tn s'
    by (auto simp: R mem2_def mem1_def row_Sv_reg row_Sv_row NR_def)
  then show "wf_H (Hpush s t mem) s' xs \<longleftrightarrow> wf_H mem s' xs" by (simp add: wf_H_def)
qed

text \<open>Abstract effect and well-formedness, in a form usable by the simplifier.\<close>
lemma agree_frame_alpha:
  assumes "\<And>k. k < NR \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> agree k mem' mem"
  shows "aD mem' = aD mem" "aP mem' = aP mem" "aS mem' = aS mem" "aset mem' = aset mem"
    "aL mem' = aL mem" "aK mem' = aK mem" "aC mem' = aC mem" "aptr mem' = aptr mem" "aQ mem' = aQ mem"
  using assms
  by (auto intro!: aD_cong aP_cong aS_cong aset_cong aL_cong aK_cong aC_cong aptr_cong aQ_cong
      simp: NR_def)

lemma aH_of_wf_H:
  assumes "wf mem'" "s < n" "wf_H mem' s xs"
  shows "aH mem' s = xs"
  using wf_H_iff[OF assms(1,2)] assms(3) by simp

lemma wf_Hop:
  assumes W: "wf mem" and s: "s < n" and new: "wf_H mem' s xs'"
    and oth: "\<And>s' xs. s' < n \<Longrightarrow> s' \<noteq> s \<Longrightarrow> wf_H mem' s' xs \<longleftrightarrow> wf_H mem s' xs"
    and ag: "\<And>k. k < NR \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> agree k mem' mem"
    and len: "length mem' = length mem" and hdr: "\<forall>j<NR. mem' ! j = mem ! j"
  shows "wf mem'" "aH mem' = (aH mem)(s := xs')"
proof -
  show W': "wf mem'"
  proof (rule wf_frame[OF W len hdr ag, where K="{6,7,8,14}"])
    show "\<forall>s'<n. \<exists>xs. wf_H mem' s' xs"
    proof (intro allI impI)
      fix s' assume "s' < n"
      then show "\<exists>xs. wf_H mem' s' xs"
        using new oth[of s'] W by (cases "s' = s") (auto simp: wf_def)
    qed
  qed auto
  show "aH mem' = (aH mem)(s := xs')"
  proof (rule ext)
    fix s'
    show "aH mem' s' = ((aH mem)(s := xs')) s'"
    proof (cases "s' < n")
      case True
      show ?thesis
      proof (cases "s' = s")
        case True then show ?thesis using aH_of_wf_H[OF W' s new] by simp
      next
        case False
        have "wf_H mem s' (aH mem s')" using wf_H_alpha[OF W \<open>s' < n\<close>] by simp
        then have "wf_H mem' s' (aH mem s')" using oth[OF \<open>s' < n\<close> False] by simp
        then show ?thesis using aH_of_wf_H[OF W' \<open>s' < n\<close>] False by simp
      qed
    qed (use s in \<open>auto simp: aH_def\<close>)
  qed
qed

lemma Hrem_eff:
  assumes "wf mem" "s < n" "t \<in> set (aH mem s)"
  shows "wf (Hrem s t mem)" "aH (Hrem s t mem) = (aH mem)(s := removeAll t (aH mem s))"
  using wf_Hop[OF assms(1,2) Hrem_props(1-5)[OF assms]] by auto

lemma Hpush_eff:
  assumes "wf mem" "s < n" "t < n" "t \<notin> set (aH mem s)"
  shows "wf (Hpush s t mem)" "aH (Hpush s t mem) = (aH mem)(s := t # aH mem s)"
  using wf_Hop[OF assms(1,2) Hpush_props(1-5)[OF assms]] by auto

lemma Hrem_other: assumes "wf mem" "s < n" "t \<in> set (aH mem s)" shows "
  aD (Hrem s t mem) = aD mem \<and> aP (Hrem s t mem) = aP mem \<and> aS (Hrem s t mem) = aS mem
  \<and> aset (Hrem s t mem) = aset mem \<and> aL (Hrem s t mem) = aL mem \<and> aK (Hrem s t mem) = aK mem
  \<and> aC (Hrem s t mem) = aC mem \<and> aptr (Hrem s t mem) = aptr mem \<and> aQ (Hrem s t mem) = aQ mem"
  using agree_frame_alpha[OF Hrem_props(3)[OF assms]] by blast

lemma Hpush_other: assumes "wf mem" "s < n" "t < n" "t \<notin> set (aH mem s)" shows "
  aD (Hpush s t mem) = aD mem \<and> aP (Hpush s t mem) = aP mem \<and> aS (Hpush s t mem) = aS mem
  \<and> aset (Hpush s t mem) = aset mem \<and> aL (Hpush s t mem) = aL mem \<and> aK (Hpush s t mem) = aK mem
  \<and> aC (Hpush s t mem) = aC mem \<and> aptr (Hpush s t mem) = aptr mem \<and> aQ (Hpush s t mem) = aQ mem"
  using agree_frame_alpha[OF Hpush_props(3)[OF assms]] by blast

lemma Hin_iff: assumes "wf mem" "s < n" "t < n" shows "G 8 (s*n+t) mem \<noteq> 0 \<longleftrightarrow> t \<in> set (aH mem s)"
  using wf_H_alpha[OF assms(1,2)] assms(3) unfolding wf_H_def by simp

lemma Htop_hd: assumes "wf mem" "s < n" shows
    "G 14 s mem = (case aH mem s of [] \<Rightarrow> 0 | x # _ \<Rightarrow> Suc x)"
  using wf_H_alpha[OF assms] unfolding wf_H_def alpha_sel by (blast intro: dll_hd)

lemma aH_range: assumes "wf mem" "x \<in> set (aH mem s)" shows "x < n"
proof (cases "s < n")
  case True then show ?thesis using wf_H_alpha[OF assms(1) True] assms(2) unfolding wf_H_def by auto
qed (use assms(2) in \<open>simp add: aH_def\<close>)

lemma aH_distinct: assumes "wf mem" shows "distinct (aH mem s)"
proof (cases "s < n")
  case True then show ?thesis using wf_H_alpha[OF assms(1) True] unfolding wf_H_def dll_def by simp
qed (simp add: aH_def)

end


context prr_csr
begin

subsection \<open>The lists \<open>C[x,u]\<close>\<close>

definition Cpush :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "Cpush x u s mem = Sv 11 (x*n+u) (Suc s) (Sv 12 (x*n+s) (G 11 (x*n+u) mem) mem)"

lemma Cpush_eff:
  assumes W: "wf mem" and r: "x < n" "u < n" "s < n" and ns: "\<And>u'. u' < n \<Longrightarrow> s \<notin> set (aC mem x u')"
  shows "wf (Cpush x u s mem)" "aC (Cpush x u s mem) = upd2 (aC mem) x u (s # aC mem x u)"
    "aD (Cpush x u s mem) = aD mem" "aP (Cpush x u s mem) = aP mem" "aS (Cpush x u s mem) = aS mem"
    "aset (Cpush x u s mem) = aset mem" "aL (Cpush x u s mem) = aL mem" "aH (Cpush x u s mem) = aH mem"
    "aK (Cpush x u s mem) = aK mem" "aptr (Cpush x u s mem) = aptr mem" "aQ (Cpush x u s mem) = aQ mem"
proof -
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  let ?mem' = "Cpush x u s mem"
  have l': "length ?mem' = length mem" by (simp add: Cpush_def)
  have r12: "row 12 x' ?mem' = (if x' = x then (row 12 x mem)(s := G 11 (x*n+u) mem) else row 12 x' mem)"
    if "x' < n" for x' using len r that by (simp add: Cpush_def row_Sv_reg row_Sv_row NR_def)
  have h11: "G 11 (x'*n+u') ?mem' = (if x' = x \<and> u' = u then Suc s else G 11 (x'*n+u') mem)"
    if "x' < n" "u' < n" for x' u' using len r that by (auto simp: Cpush_def NR_def)
  have WC: "wf_C mem x' u' (aC mem x' u')" if "x' < n" "u' < n" for x' u'
    using wf_C_alpha[OF W that] by simp
  have new: "wf_C ?mem' x' u' (if x' = x \<and> u' = u then s # aC mem x u else aC mem x' u')"
    if "x' < n" "u' < n" for x' u'
  proof (cases "x' = x")
    case True
    have nsu: "s \<notin> set (aC mem x u')" using ns that by simp
    have seg': "seg (row 12 x ?mem') h (aC mem x u') 0 \<longleftrightarrow> seg (row 12 x mem) h (aC mem x u') 0" for h
      using r12[OF r(1)] nsu by (simp add: seg_upd)
    show ?thesis
    proof (cases "u' = u")
      case True
      then show ?thesis using WC[OF r(1,2)] seg'[of "G 11 (x*n+u) mem"] h11[OF r(1,2)] r12[OF r(1)] nsu r
        \<open>x' = x\<close> by (auto simp: wf_C_def)
    next
      case False
      then show ?thesis using WC[OF r(1) that(2)] seg' h11[OF r(1) that(2)] \<open>x' = x\<close>
        by (auto simp: wf_C_def)
    qed
  next
    case False
    then show ?thesis using WC[OF that] r12[OF that(1)] h11[OF that] by (auto simp: wf_C_def)
  qed
  have ag: "agree k ?mem' mem" if "k < NR" "k \<notin> {11,12}" for k
    using len r that by (auto simp: Cpush_def NR_def)
  show W': "wf ?mem'"
  proof (rule wf_frame[OF W l' _ ag, where K="{11,12}"])
    show "\<forall>j<NR. ?mem' ! j = mem ! j" by (simp add: Cpush_def Sv_hdr)
    show "\<forall>x'<n. \<forall>u'<n. \<exists>ys. wf_C ?mem' x' u' ys" using new by blast
  qed auto
  show "aC ?mem' = upd2 (aC mem) x u (s # aC mem x u)"
  proof (intro ext)
    fix x' u'
    show "aC ?mem' x' u' = upd2 (aC mem) x u (s # aC mem x u) x' u'"
    proof (cases "x' < n \<and> u' < n")
      case True
      then have xu: "x' < n" "u' < n" by auto
      have "(if x' = x \<and> u' = u then s # aC mem x u else aC mem x' u') = aC ?mem' x' u'"
        using new[OF xu] wf_C_iff[OF W' xu] by simp
      then show ?thesis by simp
    next
      case False then show ?thesis using r by (auto simp: aC_def)
    qed
  qed
  show "aD ?mem' = aD mem" "aP ?mem' = aP mem" "aS ?mem' = aS mem" "aset ?mem' = aset mem"
    "aL ?mem' = aL mem" "aH ?mem' = aH mem" "aK ?mem' = aK mem" "aptr ?mem' = aptr mem" "aQ ?mem' = aQ mem"
    using ag by (auto intro!: aD_cong aP_cong aS_cong aset_cong aL_cong aH_cong aK_cong aptr_cong aQ_cong
        simp: NR_def)
qed

lemma aC_range: "wf mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> set (aC mem x u) \<subseteq> {..<n}"
  using wf_C_alpha by (simp add: wf_C_def)

subsection \<open>The stack \<open>Q\<close>\<close>

definition Qpush :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "Qpush s mem = Sv 16 s 1 (Sv 17 0 (Suc (G 17 0 mem)) (Sv 15 (G 17 0 mem) s mem))"

definition Qpop :: "nat list \<Rightarrow> nat list" where
  "Qpop mem = Sv 16 (G 15 (G 17 0 mem - 1) mem) 0 (Sv 17 0 (G 17 0 mem - 1) mem)"

lemma inQ_iff: "wf mem \<Longrightarrow> s < n \<Longrightarrow> G 16 s mem \<noteq> 0 \<longleftrightarrow> s \<in> set (aQ mem)"
  by (simp add: wf_def wf_Q_def aQ_wf)

lemma aQ_range: "wf mem \<Longrightarrow> set (aQ mem) \<subseteq> {..<n}"
  by (simp add: wf_def wf_Q_def aQ_wf)

lemma aQ_len: "wf mem \<Longrightarrow> length (aQ mem) = G 17 0 mem"
  by (simp add: aQ_wf qlist_def)

lemma aQ_hd: "wf mem \<Longrightarrow> aQ mem \<noteq> [] \<Longrightarrow> hd (aQ mem) = G 15 (G 17 0 mem - 1) mem"
  by (auto simp: aQ_wf qlist_def hd_rev last_map)

lemma Qpush_eff:
  assumes W: "wf mem" and s: "s < n" and ns: "s \<notin> set (aQ mem)"
  shows "wf (Qpush s mem)" "aQ (Qpush s mem) = s # aQ mem"
    "aD (Qpush s mem) = aD mem" "aP (Qpush s mem) = aP mem" "aS (Qpush s mem) = aS mem"
    "aset (Qpush s mem) = aset mem" "aL (Qpush s mem) = aL mem" "aH (Qpush s mem) = aH mem"
    "aK (Qpush s mem) = aK mem" "aC (Qpush s mem) = aC mem" "aptr (Qpush s mem) = aptr mem"
proof -
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  let ?q = "G 17 0 mem"
  have Q: "wf_Q mem" using W by (simp add: wf_def)
  have ql: "qlist mem = rev (aQ mem)" using aQ_wf[OF W] by simp
  have d: "distinct (s # aQ mem)" using Q ns ql by (simp add: wf_Q_def)
  have sub: "set (s # aQ mem) \<subseteq> {..<n}" using Q ql s by (simp add: wf_Q_def)
  have "length (s # aQ mem) \<le> card {..<n}"
    using distinct_card[OF d] card_mono[OF finite_lessThan sub] by simp
  then have qn: "?q < n" using aQ_len[OF W] by simp
  let ?mem' = "Qpush s mem"
  have l': "length ?mem' = length mem" by (simp add: Qpush_def)
  have g17: "G 17 0 ?mem' = Suc ?q" using len qn s by (simp add: Qpush_def NR_def)
  have g15: "G 15 i ?mem' = (if i = ?q then s else G 15 i mem)" if "i < n" for i
    using len qn s that by (simp add: Qpush_def NR_def)
  have g16: "G 16 i ?mem' = (if i = s then 1 else G 16 i mem)" if "i < n" for i
    using len qn s that by (simp add: Qpush_def NR_def)
  have ql': "qlist ?mem' = qlist mem @ [s]"
    using g17 g15 qn by (simp add: qlist_def)
  have ag: "agree k ?mem' mem" if "k < NR" "k \<notin> {15,16,17}" for k
    using len qn s that by (auto simp: Qpush_def NR_def)
  show W': "wf ?mem'"
  proof (rule wf_frame[OF W l' _ ag, where K="{15,16,17}"])
    show "\<forall>j<NR. ?mem' ! j = mem ! j" by (simp add: Qpush_def Sv_hdr)
    show "wf_Q ?mem'"
      using Q ql' g17 g16 qn s ns ql by (auto simp: wf_Q_def)
  qed auto
  show "aQ ?mem' = s # aQ mem" using aQ_wf[OF W'] ql' ql by simp
  show "aD ?mem' = aD mem" "aP ?mem' = aP mem" "aS ?mem' = aS mem" "aset ?mem' = aset mem"
    "aL ?mem' = aL mem" "aH ?mem' = aH mem" "aK ?mem' = aK mem" "aC ?mem' = aC mem" "aptr ?mem' = aptr mem"
    using ag by (auto intro!: aD_cong aP_cong aS_cong aset_cong aL_cong aH_cong aK_cong aC_cong aptr_cong
        simp: NR_def)
qed

lemma Qpop_eff:
  assumes W: "wf mem" and ne: "aQ mem \<noteq> []"
  shows "wf (Qpop mem)" "aQ (Qpop mem) = tl (aQ mem)"
    "aD (Qpop mem) = aD mem" "aP (Qpop mem) = aP mem" "aS (Qpop mem) = aS mem"
    "aset (Qpop mem) = aset mem" "aL (Qpop mem) = aL mem" "aH (Qpop mem) = aH mem"
    "aK (Qpop mem) = aK mem" "aC (Qpop mem) = aC mem" "aptr (Qpop mem) = aptr mem"
proof -
  have len: "length mem = msize n m'" using W by (simp add: wf_def)
  let ?q = "G 17 0 mem"
  have Q: "wf_Q mem" using W by (simp add: wf_def)
  have ql: "qlist mem = rev (aQ mem)" using aQ_wf[OF W] by simp
  have q0: "0 < ?q" "?q \<le> n" using aQ_len[OF W] ne Q by (auto simp: wf_Q_def simp flip: length_greater_0_conv)
  let ?u = "G 15 (?q - 1) mem"
  have "?u \<in> set (qlist mem)" using q0 by (auto simp: qlist_def intro!: image_eqI[where x="?q - 1"])
  then have un: "?u < n" using Q by (auto simp: wf_Q_def)
  have qsplit: "qlist mem = butlast (qlist mem) @ [?u]"
    using q0 by (cases ?q) (simp_all add: qlist_def)
  let ?mem' = "Qpop mem"
  have l': "length ?mem' = length mem" by (simp add: Qpop_def)
  have g17: "G 17 0 ?mem' = ?q - 1" using len q0 un by (simp add: Qpop_def NR_def)
  have g15: "G 15 i ?mem' = G 15 i mem" if "i < n" for i
    using len q0 un that by (simp add: Qpop_def NR_def)
  have g16: "G 16 i ?mem' = (if i = ?u then 0 else G 16 i mem)" if "i < n" for i
    using len q0 un that by (simp add: Qpop_def NR_def)
  have ql': "qlist ?mem' = butlast (qlist mem)"
  proof -
    obtain q' where q': "?q = Suc q'" using q0 by (cases ?q) auto
    have "qlist ?mem' = map (\<lambda>i. G 15 i ?mem') [0..<q']" using g17 q' by (simp add: qlist_def)
    also have "\<dots> = map (\<lambda>i. G 15 i mem) [0..<q']" using q' q0 by (intro map_cong HOL.refl g15) auto
    also have "\<dots> = butlast (qlist mem)" using q' by (simp add: qlist_def map_butlast[symmetric])
    finally show ?thesis .
  qed
  have ag: "agree k ?mem' mem" if "k < NR" "k \<notin> {15,16,17}" for k
    using len q0 un that by (auto simp: Qpop_def NR_def)
  have dq: "distinct (qlist mem)" using Q by (simp add: wf_Q_def)
  then have nu: "?u \<notin> set (butlast (qlist mem))" using qsplit by (metis distinct_append not_distinct_conv_prefix
        distinct.simps(2) distinct_singleton in_set_conv_decomp)
  show W': "wf ?mem'"
  proof (rule wf_frame[OF W l' _ ag, where K="{15,16,17}"])
    show "\<forall>j<NR. ?mem' ! j = mem ! j" by (simp add: Qpop_def Sv_hdr)
    show "wf_Q ?mem'"
      unfolding wf_Q_def
    proof (intro conjI allI impI)
      show "G 17 0 ?mem' \<le> n" using g17 q0 by simp
      show "set (qlist ?mem') \<subseteq> {..<n}" using Q ql' by (auto simp: wf_Q_def dest: in_set_butlastD)
      show "distinct (qlist ?mem')" using dq ql' by (simp add: distinct_butlast)
      fix s assume sn: "s < n"
      have "s \<in> set (qlist mem) \<longleftrightarrow> s \<in> set (butlast (qlist mem)) \<or> s = ?u"
        by (subst qsplit) auto
      then show "(G 16 s ?mem' \<noteq> 0) = (s \<in> set (qlist ?mem'))"
        using g16[OF sn] Q sn nu ql' by (auto simp: wf_Q_def)
    qed
  qed auto
  have rb: "rev (butlast (qlist mem)) = tl (rev (qlist mem))" by (subst (2) qsplit) simp
  show "aQ ?mem' = tl (aQ mem)" using aQ_wf[OF W'] ql' ql rb by simp
  show "aD ?mem' = aD mem" "aP ?mem' = aP mem" "aS ?mem' = aS mem" "aset ?mem' = aset mem"
    "aL ?mem' = aL mem" "aH ?mem' = aH mem" "aK ?mem' = aK mem" "aC ?mem' = aC mem" "aptr ?mem' = aptr mem"
    using ag by (auto intro!: aD_cong aP_cong aS_cong aset_cong aL_cong aH_cong aK_cong aC_cong aptr_cong
        simp: NR_def)
qed

subsection \<open>Plain writes\<close>

lemma aD_write:
  assumes "length mem = msize n m'" "s < n" "t < n"
  shows "aD (Sv 1 (s*n+t) b (Sv 0 (s*n+t) a mem)) = upd2 (aD mem) s t (if b = 0 then None else Some (a, b - 1))"
  using assms by (auto simp: aD_def NR_def intro!: ext)

lemma aK_write:
  assumes "length mem = msize n m'" "s < n" "t < n"
  shows "aK (Sv 10 (s*n+t) b (Sv 9 (s*n+t) a mem)) = upd2 (aK mem) s t (a, b - 1)"
  using assms by (auto simp: aK_def NR_def intro!: ext)

lemma aP_write: "length mem = msize n m' \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow>
    aP (Sv 2 (s*n+t) v mem) = upd2 (aP mem) s t v"
  by (auto simp: aP_def NR_def intro!: ext)

lemma aS_write: "length mem = msize n m' \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow>
    aS (Sv 3 (s*n+t) v mem) = upd2 (aS mem) s t v"
  by (auto simp: aS_def NR_def intro!: ext)

lemma aset_write: "length mem = msize n m' \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow>
    aset (Sv 4 (s*n+t) 1 mem) = upd2 (aset mem) s t True"
  by (auto simp: aset_def NR_def intro!: ext split: if_splits)

lemma aptr_write: "length mem = msize n m' \<Longrightarrow> e < m' \<Longrightarrow>
    aptr (Sv 21 e v mem) = (aptr mem)(e := v)"
  by (auto simp: aptr_def NR_def intro!: ext)

end

end
