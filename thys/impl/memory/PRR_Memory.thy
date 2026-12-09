section \<open>Concrete Memory Layout of PR\&R\<close>
theory PRR_Memory
  imports "PRR_Generic.PRR_Abstract"
begin

text \<open>
  The implementation keeps its whole state in a single array of 64-bit words.
  This theory fixes the layout of that array, defines the abstraction function
  to the abstract state @{typ "nat prr_state"}, and proves how the elementary
  operations of the implementation act on the abstract state.
\<close>

section \<open>Linked lists in arrays\<close>

text \<open>Pointers are encoded as \<open>Suc x\<close> for node \<open>x\<close>, \<open>0\<close> is nil.\<close>

fun list_segment :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "list_segment f h [] e \<longleftrightarrow> h = e"
| "list_segment f h (x # xs) e \<longleftrightarrow> h = Suc x \<and> list_segment f (f x) xs e"

fun prev_links :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "prev_links p a [] \<longleftrightarrow> True"
| "prev_links p a (x # xs) \<longleftrightarrow> p x = a \<and> prev_links p (Suc x) xs"

fun follow_links :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "follow_links f h 0 = []"
| "follow_links f h (Suc k) = (case h of 0 \<Rightarrow> [] | Suc x \<Rightarrow> x # follow_links f (f x) k)"

lemma list_segment_append: "list_segment f h (xs @ ys) e \<longleftrightarrow> (\<exists>c. list_segment f h xs c \<and> list_segment f c ys e)"
  by (induction xs arbitrary: h) auto

lemma list_segment_upd: "a \<notin> set xs \<Longrightarrow> list_segment (f(a := v)) h xs e \<longleftrightarrow> list_segment f h xs e"
  by (induction xs arbitrary: h) auto

lemma list_segment_cong: "(\<And>x. x \<in> set xs \<Longrightarrow> g x = f x) \<Longrightarrow> list_segment g h xs e \<longleftrightarrow> list_segment f h xs e"
  by (induction xs arbitrary: h) auto

lemma list_segment_nil_head: "list_segment f h xs 0 \<Longrightarrow> h = (case xs of [] \<Rightarrow> 0 | x # _ \<Rightarrow> Suc x)"
  by (cases xs) auto

lemma list_segment_det: "list_segment f h xs 0 \<Longrightarrow> list_segment f h ys 0 \<Longrightarrow> xs = ys"
proof (induction xs arbitrary: h ys)
  case Nil then show ?case by (cases ys) auto
next
  case (Cons x xs) then show ?case by (cases ys) auto
qed

lemma list_segment_follow_links: "list_segment f h xs 0 \<Longrightarrow> length xs \<le> k \<Longrightarrow> follow_links f h k = xs"
proof (induction xs arbitrary: h k)
  case Nil then show ?case by (cases k) auto
next
  case (Cons x xs) then show ?case by (cases k) auto
qed

lemma prev_links_upd: "a \<notin> set xs \<Longrightarrow> prev_links (p(a := v)) c xs \<longleftrightarrow> prev_links p c xs"
  by (induction xs arbitrary: c) auto

lemma prev_links_cong: "(\<And>x. x \<in> set xs \<Longrightarrow> g x = f x) \<Longrightarrow> prev_links g c xs \<longleftrightarrow> prev_links f c xs"
  by (induction xs arbitrary: c) auto

definition last_pointer :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "last_pointer a xs = (if xs = [] then a else Suc (last xs))"

lemma prev_links_append: "prev_links p a (xs @ ys) \<longleftrightarrow> prev_links p a xs \<and> prev_links p (last_pointer a xs) ys"
  by (induction xs arbitrary: a) (auto simp: last_pointer_def)

definition doubly_linked :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "doubly_linked f p h xs \<longleftrightarrow> list_segment f h xs 0 \<and> prev_links p 0 xs \<and> distinct xs"

lemma doubly_linked_cong:
  "(\<And>x. x \<in> set xs \<Longrightarrow> f' x = f x) \<Longrightarrow> (\<And>x. x \<in> set xs \<Longrightarrow> p' x = p x) \<Longrightarrow>
   doubly_linked f' p' h xs \<longleftrightarrow> doubly_linked f p h xs"
  unfolding doubly_linked_def using list_segment_cong prev_links_cong by metis

text \<open>Pushing a node in front.\<close>
definition doubly_linked_push_next :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "doubly_linked_push_next f h t = f(t := h)"
definition doubly_linked_push_prev :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "doubly_linked_push_prev p h t = (case h of 0 \<Rightarrow> p(t := 0) | Suc y \<Rightarrow> (p(t := 0))(y := Suc t))"

lemma doubly_linked_push:
  assumes "doubly_linked f p h xs" "t \<notin> set xs"
  shows "doubly_linked (doubly_linked_push_next f h t) (doubly_linked_push_prev p h t) (Suc t) (t # xs)"
proof (cases xs)
  case Nil
  then show ?thesis using assms by (auto simp: doubly_linked_def doubly_linked_push_next_def doubly_linked_push_prev_def)
next
  case (Cons y ys)
  have h: "h = Suc y" using assms(1) Cons by (auto simp: doubly_linked_def)
  have ty: "t \<noteq> y" "t \<notin> set ys" "y \<notin> set ys" using assms Cons by (auto simp: doubly_linked_def)
  have F: "list_segment (doubly_linked_push_next f h t) h xs 0" using assms list_segment_upd by (auto simp: doubly_linked_def doubly_linked_push_next_def)
  have P0: "prev_links p (Suc y) ys" using assms(1) Cons by (auto simp: doubly_linked_def)
  have "prev_links (doubly_linked_push_prev p h t) (Suc y) ys"
    using P0 ty by (simp add: doubly_linked_push_prev_def h prev_links_upd)
  then have P: "prev_links (doubly_linked_push_prev p h t) 0 (t # xs)"
    using ty by (simp add: Cons doubly_linked_push_prev_def h)
  show ?thesis using F P assms by (auto simp: doubly_linked_def doubly_linked_push_next_def)
qed

text \<open>Unlinking a node.\<close>
definition doubly_linked_remove_next :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "doubly_linked_remove_next f p t = (case p t of 0 \<Rightarrow> f | Suc x \<Rightarrow> f(x := f t))"
definition doubly_linked_remove_prev :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat)" where
  "doubly_linked_remove_prev f p t = (case f t of 0 \<Rightarrow> p | Suc y \<Rightarrow> p(y := p t))"
definition doubly_linked_remove_head :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "doubly_linked_remove_head f p h t = (case p t of 0 \<Rightarrow> f t | Suc _ \<Rightarrow> h)"

lemma doubly_linked_remove:
  assumes D: "doubly_linked f p h xs" and t: "t \<in> set xs"
  shows "doubly_linked (doubly_linked_remove_next f p t) (doubly_linked_remove_prev f p t) (doubly_linked_remove_head f p h t) (removeAll t xs)"
proof -
  obtain as bs where xs: "xs = as @ t # bs" using t by (metis split_list)
  have dist: "distinct xs" using D by (simp add: doubly_linked_def)
  then have nas: "t \<notin> set as" "t \<notin> set bs" "set as \<inter> set bs = {}" "distinct as" "distinct bs"
    by (auto simp: xs)
  have rem: "removeAll t xs = as @ bs" using nas by (simp add: xs)
  from D obtain c where c1: "list_segment f h as c" and c2: "list_segment f c (t # bs) 0"
    by (auto simp: doubly_linked_def xs list_segment_append)
  have ct: "c = Suc t" and ft: "list_segment f (f t) bs 0" using c2 by auto
  have P: "prev_links p 0 as" "p t = last_pointer 0 as" "prev_links p (Suc t) bs"
    using D by (auto simp: doubly_linked_def xs prev_links_append)
  have fbs: "f t = (case bs of [] \<Rightarrow> 0 | y # _ \<Rightarrow> Suc y)" using list_segment_nil_head[OF ft] .
  \<comment> \<open>forward chain\<close>
  have Fw: "list_segment (doubly_linked_remove_next f p t) (doubly_linked_remove_head f p h t) (as @ bs) 0"
  proof (cases "as = []")
    case True
    then have "p t = 0" using P by (simp add: last_pointer_def)
    then show ?thesis using True ft by (simp add: doubly_linked_remove_next_def doubly_linked_remove_head_def)
  next
    case False
    then obtain as' a where as: "as = as' @ [a]" by (metis rev_exhaust)
    have pt: "p t = Suc a" using P False by (simp add: last_pointer_def as)
    have na: "a \<notin> set as'" "a \<notin> set bs" using nas by (auto simp: as)
    have s1: "list_segment f h as' (Suc a)" using c1 ct by (auto simp: as list_segment_append)
    have "list_segment (f(a := f t)) h as' (Suc a)" using s1 na by (simp add: list_segment_upd)
    moreover have "list_segment (f(a := f t)) (f t) bs 0" using ft na by (simp add: list_segment_upd)
    ultimately show ?thesis by (auto simp: doubly_linked_remove_next_def doubly_linked_remove_head_def pt as list_segment_append)
  qed
  \<comment> \<open>backward chain\<close>
  have Bw: "prev_links (doubly_linked_remove_prev f p t) 0 (as @ bs)"
  proof (cases bs)
    case Nil
    then show ?thesis using P fbs by (simp add: doubly_linked_remove_prev_def)
  next
    case (Cons b bs')
    have nb: "b \<notin> set as" "b \<notin> set bs'" using nas by (auto simp: Cons)
    have fb: "f t = Suc b" using fbs Cons by simp
    have "prev_links (p(b := p t)) 0 as" using P(1) nb by (simp add: prev_links_upd)
    moreover have "prev_links (p(b := p t)) (Suc b) bs'" using P(3) nb by (simp add: Cons prev_links_upd)
    ultimately show ?thesis using P(2) by (simp add: doubly_linked_remove_prev_def fb prev_links_append Cons)
  qed
  show ?thesis unfolding doubly_linked_def rem using Fw Bw nas by auto
qed

lemma doubly_linked_hd: "doubly_linked f p h xs \<Longrightarrow> h = (case xs of [] \<Rightarrow> 0 | x # _ \<Rightarrow> Suc x)"
  by (auto simp: doubly_linked_def dest: list_segment_nil_head)

lemma doubly_linked_follow_links: "doubly_linked f p h xs \<Longrightarrow> length xs \<le> k \<Longrightarrow> follow_links f h k = xs"
  by (auto simp: doubly_linked_def intro: list_segment_follow_links)

lemma doubly_linked_set_bound: "doubly_linked f p h xs \<Longrightarrow> set xs \<subseteq> {..<n} \<Longrightarrow> length xs \<le> n"
  by (metis card_lessThan card_mono doubly_linked_def distinct_card finite_lessThan)

lemma doubly_linked_remove_hd:
  assumes "doubly_linked f p h (t # xs)"
  shows "doubly_linked_remove_head f p h t = f t" "removeAll t (t # xs) = xs"
  using assms by (auto simp: doubly_linked_def doubly_linked_remove_head_def removeAll_filter_not_eq filter_id_conv)


section \<open>Graphs in compressed sparse row form\<close>

definition csr_source :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "csr_source off j = (LEAST x. j < off ! Suc x)"

definition csr_edges :: "nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list" where
  "csr_edges off dst = map (\<lambda>j. (csr_source off j, dst ! j)) [0..<length dst]"

definition csr_weight :: "nat list \<Rightarrow> nat list \<Rightarrow> 'a::zero list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "csr_weight off dst wt x t = (if (x,t) \<in> set (csr_edges off dst)
     then wt ! (LEAST j. j < length dst \<and> csr_edges off dst ! j = (x,t)) else 0)"

definition max_weight :: "nat list \<Rightarrow> nat" where
  "max_weight wt = Max (insert 0 (set wt))"

text \<open>Region sizes of the memory array: 13 regions of size \<open>n\<^sup>2\<close>, four of
  size \<open>n\<close>, one cell, the offsets (\<open>n+1\<close>) and three regions of size \<open>m\<close>.\<close>
definition num_regions :: nat where "num_regions = 22"

definition region_size :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "region_size n m k = (if k < 13 then n * n else if k < 17 then n else if k = 17 then 1
     else if k = 18 then Suc n else m)"

definition region_base :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "region_base n m k = num_regions + (\<Sum>j<k. region_size n m j)"

definition memory_size :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "memory_size n m = region_base n m num_regions"

lemma region_base_Suc: "region_base n m (Suc k) = region_base n m k + region_size n m k"
  by (simp add: region_base_def)

lemma region_base_mono: "k \<le> k' \<Longrightarrow> region_base n m k \<le> region_base n m k'"
  unfolding region_base_def by (intro add_left_mono sum_mono2) auto

lemma region_base_disj:
  assumes "i < region_size n m k" "i' < region_size n m k'"
  shows "region_base n m k + i = region_base n m k' + i' \<longleftrightarrow> k = k' \<and> i = i'"
proof -
  have *: "region_base n m a + i < region_base n m b + j" if "a < b" "i < region_size n m a" for a b i j
  proof -
    have "region_base n m a + i < region_base n m (Suc a)" using that by (simp add: region_base_Suc)
    also have "\<dots> \<le> region_base n m b" using that by (intro region_base_mono) simp
    finally show ?thesis by simp
  qed
  show ?thesis using *[of k k' i i'] *[of k' k i' i] assms by (cases k k' rule: linorder_cases) auto
qed

lemma region_base_lt_memory_size: "k < num_regions \<Longrightarrow> i < region_size n m k \<Longrightarrow> region_base n m k + i < memory_size n m"
  unfolding memory_size_def using region_base_mono[of "Suc k" num_regions n m] by (simp add: region_base_Suc)

lemma region_base_ge_num_regions: "num_regions \<le> region_base n m k" by (simp add: region_base_def)

lemma region_base_vals:
  "region_base n m 0 = 22" "region_base n m 1 = 22 + n*n" "region_base n m 2 = 22 + 2*(n*n)"
  "region_base n m 3 = 22 + 3*(n*n)" "region_base n m 4 = 22 + 4*(n*n)" "region_base n m 5 = 22 + 5*(n*n)"
  "region_base n m 6 = 22 + 6*(n*n)" "region_base n m 7 = 22 + 7*(n*n)" "region_base n m 8 = 22 + 8*(n*n)"
  "region_base n m 9 = 22 + 9*(n*n)" "region_base n m 10 = 22 + 10*(n*n)" "region_base n m 11 = 22 + 11*(n*n)"
  "region_base n m 12 = 22 + 12*(n*n)" "region_base n m 13 = 22 + 13*(n*n)"
  "region_base n m 14 = 22 + 13*(n*n) + n" "region_base n m 15 = 22 + 13*(n*n) + 2*n"
  "region_base n m 16 = 22 + 13*(n*n) + 3*n" "region_base n m 17 = 22 + 13*(n*n) + 4*n"
  "region_base n m 18 = 23 + 13*(n*n) + 4*n" "region_base n m 19 = 24 + 13*(n*n) + 5*n"
  "region_base n m 20 = 24 + 13*(n*n) + 5*n + m" "region_base n m 21 = 24 + 13*(n*n) + 5*n + 2*m"
  "memory_size n m = 24 + 13*(n*n) + 5*n + 3*m"
  by (simp_all add: region_base_def memory_size_def num_regions_def region_size_def numeral_eq_Suc lessThan_Suc)

lemma region_size_vals:
  "k < 13 \<Longrightarrow> region_size n m k = n * n" "13 \<le> k \<Longrightarrow> k < 17 \<Longrightarrow> region_size n m k = n"
  "region_size n m 17 = 1" "region_size n m 18 = Suc n" "18 < k \<Longrightarrow> region_size n m k = m"
  by (auto simp: region_size_def)


section \<open>Bounds on distances\<close>

context prr_graph
begin

lemma edge_count_self[simp]: "edge_count s s = 0" by (simp add: edge_count_def)

lemma edge_count_card_aux:
  "reachable s v \<Longrightarrow> edge_count s v = k \<Longrightarrow>
    k \<le> card {z. reachable s z \<and> the (\<delta> s z) < the (\<delta> s v)}"
proof (induction k arbitrary: v)
  case 0 then show ?case by simp
next
  case (Suc k)
  have vs: "v \<noteq> s" using Suc.prems by auto
  let ?p = "tree_parent s v"
  have pp: "reachable s ?p" "edge_count s ?p = k" "the (\<delta> s ?p) < the (\<delta> s v)"
    using tree_parent_props[OF Suc.prems(1) vs] edge_count_tree_parent[OF Suc.prems(1) vs] Suc.prems(2)
      parent_candidate_less[OF tree_parent_candidate[OF Suc.prems(1) vs]] by auto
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

lemma edge_count_lt_n: assumes "s < n" "reachable s v" shows "edge_count s v < n"
proof -
  let ?A = "{z. reachable s z \<and> the (\<delta> s z) < the (\<delta> s v)}"
  have vn: "v < n" using reachable_V[OF assms(2)] assms(1) by auto
  have "?A \<subseteq> {..<n} - {v}" using assms(1) by (auto dest: reachable_V)
  then have "card ?A \<le> card ({..<n} - {v})" by (intro card_mono) auto
  also have "\<dots> = n - 1" using vn by simp
  finally show ?thesis using edge_count_card_aux[OF assms(2) HOL.refl] vn by linarith
qed

end

text \<open>The implementation uses natural-number weights.\<close>
locale prr_graph_nat = prr_graph n E w for n E and w :: "nat \<Rightarrow> nat \<Rightarrow> nat"
begin

lemma dist_le_edge_count:
  assumes W: "\<And>x t. (x,t) \<in> E \<Longrightarrow> w x t \<le> W"
  shows "reachable s v \<Longrightarrow> edge_count s v = k \<Longrightarrow> fst (the (\<delta> s v)) \<le> k * W"
proof (induction k arbitrary: v)
  case 0
  then have "the (\<delta> s v) = (fst (the (\<delta> s v)), 0)" by (simp add: edge_count_def prod_eq_iff)
  moreover have "v = s"
  proof (rule ccontr)
    assume "v \<noteq> s"
    then have "snd (the (\<delta> s v)) > 0" using delta_edge_count_pos reachable_delta[OF 0(1)] by fastforce
    then show False using 0 by (simp add: edge_count_def)
  qed
  ultimately show ?case by simp
next
  case (Suc k)
  have vs: "v \<noteq> s" using Suc.prems by auto
  let ?p = "tree_parent s v"
  note pp = tree_parent_props[OF Suc.prems(1) vs]
  have "edge_count s ?p = k" using edge_count_tree_parent[OF Suc.prems(1) vs] Suc.prems(2) by simp
  then have "fst (the (\<delta> s ?p)) \<le> k * W" using Suc.IH pp(2) by blast
  moreover have "w ?p v \<le> W" using W pp(1) .
  ultimately show ?case using pp(3) by (simp add: edge_dist_pair_def dist_pair_add_def)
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
    and size_ok: "memory_size n (length dst) < 2^62"
    and weight_ok: "Suc n * max_weight wt < 2^62"
begin

abbreviation "m' \<equiv> length dst"
abbreviation "es' \<equiv> csr_edges off dst"
abbreviation "w' \<equiv> csr_weight off dst wt"

lemma off_mono': "x \<le> y \<Longrightarrow> y \<le> n \<Longrightarrow> off ! x \<le> off ! y"
proof (induction y)
  case 0 then show ?case by simp
next
  case (Suc y) then show ?case using off_mono[of y] by (cases "x = Suc y") auto
qed

lemma off_le_m: "x \<le> n \<Longrightarrow> off ! x \<le> m'" using off_mono'[of x n] off_n by simp

lemma n_pos_of_edge: "j < m' \<Longrightarrow> 0 < n" using dst_V by fastforce

lemma source_ex: "j < m' \<Longrightarrow> \<exists>x. j < off ! Suc x"
  using off_n n_pos_of_edge[of j] by (intro exI[of _ "n - 1"]) simp

lemma source_props:
  assumes "j < m'"
  shows "csr_source off j < n" "off ! csr_source off j \<le> j" "j < off ! Suc (csr_source off j)"
proof -
  let ?x = "csr_source off j"
  have lt: "j < off ! Suc ?x" unfolding csr_source_def using LeastI_ex[OF source_ex[OF assms]] .
  show "j < off ! Suc ?x" by (fact lt)
  have le: "?x \<le> n - 1" unfolding csr_source_def
    using n_pos_of_edge[OF assms] off_n assms by (intro Least_le) simp
  then show xn: "?x < n" using n_pos_of_edge[OF assms] by simp
  show "off ! ?x \<le> j"
  proof (cases ?x)
    case 0 then show ?thesis using off_0 by simp
  next
    case (Suc y)
    have "\<not> j < off ! Suc y" using not_less_Least[of y "\<lambda>x. j < off ! Suc x"] Suc
      unfolding csr_source_def by simp
    then show ?thesis using Suc by simp
  qed
qed

lemma source_eqI:
  assumes "x < n" "off ! x \<le> j" "j < off ! Suc x"
  shows "csr_source off j = x"
proof -
  have jm: "j < m'" using assms off_le_m[of "Suc x"] by simp
  note S = source_props[OF jm]
  show ?thesis
  proof (rule ccontr)
    assume ne: "csr_source off j \<noteq> x"
    show False
    proof (cases "csr_source off j < x")
      case True
      then have "off ! Suc (csr_source off j) \<le> off ! x" using assms by (intro off_mono') auto
      then show False using S assms by simp
    next
      case False
      then have "Suc x \<le> csr_source off j" using ne by simp
      then have "off ! Suc x \<le> off ! csr_source off j" using S by (intro off_mono') auto
      then show False using S assms by simp
    qed
  qed
qed

lemma source_iff: "j < m' \<Longrightarrow> x < n \<Longrightarrow> csr_source off j = x \<longleftrightarrow> off ! x \<le> j \<and> j < off ! Suc x"
  using source_eqI source_props by blast

lemma length_es'[simp]: "length es' = m'" by (simp add: csr_edges_def)

lemma es'_nth: "j < m' \<Longrightarrow> es' ! j = (csr_source off j, dst ! j)"
  by (simp add: csr_edges_def)

lemma es'_V: "(x,t) \<in> set es' \<Longrightarrow> x < n \<and> t < n"
  by (auto simp: csr_edges_def dst_V source_props)

lemma csr_weight_nth: assumes "j < m'" shows "w' (csr_source off j) (dst ! j) = wt ! j"
proof -
  have inset: "(csr_source off j, dst ! j) \<in> set es'" using assms by (auto simp: csr_edges_def)
  have "(LEAST i. i < m' \<and> es' ! i = (csr_source off j, dst ! j)) = j"
  proof (rule Least_equality)
    show "j < m' \<and> es' ! j = (csr_source off j, dst ! j)" using assms es'_nth by simp
  next
    fix y assume "y < m' \<and> es' ! y = (csr_source off j, dst ! j)"
    then have "es' ! y = es' ! j" "y < m'" using es'_nth assms by auto
    then show "j \<le> y" using nth_eq_iff_index_eq[OF csr_distinct] assms by simp
  qed
  then show ?thesis using inset by (simp add: csr_weight_def)
qed

lemma wt_le_max_weight: "j < m' \<Longrightarrow> wt ! j \<le> max_weight wt"
  unfolding max_weight_def using wt_len by (intro Max_ge) auto

lemma w'_le_max_weight: "(x,t) \<in> set es' \<Longrightarrow> w' x t \<le> max_weight wt"
proof -
  assume "(x,t) \<in> set es'"
  then obtain j where "j < m'" "es' ! j = (x,t)" by (auto simp: in_set_conv_nth)
  then show ?thesis using csr_weight_nth[of j] es'_nth[of j] wt_le_max_weight[of j] by simp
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

lemma out_neighbors_csr: "x < n \<Longrightarrow> out_neighbors x = map ((!) dst) [off ! x..<off ! Suc x]"
proof -
  assume xn: "x < n"
  have "filter (\<lambda>e. fst e = x) es' = map (\<lambda>j. (csr_source off j, dst ! j)) (filter (\<lambda>j. csr_source off j = x) [0..<m'])"
    by (simp add: csr_edges_def filter_map comp_def)
  also have "filter (\<lambda>j. csr_source off j = x) [0..<m'] = filter (\<lambda>j. off ! x \<le> j \<and> j < off ! Suc x) [0..<m']"
    using source_iff xn by (intro filter_cong) auto
  also have "\<dots> = [off ! x..<off ! Suc x]"
    using xn off_mono off_le_m by (intro filter_upt_interval) auto
  finally show ?thesis by (simp add: out_neighbors_def comp_def)
qed

lemma out_degree_csr: "x < n \<Longrightarrow> out_degree x = off ! Suc x - off ! x"
  by (simp add: out_neighbors_csr)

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
  shows "a \<le> (n - 1) * max_weight wt" "b \<le> n - 1"
proof -
  have r: "reachable s v" using assms by (simp add: reachable_iff)
  have h: "edge_count s v \<le> n - 1" using edge_count_lt_n[OF assms(1) r] by simp
  have "a \<le> edge_count s v * max_weight wt"
    using dist_le_edge_count[OF w'_le_max_weight r HOL.refl] assms by simp
  also have "\<dots> \<le> (n - 1) * max_weight wt" using h by simp
  finally show "a \<le> (n - 1) * max_weight wt" .
  show "b \<le> n - 1" using h assms by (simp add: edge_count_def)
qed

end


section \<open>The memory array\<close>

context prr_csr
begin

definition region_get :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "region_get k i mem = mem ! (region_base n m' k + i)"

definition region_set :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "region_set k i v mem = mem[region_base n m' k + i := v]"

lemma length_region_set[simp]: "length (region_set k i v mem) = length mem"
  by (simp add: region_set_def)

lemma region_get_region_set:
  assumes "length mem = memory_size n m'" "k < num_regions" "k' < num_regions" "i < region_size n m' k" "i' < region_size n m' k'"
  shows "region_get k i (region_set k' i' v mem) = (if k = k' \<and> i = i' then v else region_get k i mem)"
  using assms region_base_disj[of i n m' k i' k'] region_base_lt_memory_size[of k' i' n m']
  by (auto simp: region_get_def region_set_def nth_list_update)

lemma region_set_header: "j < num_regions \<Longrightarrow> region_set k i v mem ! j = mem ! j"
  using region_base_ge_num_regions[of n m' k] by (simp add: region_set_def nth_list_update)

lemma matrix_index_lt[simp]: "s < n \<Longrightarrow> t < n \<Longrightarrow> s * n + t < n * n"
proof -
  assume "s < n" "t < n"
  then have "s * n + t < s * n + n" by simp
  also have "\<dots> = Suc s * n" by simp
  also have "\<dots> \<le> n * n" by (rule mult_le_mono1) (use \<open>s < n\<close> in simp)
  finally show ?thesis .
qed

lemma matrix_index_inj[simp]: "t < n \<Longrightarrow> t' < n \<Longrightarrow> s * n + t = s' * n + t' \<longleftrightarrow> s = s' \<and> t = t'"
proof -
  assume tn: "t < n" "t' < n"
  { assume eq: "s * n + t = s' * n + t'"
    have "(s * n + t) div n = s" "(s' * n + t') div n = s'" using tn by auto
    then have "s = s'" using eq by simp
    then have "t = t'" using eq by simp
    note \<open>s = s'\<close> this }
  then show ?thesis by auto
qed

lemma region_size_simps[simp]:
  "region_size n m' 0 = n*n" "region_size n m' 1 = n*n" "region_size n m' 2 = n*n" "region_size n m' 3 = n*n"
  "region_size n m' 4 = n*n" "region_size n m' 5 = n*n" "region_size n m' 6 = n*n" "region_size n m' 7 = n*n"
  "region_size n m' 8 = n*n" "region_size n m' 9 = n*n" "region_size n m' 10 = n*n" "region_size n m' 11 = n*n"
  "region_size n m' 12 = n*n" "region_size n m' 13 = n" "region_size n m' 14 = n" "region_size n m' 15 = n"
  "region_size n m' 16 = n" "region_size n m' 17 = 1" "region_size n m' 18 = Suc n" "region_size n m' 19 = m'"
  "region_size n m' 20 = m'" "region_size n m' 21 = m'" "region_size n m' (Suc 0) = n*n"
  by (simp_all add: region_size_def)

lemma num_regions_simps[simp]: "(k::nat) < 22 \<Longrightarrow> k < num_regions" by (simp add: num_regions_def)

text \<open>Guarded row access, used for the linked lists.\<close>
definition region_row :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "region_row k s mem = (\<lambda>t. if t < n then region_get k (s * n + t) mem else 0)"

definition alpha_distance :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat dist_pair option" where
  "alpha_distance mem = (\<lambda>s t. if s < n \<and> t < n \<and> region_get 1 (s*n+t) mem \<noteq> 0
                then Some (region_get 0 (s*n+t) mem, region_get 1 (s*n+t) mem - 1) else None)"
definition alpha_parent :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "alpha_parent mem = (\<lambda>s t. if s < n \<and> t < n then region_get 2 (s*n+t) mem else 0)"
definition alpha_first_hop :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "alpha_first_hop mem = (\<lambda>s t. if s < n \<and> t < n then region_get 3 (s*n+t) mem else 0)"
definition alpha_settled :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "alpha_settled mem = (\<lambda>s t. s < n \<and> t < n \<and> region_get 4 (s*n+t) mem \<noteq> 0)"
definition alpha_settled_order :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "alpha_settled_order mem = (\<lambda>s. if s < n then map (\<lambda>j. region_get 5 (s*n+j) mem) [0..<min n (region_get 13 s mem)] else [])"
definition alpha_stack :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "alpha_stack mem = (\<lambda>s. if s < n then follow_links (region_row 6 s mem) (region_get 14 s mem) n else [])"
definition alpha_stack_key :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat dist_pair" where
  "alpha_stack_key mem = (\<lambda>s t. if s < n \<and> t < n then (region_get 9 (s*n+t) mem, region_get 10 (s*n+t) mem - 1) else (0,0))"
definition alpha_sources_via :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "alpha_sources_via mem = (\<lambda>x u. if x < n \<and> u < n then follow_links (region_row 12 x mem) (region_get 11 (x*n+u) mem) n else [])"
definition alpha_edge_pointer :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "alpha_edge_pointer mem = (\<lambda>e. if e < m' then region_get 21 e mem else 0)"
definition alpha_queue :: "nat list \<Rightarrow> nat list" where
  "alpha_queue mem = rev (map (\<lambda>i. region_get 15 i mem) [0..<min n (region_get 17 0 mem)])"

definition alpha :: "nat list \<Rightarrow> nat prr_state" where
  "alpha mem = \<lparr> distance = alpha_distance mem, parent = alpha_parent mem, first_hop = alpha_first_hop mem, settled = alpha_settled mem, settled_order = alpha_settled_order mem,
     stack = alpha_stack mem, stack_key = alpha_stack_key mem, sources_via = alpha_sources_via mem, edge_pointer = alpha_edge_pointer mem, queue = alpha_queue mem \<rparr>"

lemma alpha_sel[simp]:
  "distance (alpha mem) = alpha_distance mem" "parent (alpha mem) = alpha_parent mem" "first_hop (alpha mem) = alpha_first_hop mem"
  "settled (alpha mem) = alpha_settled mem" "settled_order (alpha mem) = alpha_settled_order mem" "stack (alpha mem) = alpha_stack mem"
  "stack_key (alpha mem) = alpha_stack_key mem" "sources_via (alpha mem) = alpha_sources_via mem" "edge_pointer (alpha mem) = alpha_edge_pointer mem"
  "queue (alpha mem) = alpha_queue mem"
  by (simp_all add: alpha_def)

lemmas alpha_defs = alpha_def alpha_distance_def alpha_parent_def alpha_first_hop_def alpha_settled_def alpha_settled_order_def alpha_stack_def alpha_stack_key_def alpha_sources_via_def alpha_edge_pointer_def alpha_queue_def

definition well_formed_stack :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "well_formed_stack mem s xs \<longleftrightarrow> doubly_linked (region_row 6 s mem) (region_row 7 s mem) (region_get 14 s mem) xs \<and> set xs \<subseteq> {..<n}
     \<and> (\<forall>t<n. region_get 8 (s*n+t) mem \<noteq> 0 \<longleftrightarrow> t \<in> set xs)"

definition well_formed_sources_via :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "well_formed_sources_via mem x u ys \<longleftrightarrow> list_segment (region_row 12 x mem) (region_get 11 (x*n+u) mem) ys 0 \<and> distinct ys \<and> set ys \<subseteq> {..<n}"

definition well_formed_graph :: "nat list \<Rightarrow> bool" where
  "well_formed_graph mem \<longleftrightarrow> (\<forall>x\<le>n. region_get 18 x mem = off ! x) \<and> (\<forall>j<m'. region_get 19 j mem = dst ! j \<and> region_get 20 j mem = wt ! j)"

definition well_formed_parent_first_hop :: "nat list \<Rightarrow> bool" where
  "well_formed_parent_first_hop mem \<longleftrightarrow> (\<forall>s<n. \<forall>t<n. region_get 2 (s*n+t) mem < n \<and> region_get 3 (s*n+t) mem < n) \<and> (\<forall>e<m'. region_get 21 e mem \<le> n)"

definition well_formed_settled_order :: "nat list \<Rightarrow> bool" where
  "well_formed_settled_order mem \<longleftrightarrow> (\<forall>s<n. region_get 13 s mem \<le> n \<and> (\<forall>j < region_get 13 s mem. region_get 5 (s*n+j) mem < n))"

definition queue_list :: "nat list \<Rightarrow> nat list" where
  "queue_list mem = map (\<lambda>i. region_get 15 i mem) [0..<region_get 17 0 mem]"

definition well_formed_queue :: "nat list \<Rightarrow> bool" where
  "well_formed_queue mem \<longleftrightarrow> region_get 17 0 mem \<le> n \<and> set (queue_list mem) \<subseteq> {..<n} \<and> distinct (queue_list mem)
     \<and> (\<forall>s<n. region_get 16 s mem \<noteq> 0 \<longleftrightarrow> s \<in> set (queue_list mem))"

definition well_formed_memory :: "nat list \<Rightarrow> bool" where
  "well_formed_memory mem \<longleftrightarrow> length mem = memory_size n m' \<and> (\<forall>k<num_regions. mem ! k = region_base n m' k)
     \<and> well_formed_graph mem \<and> well_formed_parent_first_hop mem \<and> well_formed_settled_order mem
     \<and> (\<forall>s<n. \<exists>xs. well_formed_stack mem s xs)
     \<and> (\<forall>x<n. \<forall>u<n. \<exists>ys. well_formed_sources_via mem x u ys)
     \<and> well_formed_queue mem"

lemma well_formed_memory_len: "well_formed_memory mem \<Longrightarrow> length mem = memory_size n m'" by (simp add: well_formed_memory_def)
lemma well_formed_memory_header: "well_formed_memory mem \<Longrightarrow> k < num_regions \<Longrightarrow> mem ! k = region_base n m' k" by (simp add: well_formed_memory_def)

lemma well_formed_stack_alpha:
  assumes "well_formed_memory mem" "s < n"
  shows "well_formed_stack mem s (stack (alpha mem) s)"
proof -
  obtain xs where X: "well_formed_stack mem s xs" using assms by (auto simp: well_formed_memory_def)
  have "length xs \<le> n" using X by (auto simp: well_formed_stack_def intro: doubly_linked_set_bound)
  then have "follow_links (region_row 6 s mem) (region_get 14 s mem) n = xs" using X by (auto simp: well_formed_stack_def intro: doubly_linked_follow_links)
  then show ?thesis using X assms by (simp add: alpha_defs)
qed

lemma well_formed_sources_via_alpha:
  assumes "well_formed_memory mem" "x < n" "u < n"
  shows "well_formed_sources_via mem x u (sources_via (alpha mem) x u)"
proof -
  obtain ys where X: "well_formed_sources_via mem x u ys" using assms unfolding well_formed_memory_def by blast
  have "length ys \<le> n" using X
    by (metis card_lessThan card_mono distinct_card finite_lessThan well_formed_sources_via_def)
  then have "follow_links (region_row 12 x mem) (region_get 11 (x*n+u) mem) n = ys" using X by (auto simp: well_formed_sources_via_def intro: list_segment_follow_links)
  then show ?thesis using X assms by (simp add: alpha_defs)
qed

lemma well_formed_stack_unique: "well_formed_stack mem s xs \<Longrightarrow> well_formed_stack mem s ys \<Longrightarrow> xs = ys"
  by (auto simp: well_formed_stack_def doubly_linked_def intro: list_segment_det)

lemma well_formed_stack_iff: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> well_formed_stack mem s xs \<longleftrightarrow> xs = stack (alpha mem) s"
  using well_formed_stack_alpha well_formed_stack_unique by blast

lemma well_formed_sources_via_iff: "well_formed_memory mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> well_formed_sources_via mem x u ys \<longleftrightarrow> ys = sources_via (alpha mem) x u"
  using well_formed_sources_via_alpha by (metis list_segment_det well_formed_sources_via_def)

lemma alpha_queue_well_formed_memory: "well_formed_memory mem \<Longrightarrow> alpha_queue mem = rev (queue_list mem)"
  by (simp add: alpha_defs well_formed_memory_def well_formed_queue_def queue_list_def min_absorb2)

lemma alpha_simps:
  "s < n \<Longrightarrow> t < n \<Longrightarrow> alpha_distance mem s t = (if region_get 1 (s*n+t) mem \<noteq> 0
      then Some (region_get 0 (s*n+t) mem, region_get 1 (s*n+t) mem - 1) else None)"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> alpha_parent mem s t = region_get 2 (s*n+t) mem"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> alpha_first_hop mem s t = region_get 3 (s*n+t) mem"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> alpha_settled mem s t \<longleftrightarrow> region_get 4 (s*n+t) mem \<noteq> 0"
  "s < n \<Longrightarrow> alpha_settled_order mem s = map (\<lambda>j. region_get 5 (s*n+j) mem) [0..<min n (region_get 13 s mem)]"
  "s < n \<Longrightarrow> t < n \<Longrightarrow> alpha_stack_key mem s t = (region_get 9 (s*n+t) mem, region_get 10 (s*n+t) mem - 1)"
  "e < m' \<Longrightarrow> alpha_edge_pointer mem e = region_get 21 e mem"
  by (simp_all add: alpha_defs)

lemma alpha_out_of_range:
  "\<not> s < n \<Longrightarrow> alpha_distance mem s t = None" "\<not> t < n \<Longrightarrow> alpha_distance mem s t = None"
  "\<not> s < n \<Longrightarrow> alpha_settled mem s t = False" "\<not> t < n \<Longrightarrow> alpha_settled mem s t = False"
  "\<not> s < n \<Longrightarrow> alpha_settled_order mem s = []" "\<not> s < n \<Longrightarrow> alpha_stack mem s = []"
  by (simp_all add: alpha_defs)

end


section \<open>Updates of the memory and their abstract effect\<close>

context prr_csr
begin

definition region_agrees :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "region_agrees k mem' mem \<longleftrightarrow> (\<forall>i < region_size n m' k. region_get k i mem' = region_get k i mem)"

lemma region_agrees_refl[simp]: "region_agrees k mem mem" by (simp add: region_agrees_def)

lemma region_agrees_region_set[simp]:
  "length mem = memory_size n m' \<Longrightarrow> k < num_regions \<Longrightarrow> k' < num_regions \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i' < region_size n m' k'
   \<Longrightarrow> region_agrees k (region_set k' i' v mem) mem"
  by (simp add: region_agrees_def region_get_region_set)

lemma agreeD: "region_agrees k mem' mem \<Longrightarrow> i < region_size n m' k \<Longrightarrow> region_get k i mem' = region_get k i mem"
  by (simp add: region_agrees_def)

lemma region_agrees_region_row: "region_agrees k mem' mem \<Longrightarrow> k < 13 \<Longrightarrow> s < n \<Longrightarrow> region_row k s mem' = region_row k s mem"
  by (auto simp: region_row_def region_agrees_def region_size_def intro!: ext)

lemma region_agrees_trans: "region_agrees k m1 m2 \<Longrightarrow> region_agrees k m2 m3 \<Longrightarrow> region_agrees k m1 m3"
  by (simp add: region_agrees_def)

lemma region_agrees_sq: "region_agrees k mem' mem \<Longrightarrow> k < 13 \<Longrightarrow> s < n \<Longrightarrow> t < n
   \<Longrightarrow> region_get k (s*n+t) mem' = region_get k (s*n+t) mem"
  by (rule agreeD) (auto simp: region_size_def)

lemma alpha_distance_cong: assumes "region_agrees 0 mem' mem" "region_agrees 1 mem' mem" shows "alpha_distance mem' = alpha_distance mem"
proof (intro ext)
  fix s t
  show "alpha_distance mem' s t = alpha_distance mem s t"
  proof (cases "s < n \<and> t < n")
    case True
    then show ?thesis unfolding alpha_distance_def using region_agrees_sq[OF assms(1)] region_agrees_sq[OF assms(2)] by auto
  qed (auto simp: alpha_distance_def)
qed

lemma alpha_parent_cong: assumes "region_agrees 2 mem' mem" shows "alpha_parent mem' = alpha_parent mem"
  by (intro ext) (auto simp: alpha_parent_def region_agrees_sq[OF assms(1)])

lemma alpha_first_hop_cong: assumes "region_agrees 3 mem' mem" shows "alpha_first_hop mem' = alpha_first_hop mem"
  by (intro ext) (auto simp: alpha_first_hop_def region_agrees_sq[OF assms(1)])

lemma alpha_settled_cong: assumes "region_agrees 4 mem' mem" shows "alpha_settled mem' = alpha_settled mem"
  by (intro ext) (auto simp: alpha_settled_def region_agrees_sq[OF assms(1)])

lemma alpha_stack_key_cong: assumes "region_agrees 9 mem' mem" "region_agrees 10 mem' mem" shows "alpha_stack_key mem' = alpha_stack_key mem"
  by (intro ext) (auto simp: alpha_stack_key_def region_agrees_sq[OF assms(1)] region_agrees_sq[OF assms(2)])

lemma alpha_settled_order_cong: "region_agrees 5 mem' mem \<Longrightarrow> region_agrees 13 mem' mem \<Longrightarrow> alpha_settled_order mem' = alpha_settled_order mem"
proof (rule ext)
  fix s assume A: "region_agrees 5 mem' mem" "region_agrees 13 mem' mem"
  show "alpha_settled_order mem' s = alpha_settled_order mem s"
  proof (cases "s < n")
    case True
    then have "region_get 13 s mem' = region_get 13 s mem" using agreeD[OF A(2)] by simp
    moreover have "region_get 5 (s*n+j) mem' = region_get 5 (s*n+j) mem" if "j < n" for j
      using agreeD[OF A(1)] that True by simp
    ultimately show ?thesis using True by (simp add: alpha_defs)
  qed (simp add: alpha_defs)
qed

lemma alpha_stack_cong: assumes "region_agrees 6 mem' mem" "region_agrees 14 mem' mem" shows "alpha_stack mem' = alpha_stack mem"
  by (intro ext) (auto simp: alpha_stack_def region_agrees_region_row[OF assms(1)] agreeD[OF assms(2)])

lemma alpha_sources_via_cong: assumes "region_agrees 11 mem' mem" "region_agrees 12 mem' mem" shows "alpha_sources_via mem' = alpha_sources_via mem"
  by (intro ext) (auto simp: alpha_sources_via_def region_agrees_region_row[OF assms(2)] region_agrees_sq[OF assms(1)])

lemma alpha_edge_pointer_cong: assumes "region_agrees 21 mem' mem" shows "alpha_edge_pointer mem' = alpha_edge_pointer mem"
  by (intro ext) (auto simp: alpha_edge_pointer_def agreeD[OF assms(1)])

lemma alpha_queue_cong: "region_agrees 15 mem' mem \<Longrightarrow> region_agrees 17 mem' mem \<Longrightarrow> alpha_queue mem' = alpha_queue mem"
proof -
  assume A: "region_agrees 15 mem' mem" "region_agrees 17 mem' mem"
  have "region_get 17 0 mem' = region_get 17 0 mem" using agreeD[OF A(2)] by simp
  moreover have "region_get 15 i mem' = region_get 15 i mem" if "i < n" for i using agreeD[OF A(1)] that by simp
  ultimately show ?thesis by (simp add: alpha_defs)
qed

lemma region_agrees_region_set_iff[simp]:
  "length mem = memory_size n m' \<Longrightarrow> k < num_regions \<Longrightarrow> k' < num_regions \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i' < region_size n m' k'
   \<Longrightarrow> region_agrees k (region_set k' i' v mem) mem2 \<longleftrightarrow> region_agrees k mem mem2"
  by (auto simp: region_agrees_def region_get_region_set)

lemma a_region_set[simp]:
  assumes "length mem = memory_size n m'" "k < num_regions" "i < region_size n m' k"
  shows "k \<notin> {0,1} \<Longrightarrow> alpha_distance (region_set k i v mem) = alpha_distance mem"
    "k \<noteq> 2 \<Longrightarrow> alpha_parent (region_set k i v mem) = alpha_parent mem"
    "k \<noteq> 3 \<Longrightarrow> alpha_first_hop (region_set k i v mem) = alpha_first_hop mem"
    "k \<noteq> 4 \<Longrightarrow> alpha_settled (region_set k i v mem) = alpha_settled mem"
    "k \<notin> {5,13} \<Longrightarrow> alpha_settled_order (region_set k i v mem) = alpha_settled_order mem"
    "k \<notin> {6,14} \<Longrightarrow> alpha_stack (region_set k i v mem) = alpha_stack mem"
    "k \<notin> {9,10} \<Longrightarrow> alpha_stack_key (region_set k i v mem) = alpha_stack_key mem"
    "k \<notin> {11,12} \<Longrightarrow> alpha_sources_via (region_set k i v mem) = alpha_sources_via mem"
    "k \<noteq> 21 \<Longrightarrow> alpha_edge_pointer (region_set k i v mem) = alpha_edge_pointer mem"
    "k \<notin> {15,17} \<Longrightarrow> alpha_queue (region_set k i v mem) = alpha_queue mem"
  using assms by (auto intro!: alpha_distance_cong alpha_parent_cong alpha_first_hop_cong alpha_settled_cong alpha_settled_order_cong alpha_stack_cong alpha_stack_key_cong
      alpha_sources_via_cong alpha_edge_pointer_cong alpha_queue_cong simp: num_regions_def)

lemma region_get_region_set_other[simp]:
  "length mem = memory_size n m' \<Longrightarrow> k < num_regions \<Longrightarrow> k' < num_regions \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i < region_size n m' k \<Longrightarrow> i' < region_size n m' k'
   \<Longrightarrow> region_get k i (region_set k' i' v mem) = region_get k i mem"
  by (simp add: region_get_region_set)

lemma region_get_region_set_same[simp]:
  "length mem = memory_size n m' \<Longrightarrow> k < num_regions \<Longrightarrow> i < region_size n m' k \<Longrightarrow> i' < region_size n m' k
   \<Longrightarrow> region_get k i (region_set k i' v mem) = (if i = i' then v else region_get k i mem)"
  by (simp add: region_get_region_set)

lemma well_formed_stack_cong:
  assumes "s < n" "region_agrees 6 mem' mem" "region_agrees 7 mem' mem" "region_agrees 8 mem' mem" "region_agrees 14 mem' mem"
  shows "well_formed_stack mem' s xs \<longleftrightarrow> well_formed_stack mem s xs"
proof -
  have "region_get 14 s mem' = region_get 14 s mem" "\<forall>t<n. region_get 8 (s*n+t) mem' = region_get 8 (s*n+t) mem"
    using assms(1) by (auto simp: agreeD[OF assms(5)] region_agrees_sq[OF assms(4)])
  then show ?thesis using assms by (simp add: well_formed_stack_def region_agrees_region_row)
qed

lemma well_formed_sources_via_cong:
  assumes "x < n" "u < n" "region_agrees 11 mem' mem" "region_agrees 12 mem' mem"
  shows "well_formed_sources_via mem' x u ys \<longleftrightarrow> well_formed_sources_via mem x u ys"
proof -
  have "region_get 11 (x*n+u) mem' = region_get 11 (x*n+u) mem" using assms(1,2) by (simp add: region_agrees_sq[OF assms(3)])
  then show ?thesis using assms by (simp add: well_formed_sources_via_def region_agrees_region_row)
qed

lemma well_formed_graph_cong:
  assumes "region_agrees 18 mem' mem" "region_agrees 19 mem' mem" "region_agrees 20 mem' mem" shows "well_formed_graph mem' = well_formed_graph mem"
  by (auto simp: well_formed_graph_def agreeD[OF assms(1)] agreeD[OF assms(2)] agreeD[OF assms(3)] less_Suc_eq_le)

lemma well_formed_parent_first_hop_cong:
  assumes "region_agrees 2 mem' mem" "region_agrees 3 mem' mem" "region_agrees 21 mem' mem" shows "well_formed_parent_first_hop mem' = well_formed_parent_first_hop mem"
  by (auto simp: well_formed_parent_first_hop_def region_agrees_sq[OF assms(1)] region_agrees_sq[OF assms(2)] agreeD[OF assms(3)])

lemma well_formed_settled_order_cong:
  assumes A: "region_agrees 5 mem' mem" "region_agrees 13 mem' mem" shows "well_formed_settled_order mem' = well_formed_settled_order mem"
proof -
  have region_row: "(region_get 13 s mem' \<le> n \<and> (\<forall>j < region_get 13 s mem'. region_get 5 (s*n+j) mem' < n))
      \<longleftrightarrow> (region_get 13 s mem \<le> n \<and> (\<forall>j < region_get 13 s mem. region_get 5 (s*n+j) mem < n))" if s: "s < n" for s
  proof -
    have e: "region_get 13 s mem' = region_get 13 s mem" using agreeD[OF A(2)] s by simp
    have f: "region_get 5 (s*n+j) mem' = region_get 5 (s*n+j) mem" if "region_get 13 s mem \<le> n" "j < region_get 13 s mem" for j
      using region_agrees_sq[OF A(1) _ s, of j] that by simp
    show ?thesis unfolding e using f by auto
  qed
  show ?thesis unfolding well_formed_settled_order_def using region_row by auto
qed

lemma queue_list_cong:
  assumes "region_agrees 15 mem' mem" "region_agrees 17 mem' mem" "region_get 17 0 mem \<le> n" shows "queue_list mem' = queue_list mem"
  using assms(3) by (auto simp: queue_list_def agreeD[OF assms(1)] agreeD[OF assms(2)])

lemma well_formed_queue_cong: "region_agrees 15 mem' mem \<Longrightarrow> region_agrees 16 mem' mem \<Longrightarrow> region_agrees 17 mem' mem \<Longrightarrow> well_formed_queue mem = well_formed_queue mem'"
proof -
  assume A: "region_agrees 15 mem' mem" "region_agrees 16 mem' mem" "region_agrees 17 mem' mem"
  have 17: "region_get 17 0 mem' = region_get 17 0 mem" using agreeD[OF A(3)] by simp
  have 16: "region_get 16 s mem' = region_get 16 s mem" if "s < n" for s using agreeD[OF A(2)] that by simp
  show ?thesis
  proof (cases "region_get 17 0 mem \<le> n")
    case True
    then show ?thesis using queue_list_cong[OF A(1,3) True] 17 16 by (simp add: well_formed_queue_def)
  next
    case False
    then show ?thesis using 17 by (simp add: well_formed_queue_def)
  qed
qed

text \<open>A frame lemma for well-formedness: the new memory agrees with the old one
  outside of the regions \<open>K\<close>, and the invariants of the touched regions are
  re-established.\<close>
lemma well_formed_memory_frame:
  assumes W: "well_formed_memory mem" and len: "length mem' = length mem" and header_ok: "\<forall>j<num_regions. mem' ! j = mem ! j"
    and ag: "\<And>k. k < num_regions \<Longrightarrow> k \<notin> K \<Longrightarrow> region_agrees k mem' mem"
    and K: "K \<inter> {18,19,20} = {}"
    and PS: "K \<inter> {2,3,21} \<noteq> {} \<Longrightarrow> well_formed_parent_first_hop mem'"
    and L: "K \<inter> {5,13} \<noteq> {} \<Longrightarrow> well_formed_settled_order mem'"
    and H: "K \<inter> {6,7,8,14} \<noteq> {} \<Longrightarrow> \<forall>s<n. \<exists>xs. well_formed_stack mem' s xs"
    and C: "K \<inter> {11,12} \<noteq> {} \<Longrightarrow> \<forall>x<n. \<forall>u<n. \<exists>ys. well_formed_sources_via mem' x u ys"
    and Q: "K \<inter> {15,16,17} \<noteq> {} \<Longrightarrow> well_formed_queue mem'"
  shows "well_formed_memory mem'"
proof -
  have a: "region_agrees k mem' mem" if "k < 22" "k \<notin> K" for k
    using ag[of k] that by (simp add: num_regions_def)
  have region_get: "well_formed_graph mem'"
  proof -
    have "region_agrees 18 mem' mem" "region_agrees 19 mem' mem" "region_agrees 20 mem' mem" using K by (auto intro!: a)
    then show ?thesis using W by (simp add: well_formed_memory_def well_formed_graph_cong[of mem' mem])
  qed
  have PS': "well_formed_parent_first_hop mem'"
  proof (cases "K \<inter> {2,3,21} = {}")
    case True
    then have "region_agrees 2 mem' mem" "region_agrees 3 mem' mem" "region_agrees 21 mem' mem" by (auto intro!: a)
    then show ?thesis using W by (simp add: well_formed_memory_def well_formed_parent_first_hop_cong[of mem' mem])
  qed (use PS in blast)
  have L': "well_formed_settled_order mem'"
  proof (cases "K \<inter> {5,13} = {}")
    case True
    then have "region_agrees 5 mem' mem" "region_agrees 13 mem' mem" by (auto intro!: a)
    then show ?thesis using W by (simp add: well_formed_memory_def well_formed_settled_order_cong[of mem' mem])
  qed (use L in blast)
  have H': "\<forall>s<n. \<exists>xs. well_formed_stack mem' s xs"
  proof (cases "K \<inter> {6,7,8,14} = {}")
    case True
    then have A: "region_agrees 6 mem' mem" "region_agrees 7 mem' mem" "region_agrees 8 mem' mem" "region_agrees 14 mem' mem"
      by (auto intro!: a)
    show ?thesis
    proof (intro allI impI)
      fix s assume "s < n"
      then show "\<exists>xs. well_formed_stack mem' s xs" using W well_formed_stack_cong[OF _ A, of s] by (auto simp: well_formed_memory_def)
    qed
  qed (use H in blast)
  have C': "\<forall>x<n. \<forall>u<n. \<exists>ys. well_formed_sources_via mem' x u ys"
  proof (cases "K \<inter> {11,12} = {}")
    case True
    then have A: "region_agrees 11 mem' mem" "region_agrees 12 mem' mem" by (auto intro!: a)
    show ?thesis
    proof (intro allI impI)
      fix x u assume "x < n" "u < n"
      then show "\<exists>ys. well_formed_sources_via mem' x u ys" using W well_formed_sources_via_cong[OF _ _ A, of x u] by (auto simp: well_formed_memory_def)
    qed
  qed (use C in blast)
  have Q': "well_formed_queue mem'"
  proof (cases "K \<inter> {15,16,17} = {}")
    case True
    then have "region_agrees 15 mem' mem" "region_agrees 16 mem' mem" "region_agrees 17 mem' mem" by (auto intro!: a)
    then show ?thesis using W well_formed_queue_cong[of mem' mem] by (simp add: well_formed_memory_def)
  qed (use Q in blast)
  show ?thesis using W len header_ok region_get PS' L' H' C' Q' by (simp add: well_formed_memory_def)
qed

lemma well_formed_memory_region_set_header: "\<forall>j<num_regions. region_set k i v mem ! j = mem ! j" by (simp add: region_set_header)

lemma region_set_region_agrees_other:
  "length mem = memory_size n m' \<Longrightarrow> k' < num_regions \<Longrightarrow> i' < region_size n m' k' \<Longrightarrow> k < num_regions \<Longrightarrow> k \<noteq> k'
   \<Longrightarrow> region_agrees k (region_set k' i' v mem) mem"
  by simp

text \<open>Writes to regions that hold no structure.\<close>
lemma well_formed_memory_region_set_plain:
  assumes W: "well_formed_memory mem" and k: "k \<in> {0,1,4,9,10}" and i: "i < region_size n m' k"
  shows "well_formed_memory (region_set k i v mem)"
  using k i well_formed_memory_len[OF W]
  by (intro well_formed_memory_frame[OF W, where K="{k}"]) (auto simp: region_set_header num_regions_def)

lemma well_formed_memory_region_set_P:
  assumes W: "well_formed_memory mem" and k: "k \<in> {2,3}" and s: "s < n" "t < n" and v: "v < n"
  shows "well_formed_memory (region_set k (s*n+t) v mem)"
proof (rule well_formed_memory_frame[OF W, where K="{k}"])
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  show "well_formed_parent_first_hop (region_set k (s*n+t) v mem)"
    using W k s v len by (auto simp: well_formed_memory_def well_formed_parent_first_hop_def region_get_region_set num_regions_def)
qed (use k s well_formed_memory_len[OF W] in \<open>auto simp: region_set_header num_regions_def\<close>)

lemma well_formed_memory_region_set_ptr:
  assumes W: "well_formed_memory mem" and e: "e < m'" and v: "v \<le> n"
  shows "well_formed_memory (region_set 21 e v mem)"
proof (rule well_formed_memory_frame[OF W, where K="{21}"])
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  show "well_formed_parent_first_hop (region_set 21 e v mem)"
    using W e v len by (auto simp: well_formed_memory_def well_formed_parent_first_hop_def region_get_region_set num_regions_def)
qed (use e well_formed_memory_len[OF W] in \<open>auto simp: region_set_header num_regions_def\<close>)

end


section \<open>Structured updates\<close>

context prr_csr
begin

lemma region_row_region_set_reg: "length mem = memory_size n m' \<Longrightarrow> k < 13 \<Longrightarrow> k' < num_regions \<Longrightarrow> k \<noteq> k' \<Longrightarrow> i' < region_size n m' k'
   \<Longrightarrow> s < n \<Longrightarrow> region_row k s (region_set k' i' v mem) = region_row k s mem"
  by (auto simp: region_row_def region_size_def num_regions_def intro!: ext)

lemma region_row_region_set_region_row: "length mem = memory_size n m' \<Longrightarrow> k < 13 \<Longrightarrow> s < n \<Longrightarrow> s' < n \<Longrightarrow> t' < n
   \<Longrightarrow> region_row k s (region_set k (s'*n+t') v mem) = (if s = s' then (region_row k s mem)(t' := v) else region_row k s mem)"
  by (auto simp: region_row_def region_size_def num_regions_def intro!: ext)

subsection \<open>Appending to \<open>L[s]\<close>\<close>

definition settled_order_push :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "settled_order_push s x mem = region_set 13 s (Suc (region_get 13 s mem)) (region_set 5 (s*n + region_get 13 s mem) x mem)"

lemma alpha_settled_order_settled_order_push:
  assumes len: "length mem = memory_size n m'" and s: "s < n" and l: "region_get 13 s mem < n"
  shows "alpha_settled_order (settled_order_push s x mem) = (alpha_settled_order mem)(s := alpha_settled_order mem s @ [x])"
proof (rule ext)
  fix s'
  let ?l = "region_get 13 s mem"
  show "alpha_settled_order (settled_order_push s x mem) s' = ((alpha_settled_order mem)(s := alpha_settled_order mem s @ [x])) s'"
  proof (cases "s' < n")
    case True
    have G13: "region_get 13 s' (settled_order_push s x mem) = (if s' = s then Suc ?l else region_get 13 s' mem)"
      using len s l True by (simp add: settled_order_push_def num_regions_def)
    have G5: "region_get 5 (s'*n+j) (settled_order_push s x mem) = (if s' = s \<and> j = ?l then x else region_get 5 (s'*n+j) mem)"
      if "j < n" for j using len s l True that by (simp add: settled_order_push_def num_regions_def)
    show ?thesis
    proof (cases "s' = s")
      case True
      have "map (\<lambda>j. region_get 5 (s*n+j) (settled_order_push s x mem)) [0..<Suc ?l]
          = map (\<lambda>j. region_get 5 (s*n+j) mem) [0..<?l] @ [x]"
        using G5 l \<open>s' = s\<close> by auto
      then show ?thesis using True G13 l s by (simp add: alpha_settled_order_def min_absorb2)
    next
      case False
      then show ?thesis using True G13 G5 by (auto simp: alpha_settled_order_def)
    qed
  qed (use s in \<open>simp add: alpha_settled_order_def\<close>)
qed

lemma settled_order_push_other[simp]:
  assumes "length mem = memory_size n m'" "s < n" "region_get 13 s mem < n"
  shows "alpha_distance (settled_order_push s x mem) = alpha_distance mem" "alpha_parent (settled_order_push s x mem) = alpha_parent mem" "alpha_first_hop (settled_order_push s x mem) = alpha_first_hop mem"
    "alpha_settled (settled_order_push s x mem) = alpha_settled mem" "alpha_stack (settled_order_push s x mem) = alpha_stack mem" "alpha_stack_key (settled_order_push s x mem) = alpha_stack_key mem"
    "alpha_sources_via (settled_order_push s x mem) = alpha_sources_via mem" "alpha_edge_pointer (settled_order_push s x mem) = alpha_edge_pointer mem" "alpha_queue (settled_order_push s x mem) = alpha_queue mem"
    "length (settled_order_push s x mem) = length mem"
  using assms by (simp_all add: settled_order_push_def num_regions_def)

lemma well_formed_memory_settled_order_push:
  assumes W: "well_formed_memory mem" and s: "s < n" and l: "region_get 13 s mem < n" and x: "x < n"
  shows "well_formed_memory (settled_order_push s x mem)"
proof (rule well_formed_memory_frame[OF W, where K="{5,13}"])
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  show "well_formed_settled_order (settled_order_push s x mem)"
    using W len s l x unfolding well_formed_memory_def well_formed_settled_order_def settled_order_push_def
    by (auto simp: num_regions_def less_Suc_eq)
qed (use s l well_formed_memory_len[OF W] in \<open>auto simp: region_set_header num_regions_def settled_order_push_def\<close>)

subsection \<open>The deletable stacks \<open>H[s]\<close>\<close>

definition stack_remove :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "stack_remove s t mem = (let p = region_get 7 (s*n+t) mem; f = region_get 6 (s*n+t) mem;
     mem1 = (if p = 0 then region_set 14 s f mem else region_set 6 (s*n + (p - 1)) f mem);
     mem2 = (if f = 0 then mem1 else region_set 7 (s*n + (f - 1)) p mem1) in
     region_set 8 (s*n+t) 0 mem2)"

definition stack_push :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "stack_push s t mem = (let h = region_get 14 s mem;
     mem1 = region_set 7 (s*n+t) 0 (region_set 6 (s*n+t) h mem);
     mem2 = (if h = 0 then mem1 else region_set 7 (s*n + (h - 1)) (Suc t) mem1) in
     region_set 8 (s*n+t) 1 (region_set 14 s (Suc t) mem2))"

lemma stack_remove_props:
  assumes W: "well_formed_memory mem" and s: "s < n" and t: "t \<in> set (alpha_stack mem s)"
  shows "well_formed_stack (stack_remove s t mem) s (removeAll t (alpha_stack mem s))"
    "\<And>s'. s' < n \<Longrightarrow> s' \<noteq> s \<Longrightarrow> well_formed_stack (stack_remove s t mem) s' xs \<longleftrightarrow> well_formed_stack mem s' xs"
    "\<And>k. k < num_regions \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> region_agrees k (stack_remove s t mem) mem"
    "length (stack_remove s t mem) = length mem" "\<forall>j<num_regions. stack_remove s t mem ! j = mem ! j"
proof -
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  let ?xs = "alpha_stack mem s"
  have WH: "well_formed_stack mem s ?xs" using well_formed_stack_alpha[OF W s] by simp
  have tn: "t < n" using WH t by (auto simp: well_formed_stack_def)
  let ?f = "region_row 6 s mem" and ?p = "region_row 7 s mem" and ?h = "region_get 14 s mem"
  have D: "doubly_linked ?f ?p ?h ?xs" using WH by (simp add: well_formed_stack_def)
  have sub: "set ?xs \<subseteq> {..<n}" using WH by (simp add: well_formed_stack_def)
  have pt: "region_get 7 (s*n+t) mem = ?p t" "region_get 6 (s*n+t) mem = ?f t" using tn by (simp_all add: region_row_def)
  \<comment> \<open>the neighbours are in the list, hence in range\<close>
  obtain as bs where xs: "?xs = as @ t # bs" using t by (metis split_list)
  have Pv: "prev_links ?p 0 as" "?p t = last_pointer 0 as" using D by (auto simp: doubly_linked_def xs prev_links_append)
  have pr: "?p t = 0 \<or> (\<exists>a. ?p t = Suc a \<and> a < n)"
  proof (cases "as = []")
    case True then show ?thesis using Pv(2) by (simp add: last_pointer_def)
  next
    case False
    then have "last as \<in> set ?xs" unfolding xs by simp
    then have "last as < n" using sub by auto
    then show ?thesis using Pv(2) False by (simp add: last_pointer_def)
  qed
  obtain c where "list_segment ?f ?h as c" "list_segment ?f c (t # bs) 0" using D by (auto simp: doubly_linked_def xs list_segment_append)
  then have ft: "list_segment ?f (?f t) bs 0" by auto
  have fr: "?f t = 0 \<or> (\<exists>b. ?f t = Suc b \<and> b < n)"
    using list_segment_nil_head[OF ft] sub by (cases bs) (auto simp: xs)
  define mem1 where "mem1 = (if ?p t = 0 then region_set 14 s (?f t) mem else region_set 6 (s*n + (?p t - 1)) (?f t) mem)"
  define mem2 where "mem2 = (if ?f t = 0 then mem1 else region_set 7 (s*n + (?f t - 1)) (?p t) mem1)"
  have R: "stack_remove s t mem = region_set 8 (s*n+t) 0 mem2"
    by (simp add: stack_remove_def Let_def pt mem1_def mem2_def)
  have l1: "length mem1 = memory_size n m'" "length mem2 = memory_size n m'"
    using len by (simp_all add: mem1_def mem2_def)
  have sp: "s * n + (a - 1) < n * n" if "a = 0 \<or> (\<exists>b. a = Suc b \<and> b < n)" "a \<noteq> 0" for a
    using that s by auto
  \<comment> \<open>the rows after the update\<close>
  have r6: "region_row 6 s (stack_remove s t mem) = doubly_linked_remove_next ?f ?p t"
    using pr fr len l1 s tn
    by (auto simp: R mem2_def mem1_def doubly_linked_remove_next_def region_row_region_set_reg region_row_region_set_region_row num_regions_def split: nat.splits)
  have r7: "region_row 7 s (stack_remove s t mem) = doubly_linked_remove_prev ?f ?p t"
    using pr fr len l1 s tn
    by (auto simp: R mem2_def mem1_def doubly_linked_remove_prev_def region_row_region_set_reg region_row_region_set_region_row num_regions_def split: nat.splits)
  have h14: "region_get 14 s (stack_remove s t mem) = doubly_linked_remove_head ?f ?p ?h t"
    using pr fr len l1 s tn
    by (auto simp: R mem2_def mem1_def doubly_linked_remove_head_def num_regions_def split: nat.splits)
  have h8: "region_get 8 (s*n+t') (stack_remove s t mem) = (if t' = t then 0 else region_get 8 (s*n+t') mem)" if "t' < n" for t'
    using pr fr len l1 s tn that
    by (auto simp: R mem2_def mem1_def num_regions_def)
  have Dn: "doubly_linked (doubly_linked_remove_next ?f ?p t) (doubly_linked_remove_prev ?f ?p t) (doubly_linked_remove_head ?f ?p ?h t) (removeAll t ?xs)"
    by (rule doubly_linked_remove[OF D t])
  show "well_formed_stack (stack_remove s t mem) s (removeAll t ?xs)"
    unfolding well_formed_stack_def r6 r7 h14 using Dn sub WH h8 by (auto simp: well_formed_stack_def)
  show "length (stack_remove s t mem) = length mem" by (simp add: R mem2_def mem1_def)
  show "\<forall>j<num_regions. stack_remove s t mem ! j = mem ! j" by (simp add: R mem2_def mem1_def region_set_header)
  show "\<And>k. k < num_regions \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> region_agrees k (stack_remove s t mem) mem"
    using pr fr len l1 s tn sp by (auto simp: R mem2_def mem1_def num_regions_def)
  fix s' assume s': "s' < n" "s' \<noteq> s"
  have "region_row 6 s' (stack_remove s t mem) = region_row 6 s' mem" "region_row 7 s' (stack_remove s t mem) = region_row 7 s' mem"
    "region_get 14 s' (stack_remove s t mem) = region_get 14 s' mem" "\<forall>t'<n. region_get 8 (s'*n+t') (stack_remove s t mem) = region_get 8 (s'*n+t') mem"
    using pr fr len l1 s tn s'
    by (auto simp: R mem2_def mem1_def region_row_region_set_reg region_row_region_set_region_row num_regions_def)
  then show "well_formed_stack (stack_remove s t mem) s' xs \<longleftrightarrow> well_formed_stack mem s' xs" by (simp add: well_formed_stack_def)
qed

lemma stack_push_props:
  assumes W: "well_formed_memory mem" and s: "s < n" and tn: "t < n" and t: "t \<notin> set (alpha_stack mem s)"
  shows "well_formed_stack (stack_push s t mem) s (t # alpha_stack mem s)"
    "\<And>s'. s' < n \<Longrightarrow> s' \<noteq> s \<Longrightarrow> well_formed_stack (stack_push s t mem) s' xs \<longleftrightarrow> well_formed_stack mem s' xs"
    "\<And>k. k < num_regions \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> region_agrees k (stack_push s t mem) mem"
    "length (stack_push s t mem) = length mem" "\<forall>j<num_regions. stack_push s t mem ! j = mem ! j"
proof -
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  let ?xs = "alpha_stack mem s"
  have WH: "well_formed_stack mem s ?xs" using well_formed_stack_alpha[OF W s] by simp
  let ?f = "region_row 6 s mem" and ?p = "region_row 7 s mem" and ?h = "region_get 14 s mem"
  have D: "doubly_linked ?f ?p ?h ?xs" using WH by (simp add: well_formed_stack_def)
  have sub: "set ?xs \<subseteq> {..<n}" using WH by (simp add: well_formed_stack_def)
  have hr: "?h = 0 \<or> (\<exists>b. ?h = Suc b \<and> b < n)"
    using doubly_linked_hd[OF D] sub by (cases ?xs) auto
  define mem1 where "mem1 = region_set 7 (s*n+t) 0 (region_set 6 (s*n+t) ?h mem)"
  define mem2 where "mem2 = (if ?h = 0 then mem1 else region_set 7 (s*n + (?h - 1)) (Suc t) mem1)"
  have R: "stack_push s t mem = region_set 8 (s*n+t) 1 (region_set 14 s (Suc t) mem2)"
    by (simp add: stack_push_def Let_def mem1_def mem2_def)
  have l1: "length mem1 = memory_size n m'" "length mem2 = memory_size n m'"
    using len by (simp_all add: mem1_def mem2_def)
  have r6: "region_row 6 s (stack_push s t mem) = doubly_linked_push_next ?f ?h t"
    using hr len l1 s tn
    by (auto simp: R mem2_def mem1_def doubly_linked_push_next_def region_row_region_set_reg region_row_region_set_region_row num_regions_def)
  have r7: "region_row 7 s (stack_push s t mem) = doubly_linked_push_prev ?p ?h t"
    using hr len l1 s tn
    by (auto simp: R mem2_def mem1_def doubly_linked_push_prev_def region_row_region_set_reg region_row_region_set_region_row num_regions_def fun_upd_twist)
  have h14: "region_get 14 s (stack_push s t mem) = Suc t"
    using hr len l1 s tn by (auto simp: R mem2_def mem1_def num_regions_def)
  have h8: "region_get 8 (s*n+t') (stack_push s t mem) = (if t' = t then 1 else region_get 8 (s*n+t') mem)" if "t' < n" for t'
    using hr len l1 s tn that by (auto simp: R mem2_def mem1_def num_regions_def)
  have Dn: "doubly_linked (doubly_linked_push_next ?f ?h t) (doubly_linked_push_prev ?p ?h t) (Suc t) (t # ?xs)"
    by (rule doubly_linked_push[OF D t])
  show "well_formed_stack (stack_push s t mem) s (t # ?xs)"
    unfolding well_formed_stack_def r6 r7 h14 using Dn sub WH h8 tn by (auto simp: well_formed_stack_def)
  show "length (stack_push s t mem) = length mem" by (simp add: R mem2_def mem1_def)
  show "\<forall>j<num_regions. stack_push s t mem ! j = mem ! j" by (simp add: R mem2_def mem1_def region_set_header)
  show "\<And>k. k < num_regions \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> region_agrees k (stack_push s t mem) mem"
    using hr len l1 s tn by (auto simp: R mem2_def mem1_def num_regions_def)
  fix s' assume s': "s' < n" "s' \<noteq> s"
  have "region_row 6 s' (stack_push s t mem) = region_row 6 s' mem" "region_row 7 s' (stack_push s t mem) = region_row 7 s' mem"
    "region_get 14 s' (stack_push s t mem) = region_get 14 s' mem" "\<forall>t'<n. region_get 8 (s'*n+t') (stack_push s t mem) = region_get 8 (s'*n+t') mem"
    using hr len l1 s tn s'
    by (auto simp: R mem2_def mem1_def region_row_region_set_reg region_row_region_set_region_row num_regions_def)
  then show "well_formed_stack (stack_push s t mem) s' xs \<longleftrightarrow> well_formed_stack mem s' xs" by (simp add: well_formed_stack_def)
qed

text \<open>Abstract effect and well-formedness, in a form usable by the simplifier.\<close>
lemma region_agrees_frame_alpha:
  assumes "\<And>k. k < num_regions \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> region_agrees k mem' mem"
  shows "alpha_distance mem' = alpha_distance mem" "alpha_parent mem' = alpha_parent mem" "alpha_first_hop mem' = alpha_first_hop mem" "alpha_settled mem' = alpha_settled mem"
    "alpha_settled_order mem' = alpha_settled_order mem" "alpha_stack_key mem' = alpha_stack_key mem" "alpha_sources_via mem' = alpha_sources_via mem" "alpha_edge_pointer mem' = alpha_edge_pointer mem" "alpha_queue mem' = alpha_queue mem"
  using assms
  by (auto intro!: alpha_distance_cong alpha_parent_cong alpha_first_hop_cong alpha_settled_cong alpha_settled_order_cong alpha_stack_key_cong alpha_sources_via_cong alpha_edge_pointer_cong alpha_queue_cong
      simp: num_regions_def)

lemma alpha_stack_of_well_formed_stack:
  assumes "well_formed_memory mem'" "s < n" "well_formed_stack mem' s xs"
  shows "alpha_stack mem' s = xs"
  using well_formed_stack_iff[OF assms(1,2)] assms(3) by simp

lemma well_formed_memory_Hop:
  assumes W: "well_formed_memory mem" and s: "s < n" and new: "well_formed_stack mem' s xs'"
    and oth: "\<And>s' xs. s' < n \<Longrightarrow> s' \<noteq> s \<Longrightarrow> well_formed_stack mem' s' xs \<longleftrightarrow> well_formed_stack mem s' xs"
    and ag: "\<And>k. k < num_regions \<Longrightarrow> k \<notin> {6,7,8,14} \<Longrightarrow> region_agrees k mem' mem"
    and len: "length mem' = length mem" and header_ok: "\<forall>j<num_regions. mem' ! j = mem ! j"
  shows "well_formed_memory mem'" "alpha_stack mem' = (alpha_stack mem)(s := xs')"
proof -
  show W': "well_formed_memory mem'"
  proof (rule well_formed_memory_frame[OF W len header_ok ag, where K="{6,7,8,14}"])
    show "\<forall>s'<n. \<exists>xs. well_formed_stack mem' s' xs"
    proof (intro allI impI)
      fix s' assume "s' < n"
      then show "\<exists>xs. well_formed_stack mem' s' xs"
        using new oth[of s'] W by (cases "s' = s") (auto simp: well_formed_memory_def)
    qed
  qed auto
  show "alpha_stack mem' = (alpha_stack mem)(s := xs')"
  proof (rule ext)
    fix s'
    show "alpha_stack mem' s' = ((alpha_stack mem)(s := xs')) s'"
    proof (cases "s' < n")
      case True
      show ?thesis
      proof (cases "s' = s")
        case True then show ?thesis using alpha_stack_of_well_formed_stack[OF W' s new] by simp
      next
        case False
        have "well_formed_stack mem s' (alpha_stack mem s')" using well_formed_stack_alpha[OF W \<open>s' < n\<close>] by simp
        then have "well_formed_stack mem' s' (alpha_stack mem s')" using oth[OF \<open>s' < n\<close> False] by simp
        then show ?thesis using alpha_stack_of_well_formed_stack[OF W' \<open>s' < n\<close>] False by simp
      qed
    qed (use s in \<open>auto simp: alpha_stack_def\<close>)
  qed
qed

lemma stack_remove_eff:
  assumes "well_formed_memory mem" "s < n" "t \<in> set (alpha_stack mem s)"
  shows "well_formed_memory (stack_remove s t mem)" "alpha_stack (stack_remove s t mem) = (alpha_stack mem)(s := removeAll t (alpha_stack mem s))"
  using well_formed_memory_Hop[OF assms(1,2) stack_remove_props(1-5)[OF assms]] by auto

lemma stack_push_eff:
  assumes "well_formed_memory mem" "s < n" "t < n" "t \<notin> set (alpha_stack mem s)"
  shows "well_formed_memory (stack_push s t mem)" "alpha_stack (stack_push s t mem) = (alpha_stack mem)(s := t # alpha_stack mem s)"
  using well_formed_memory_Hop[OF assms(1,2) stack_push_props(1-5)[OF assms]] by auto

lemma stack_remove_other: assumes "well_formed_memory mem" "s < n" "t \<in> set (alpha_stack mem s)" shows "
  alpha_distance (stack_remove s t mem) = alpha_distance mem \<and> alpha_parent (stack_remove s t mem) = alpha_parent mem \<and> alpha_first_hop (stack_remove s t mem) = alpha_first_hop mem
  \<and> alpha_settled (stack_remove s t mem) = alpha_settled mem \<and> alpha_settled_order (stack_remove s t mem) = alpha_settled_order mem \<and> alpha_stack_key (stack_remove s t mem) = alpha_stack_key mem
  \<and> alpha_sources_via (stack_remove s t mem) = alpha_sources_via mem \<and> alpha_edge_pointer (stack_remove s t mem) = alpha_edge_pointer mem \<and> alpha_queue (stack_remove s t mem) = alpha_queue mem"
  using region_agrees_frame_alpha[OF stack_remove_props(3)[OF assms]] by blast

lemma stack_push_other: assumes "well_formed_memory mem" "s < n" "t < n" "t \<notin> set (alpha_stack mem s)" shows "
  alpha_distance (stack_push s t mem) = alpha_distance mem \<and> alpha_parent (stack_push s t mem) = alpha_parent mem \<and> alpha_first_hop (stack_push s t mem) = alpha_first_hop mem
  \<and> alpha_settled (stack_push s t mem) = alpha_settled mem \<and> alpha_settled_order (stack_push s t mem) = alpha_settled_order mem \<and> alpha_stack_key (stack_push s t mem) = alpha_stack_key mem
  \<and> alpha_sources_via (stack_push s t mem) = alpha_sources_via mem \<and> alpha_edge_pointer (stack_push s t mem) = alpha_edge_pointer mem \<and> alpha_queue (stack_push s t mem) = alpha_queue mem"
  using region_agrees_frame_alpha[OF stack_push_props(3)[OF assms]] by blast

lemma Hin_iff: assumes "well_formed_memory mem" "s < n" "t < n" shows "region_get 8 (s*n+t) mem \<noteq> 0 \<longleftrightarrow> t \<in> set (alpha_stack mem s)"
  using well_formed_stack_alpha[OF assms(1,2)] assms(3) unfolding well_formed_stack_def by simp

lemma Htop_hd: assumes "well_formed_memory mem" "s < n" shows
    "region_get 14 s mem = (case alpha_stack mem s of [] \<Rightarrow> 0 | x # _ \<Rightarrow> Suc x)"
  using well_formed_stack_alpha[OF assms] unfolding well_formed_stack_def alpha_sel by (blast intro: doubly_linked_hd)

lemma alpha_stack_range: assumes "well_formed_memory mem" "x \<in> set (alpha_stack mem s)" shows "x < n"
proof (cases "s < n")
  case True then show ?thesis using well_formed_stack_alpha[OF assms(1) True] assms(2) unfolding well_formed_stack_def by auto
qed (use assms(2) in \<open>simp add: alpha_stack_def\<close>)

lemma alpha_stack_distinct: assumes "well_formed_memory mem" shows "distinct (alpha_stack mem s)"
proof (cases "s < n")
  case True then show ?thesis using well_formed_stack_alpha[OF assms(1) True] unfolding well_formed_stack_def doubly_linked_def by simp
qed (simp add: alpha_stack_def)

end


context prr_csr
begin

subsection \<open>The lists \<open>C[x,u]\<close>\<close>

definition sources_via_push :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "sources_via_push x u s mem = region_set 11 (x*n+u) (Suc s) (region_set 12 (x*n+s) (region_get 11 (x*n+u) mem) mem)"

lemma sources_via_push_eff:
  assumes W: "well_formed_memory mem" and r: "x < n" "u < n" "s < n" and ns: "\<And>u'. u' < n \<Longrightarrow> s \<notin> set (alpha_sources_via mem x u')"
  shows "well_formed_memory (sources_via_push x u s mem)" "alpha_sources_via (sources_via_push x u s mem) = update2 (alpha_sources_via mem) x u (s # alpha_sources_via mem x u)"
    "alpha_distance (sources_via_push x u s mem) = alpha_distance mem" "alpha_parent (sources_via_push x u s mem) = alpha_parent mem" "alpha_first_hop (sources_via_push x u s mem) = alpha_first_hop mem"
    "alpha_settled (sources_via_push x u s mem) = alpha_settled mem" "alpha_settled_order (sources_via_push x u s mem) = alpha_settled_order mem" "alpha_stack (sources_via_push x u s mem) = alpha_stack mem"
    "alpha_stack_key (sources_via_push x u s mem) = alpha_stack_key mem" "alpha_edge_pointer (sources_via_push x u s mem) = alpha_edge_pointer mem" "alpha_queue (sources_via_push x u s mem) = alpha_queue mem"
proof -
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  let ?mem' = "sources_via_push x u s mem"
  have l': "length ?mem' = length mem" by (simp add: sources_via_push_def)
  have r12: "region_row 12 x' ?mem' = (if x' = x then (region_row 12 x mem)(s := region_get 11 (x*n+u) mem) else region_row 12 x' mem)"
    if "x' < n" for x' using len r that by (simp add: sources_via_push_def region_row_region_set_reg region_row_region_set_region_row num_regions_def)
  have h11: "region_get 11 (x'*n+u') ?mem' = (if x' = x \<and> u' = u then Suc s else region_get 11 (x'*n+u') mem)"
    if "x' < n" "u' < n" for x' u' using len r that by (auto simp: sources_via_push_def num_regions_def)
  have WC: "well_formed_sources_via mem x' u' (alpha_sources_via mem x' u')" if "x' < n" "u' < n" for x' u'
    using well_formed_sources_via_alpha[OF W that] by simp
  have new: "well_formed_sources_via ?mem' x' u' (if x' = x \<and> u' = u then s # alpha_sources_via mem x u else alpha_sources_via mem x' u')"
    if "x' < n" "u' < n" for x' u'
  proof (cases "x' = x")
    case True
    have nsu: "s \<notin> set (alpha_sources_via mem x u')" using ns that by simp
    have list_segment': "list_segment (region_row 12 x ?mem') h (alpha_sources_via mem x u') 0 \<longleftrightarrow> list_segment (region_row 12 x mem) h (alpha_sources_via mem x u') 0" for h
      using r12[OF r(1)] nsu by (simp add: list_segment_upd)
    show ?thesis
    proof (cases "u' = u")
      case True
      then show ?thesis using WC[OF r(1,2)] list_segment'[of "region_get 11 (x*n+u) mem"] h11[OF r(1,2)] r12[OF r(1)] nsu r
        \<open>x' = x\<close> by (auto simp: well_formed_sources_via_def)
    next
      case False
      then show ?thesis using WC[OF r(1) that(2)] list_segment' h11[OF r(1) that(2)] \<open>x' = x\<close>
        by (auto simp: well_formed_sources_via_def)
    qed
  next
    case False
    then show ?thesis using WC[OF that] r12[OF that(1)] h11[OF that] by (auto simp: well_formed_sources_via_def)
  qed
  have ag: "region_agrees k ?mem' mem" if "k < num_regions" "k \<notin> {11,12}" for k
    using len r that by (auto simp: sources_via_push_def num_regions_def)
  show W': "well_formed_memory ?mem'"
  proof (rule well_formed_memory_frame[OF W l' _ ag, where K="{11,12}"])
    show "\<forall>j<num_regions. ?mem' ! j = mem ! j" by (simp add: sources_via_push_def region_set_header)
    show "\<forall>x'<n. \<forall>u'<n. \<exists>ys. well_formed_sources_via ?mem' x' u' ys" using new by blast
  qed auto
  show "alpha_sources_via ?mem' = update2 (alpha_sources_via mem) x u (s # alpha_sources_via mem x u)"
  proof (intro ext)
    fix x' u'
    show "alpha_sources_via ?mem' x' u' = update2 (alpha_sources_via mem) x u (s # alpha_sources_via mem x u) x' u'"
    proof (cases "x' < n \<and> u' < n")
      case True
      then have xu: "x' < n" "u' < n" by auto
      have "(if x' = x \<and> u' = u then s # alpha_sources_via mem x u else alpha_sources_via mem x' u') = alpha_sources_via ?mem' x' u'"
        using new[OF xu] well_formed_sources_via_iff[OF W' xu] by simp
      then show ?thesis by simp
    next
      case False then show ?thesis using r by (auto simp: alpha_sources_via_def)
    qed
  qed
  show "alpha_distance ?mem' = alpha_distance mem" "alpha_parent ?mem' = alpha_parent mem" "alpha_first_hop ?mem' = alpha_first_hop mem" "alpha_settled ?mem' = alpha_settled mem"
    "alpha_settled_order ?mem' = alpha_settled_order mem" "alpha_stack ?mem' = alpha_stack mem" "alpha_stack_key ?mem' = alpha_stack_key mem" "alpha_edge_pointer ?mem' = alpha_edge_pointer mem" "alpha_queue ?mem' = alpha_queue mem"
    using ag by (auto intro!: alpha_distance_cong alpha_parent_cong alpha_first_hop_cong alpha_settled_cong alpha_settled_order_cong alpha_stack_cong alpha_stack_key_cong alpha_edge_pointer_cong alpha_queue_cong
        simp: num_regions_def)
qed

lemma alpha_sources_via_range: "well_formed_memory mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> set (alpha_sources_via mem x u) \<subseteq> {..<n}"
  using well_formed_sources_via_alpha by (simp add: well_formed_sources_via_def)

subsection \<open>The stack \<open>Q\<close>\<close>

definition queue_push :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "queue_push s mem = region_set 16 s 1 (region_set 17 0 (Suc (region_get 17 0 mem)) (region_set 15 (region_get 17 0 mem) s mem))"

definition queue_pop :: "nat list \<Rightarrow> nat list" where
  "queue_pop mem = region_set 16 (region_get 15 (region_get 17 0 mem - 1) mem) 0 (region_set 17 0 (region_get 17 0 mem - 1) mem)"

lemma inQ_iff: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> region_get 16 s mem \<noteq> 0 \<longleftrightarrow> s \<in> set (alpha_queue mem)"
  by (simp add: well_formed_memory_def well_formed_queue_def alpha_queue_well_formed_memory)

lemma alpha_queue_range: "well_formed_memory mem \<Longrightarrow> set (alpha_queue mem) \<subseteq> {..<n}"
  by (simp add: well_formed_memory_def well_formed_queue_def alpha_queue_well_formed_memory)

lemma alpha_queue_len: "well_formed_memory mem \<Longrightarrow> length (alpha_queue mem) = region_get 17 0 mem"
  by (simp add: alpha_queue_well_formed_memory queue_list_def)

lemma alpha_queue_hd: "well_formed_memory mem \<Longrightarrow> alpha_queue mem \<noteq> [] \<Longrightarrow> hd (alpha_queue mem) = region_get 15 (region_get 17 0 mem - 1) mem"
  by (auto simp: alpha_queue_well_formed_memory queue_list_def hd_rev last_map)

lemma queue_push_eff:
  assumes W: "well_formed_memory mem" and s: "s < n" and ns: "s \<notin> set (alpha_queue mem)"
  shows "well_formed_memory (queue_push s mem)" "alpha_queue (queue_push s mem) = s # alpha_queue mem"
    "alpha_distance (queue_push s mem) = alpha_distance mem" "alpha_parent (queue_push s mem) = alpha_parent mem" "alpha_first_hop (queue_push s mem) = alpha_first_hop mem"
    "alpha_settled (queue_push s mem) = alpha_settled mem" "alpha_settled_order (queue_push s mem) = alpha_settled_order mem" "alpha_stack (queue_push s mem) = alpha_stack mem"
    "alpha_stack_key (queue_push s mem) = alpha_stack_key mem" "alpha_sources_via (queue_push s mem) = alpha_sources_via mem" "alpha_edge_pointer (queue_push s mem) = alpha_edge_pointer mem"
proof -
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  let ?q = "region_get 17 0 mem"
  have Q: "well_formed_queue mem" using W by (simp add: well_formed_memory_def)
  have ql: "queue_list mem = rev (alpha_queue mem)" using alpha_queue_well_formed_memory[OF W] by simp
  have d: "distinct (s # alpha_queue mem)" using Q ns ql by (simp add: well_formed_queue_def)
  have sub: "set (s # alpha_queue mem) \<subseteq> {..<n}" using Q ql s by (simp add: well_formed_queue_def)
  have "length (s # alpha_queue mem) \<le> card {..<n}"
    using distinct_card[OF d] card_mono[OF finite_lessThan sub] by simp
  then have qn: "?q < n" using alpha_queue_len[OF W] by simp
  let ?mem' = "queue_push s mem"
  have l': "length ?mem' = length mem" by (simp add: queue_push_def)
  have g17: "region_get 17 0 ?mem' = Suc ?q" using len qn s by (simp add: queue_push_def num_regions_def)
  have g15: "region_get 15 i ?mem' = (if i = ?q then s else region_get 15 i mem)" if "i < n" for i
    using len qn s that by (simp add: queue_push_def num_regions_def)
  have g16: "region_get 16 i ?mem' = (if i = s then 1 else region_get 16 i mem)" if "i < n" for i
    using len qn s that by (simp add: queue_push_def num_regions_def)
  have ql': "queue_list ?mem' = queue_list mem @ [s]"
    using g17 g15 qn by (simp add: queue_list_def)
  have ag: "region_agrees k ?mem' mem" if "k < num_regions" "k \<notin> {15,16,17}" for k
    using len qn s that by (auto simp: queue_push_def num_regions_def)
  show W': "well_formed_memory ?mem'"
  proof (rule well_formed_memory_frame[OF W l' _ ag, where K="{15,16,17}"])
    show "\<forall>j<num_regions. ?mem' ! j = mem ! j" by (simp add: queue_push_def region_set_header)
    show "well_formed_queue ?mem'"
      using Q ql' g17 g16 qn s ns ql by (auto simp: well_formed_queue_def)
  qed auto
  show "alpha_queue ?mem' = s # alpha_queue mem" using alpha_queue_well_formed_memory[OF W'] ql' ql by simp
  show "alpha_distance ?mem' = alpha_distance mem" "alpha_parent ?mem' = alpha_parent mem" "alpha_first_hop ?mem' = alpha_first_hop mem" "alpha_settled ?mem' = alpha_settled mem"
    "alpha_settled_order ?mem' = alpha_settled_order mem" "alpha_stack ?mem' = alpha_stack mem" "alpha_stack_key ?mem' = alpha_stack_key mem" "alpha_sources_via ?mem' = alpha_sources_via mem" "alpha_edge_pointer ?mem' = alpha_edge_pointer mem"
    using ag by (auto intro!: alpha_distance_cong alpha_parent_cong alpha_first_hop_cong alpha_settled_cong alpha_settled_order_cong alpha_stack_cong alpha_stack_key_cong alpha_sources_via_cong alpha_edge_pointer_cong
        simp: num_regions_def)
qed

lemma queue_pop_eff:
  assumes W: "well_formed_memory mem" and ne: "alpha_queue mem \<noteq> []"
  shows "well_formed_memory (queue_pop mem)" "alpha_queue (queue_pop mem) = tl (alpha_queue mem)"
    "alpha_distance (queue_pop mem) = alpha_distance mem" "alpha_parent (queue_pop mem) = alpha_parent mem" "alpha_first_hop (queue_pop mem) = alpha_first_hop mem"
    "alpha_settled (queue_pop mem) = alpha_settled mem" "alpha_settled_order (queue_pop mem) = alpha_settled_order mem" "alpha_stack (queue_pop mem) = alpha_stack mem"
    "alpha_stack_key (queue_pop mem) = alpha_stack_key mem" "alpha_sources_via (queue_pop mem) = alpha_sources_via mem" "alpha_edge_pointer (queue_pop mem) = alpha_edge_pointer mem"
proof -
  have len: "length mem = memory_size n m'" using W by (simp add: well_formed_memory_def)
  let ?q = "region_get 17 0 mem"
  have Q: "well_formed_queue mem" using W by (simp add: well_formed_memory_def)
  have ql: "queue_list mem = rev (alpha_queue mem)" using alpha_queue_well_formed_memory[OF W] by simp
  have q0: "0 < ?q" "?q \<le> n" using alpha_queue_len[OF W] ne Q by (auto simp: well_formed_queue_def simp flip: length_greater_0_conv)
  let ?u = "region_get 15 (?q - 1) mem"
  have "?u \<in> set (queue_list mem)" using q0 by (auto simp: queue_list_def intro!: image_eqI[where x="?q - 1"])
  then have un: "?u < n" using Q by (auto simp: well_formed_queue_def)
  have qsplit: "queue_list mem = butlast (queue_list mem) @ [?u]"
    using q0 by (cases ?q) (simp_all add: queue_list_def)
  let ?mem' = "queue_pop mem"
  have l': "length ?mem' = length mem" by (simp add: queue_pop_def)
  have g17: "region_get 17 0 ?mem' = ?q - 1" using len q0 un by (simp add: queue_pop_def num_regions_def)
  have g15: "region_get 15 i ?mem' = region_get 15 i mem" if "i < n" for i
    using len q0 un that by (simp add: queue_pop_def num_regions_def)
  have g16: "region_get 16 i ?mem' = (if i = ?u then 0 else region_get 16 i mem)" if "i < n" for i
    using len q0 un that by (simp add: queue_pop_def num_regions_def)
  have ql': "queue_list ?mem' = butlast (queue_list mem)"
  proof -
    obtain q' where q': "?q = Suc q'" using q0 by (cases ?q) auto
    have "queue_list ?mem' = map (\<lambda>i. region_get 15 i ?mem') [0..<q']" using g17 q' by (simp add: queue_list_def)
    also have "\<dots> = map (\<lambda>i. region_get 15 i mem) [0..<q']" using q' q0 by (intro map_cong HOL.refl g15) auto
    also have "\<dots> = butlast (queue_list mem)" using q' by (simp add: queue_list_def map_butlast[symmetric])
    finally show ?thesis .
  qed
  have ag: "region_agrees k ?mem' mem" if "k < num_regions" "k \<notin> {15,16,17}" for k
    using len q0 un that by (auto simp: queue_pop_def num_regions_def)
  have dq: "distinct (queue_list mem)" using Q by (simp add: well_formed_queue_def)
  then have nu: "?u \<notin> set (butlast (queue_list mem))" using qsplit by (metis distinct_append not_distinct_conv_prefix
        distinct.simps(2) distinct_singleton in_set_conv_decomp)
  show W': "well_formed_memory ?mem'"
  proof (rule well_formed_memory_frame[OF W l' _ ag, where K="{15,16,17}"])
    show "\<forall>j<num_regions. ?mem' ! j = mem ! j" by (simp add: queue_pop_def region_set_header)
    show "well_formed_queue ?mem'"
      unfolding well_formed_queue_def
    proof (intro conjI allI impI)
      show "region_get 17 0 ?mem' \<le> n" using g17 q0 by simp
      show "set (queue_list ?mem') \<subseteq> {..<n}" using Q ql' by (auto simp: well_formed_queue_def dest: in_set_butlastD)
      show "distinct (queue_list ?mem')" using dq ql' by (simp add: distinct_butlast)
      fix s assume sn: "s < n"
      have "s \<in> set (queue_list mem) \<longleftrightarrow> s \<in> set (butlast (queue_list mem)) \<or> s = ?u"
        by (subst qsplit) auto
      then show "(region_get 16 s ?mem' \<noteq> 0) = (s \<in> set (queue_list ?mem'))"
        using g16[OF sn] Q sn nu ql' by (auto simp: well_formed_queue_def)
    qed
  qed auto
  have rb: "rev (butlast (queue_list mem)) = tl (rev (queue_list mem))" by (subst (2) qsplit) simp
  show "alpha_queue ?mem' = tl (alpha_queue mem)" using alpha_queue_well_formed_memory[OF W'] ql' ql rb by simp
  show "alpha_distance ?mem' = alpha_distance mem" "alpha_parent ?mem' = alpha_parent mem" "alpha_first_hop ?mem' = alpha_first_hop mem" "alpha_settled ?mem' = alpha_settled mem"
    "alpha_settled_order ?mem' = alpha_settled_order mem" "alpha_stack ?mem' = alpha_stack mem" "alpha_stack_key ?mem' = alpha_stack_key mem" "alpha_sources_via ?mem' = alpha_sources_via mem" "alpha_edge_pointer ?mem' = alpha_edge_pointer mem"
    using ag by (auto intro!: alpha_distance_cong alpha_parent_cong alpha_first_hop_cong alpha_settled_cong alpha_settled_order_cong alpha_stack_cong alpha_stack_key_cong alpha_sources_via_cong alpha_edge_pointer_cong
        simp: num_regions_def)
qed

subsection \<open>Plain writes\<close>

lemma alpha_distance_write:
  assumes "length mem = memory_size n m'" "s < n" "t < n"
  shows "alpha_distance (region_set 1 (s*n+t) b (region_set 0 (s*n+t) a mem)) = update2 (alpha_distance mem) s t (if b = 0 then None else Some (a, b - 1))"
  using assms by (auto simp: alpha_distance_def num_regions_def intro!: ext)

lemma alpha_stack_key_write:
  assumes "length mem = memory_size n m'" "s < n" "t < n"
  shows "alpha_stack_key (region_set 10 (s*n+t) b (region_set 9 (s*n+t) a mem)) = update2 (alpha_stack_key mem) s t (a, b - 1)"
  using assms by (auto simp: alpha_stack_key_def num_regions_def intro!: ext)

lemma alpha_parent_write: "length mem = memory_size n m' \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow>
    alpha_parent (region_set 2 (s*n+t) v mem) = update2 (alpha_parent mem) s t v"
  by (auto simp: alpha_parent_def num_regions_def intro!: ext)

lemma alpha_first_hop_write: "length mem = memory_size n m' \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow>
    alpha_first_hop (region_set 3 (s*n+t) v mem) = update2 (alpha_first_hop mem) s t v"
  by (auto simp: alpha_first_hop_def num_regions_def intro!: ext)

lemma alpha_settled_write: "length mem = memory_size n m' \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow>
    alpha_settled (region_set 4 (s*n+t) 1 mem) = update2 (alpha_settled mem) s t True"
  by (auto simp: alpha_settled_def num_regions_def intro!: ext split: if_splits)

lemma alpha_edge_pointer_write: "length mem = memory_size n m' \<Longrightarrow> e < m' \<Longrightarrow>
    alpha_edge_pointer (region_set 21 e v mem) = (alpha_edge_pointer mem)(e := v)"
  by (auto simp: alpha_edge_pointer_def num_regions_def intro!: ext)

end

end
