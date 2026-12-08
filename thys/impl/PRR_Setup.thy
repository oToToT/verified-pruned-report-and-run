section \<open>Setting up the memory of PR\&R\<close>
theory PRR_Setup
  imports PRR_Impl_Base.PRR_Impl_Steps
begin

text \<open>The memory is one array of 64 bit words. Its header holds the base address of each
  region, the regions 18--20 hold the input graph in CSR form, and all other cells are 0.\<close>

subsection \<open>Programs\<close>

definition region_size_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "region_size_prog n m k = doN {
     c1 \<leftarrow> less_op k 13;
     MIf c1 (mul_op n n) (doN {
       c2 \<leftarrow> less_op k 17;
       MIf c2 (RETURNT n) (doN {
         c3 \<leftarrow> eq_op k 17;
         MIf c3 (RETURNT 1) (doN {
           c4 \<leftarrow> eq_op k 18;
           MIf c4 (add_op n 1) (RETURNT m) }) }) }) }"

definition header_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "header_body n m st = (case st of (k, b, mem) \<Rightarrow> doN {
     mem \<leftarrow> mop_array_upd mem k b;
     r \<leftarrow> region_size_prog n m k;
     b \<leftarrow> add_op b r;
     k \<leftarrow> add_op k 1;
     RETURNT (k, b, mem) })"

definition offset_body :: "nat list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "offset_body offA st = (case st of (x, mem) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth offA x;
     mem \<leftarrow> mem_write mem 18 x v;
     x \<leftarrow> add_op x 1;
     RETURNT (x, mem) })"

definition edge_body :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "edge_body dstA wtA st = (case st of (j, mem) \<Rightarrow> doN {
     d \<leftarrow> mop_array_nth dstA j;
     w \<leftarrow> mop_array_nth wtA j;
     mem \<leftarrow> mem_write mem 19 j d;
     mem \<leftarrow> mem_write mem 20 j w;
     j \<leftarrow> add_op j 1;
     RETURNT (j, mem) })"

definition setup_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "setup_prog n m offA dstA wtA = doN {
     nn \<leftarrow> mul_op n n;
     a \<leftarrow> mul_op 13 nn;
     b \<leftarrow> mul_op 5 n;
     c \<leftarrow> mul_op 3 m;
     s \<leftarrow> add_op 24 a;
     s \<leftarrow> add_op s b;
     s \<leftarrow> add_op s c;
     mem \<leftarrow> mop_array_new nat64_assn 0 s;
     (k, b, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, b, mem). less_op k 22) (header_body n m) (0, 22, mem);
     n1 \<leftarrow> add_op n 1;
     (x, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, mem). less_op x n1) (offset_body offA) (0, mem);
     (j, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). less_op j m) (edge_body dstA wtA) (0, mem);
     RETURNT mem }"

sepref_register region_size_prog header_body offset_body edge_body setup_prog

sepref_def region_size_prog_impl is "uncurry2 region_size_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding region_size_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def header_body_impl is "uncurry2 header_body" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding header_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def offset_body_impl is "uncurry offset_body" :: "nat64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding offset_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def edge_body_impl is "uncurry2 edge_body" :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding edge_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def setup_impl is "uncurry4 setup_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding setup_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

subsection \<open>Specifications of the array primitives\<close>

lemma nth_spec: "i < length xs \<Longrightarrow> mop_array_nth xs i \<le> SPEC (\<lambda>r. r = xs ! i) (\<lambda>_. each_operation 2)"
  unfolding SPEC_def
  apply (rule gwp_specifies_I)
  unfolding mop_array_nth_def mop_list_get_def
  apply (refine_vcg \<open>-\<close>)
   apply (rule SPEC_postI, simp)
   apply (rule each_operation_leI, uc_le)
  by simp_all

lemma upd_spec: "i < length xs \<Longrightarrow> mop_array_upd xs i v \<le> SPEC (\<lambda>r. r = xs[i := v]) (\<lambda>_. each_operation 2)"
  unfolding SPEC_def
  apply (rule gwp_specifies_I)
  unfolding mop_array_upd_def mop_list_set_def
  apply (refine_vcg \<open>-\<close>)
   apply (rule SPEC_postI, simp)
   apply (rule each_operation_leI, uc_le)
  by simp_all

lemma each_operation_malloc: "cost ''malloc'' (enat s) \<le> each_operation s"
  unfolding each_operation_def lift_acost_def costmult_def less_eq_acost_def one_of_each_operation_def cost_def zero_acost_def
  by auto

lemma new_spec: "mop_array_new A 0 s \<le> SPEC (\<lambda>r. r = replicate s 0) (\<lambda>_. each_operation (s + 5))"
proof -
  have "lift_acost (cost'_narray_new s) \<le> each_operation (s + 5)"
  proof -
    have "lift_acost (cost'_narray_new s) = cost ''malloc'' (enat s) + (cost ''free'' 1 + (cost ''if'' 1
        + (cost ''if'' 1 + (cost ''icmp_eq'' 1 + cost ''ptrcmp_eq'' 1))))"
      by (simp add: each_operation_norm one_enat_def)
    also have "\<dots> \<le> each_operation s + each_operation 5"
      by (rule add_mono[OF each_operation_malloc]) (rule each_operation_leI, uc_le, simp)
    finally show ?thesis by (simp add: each_operation_add)
  qed
  note C = this
  show ?thesis
    unfolding SPEC_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using C by (auto simp: PROTECT_def)
qed

lemmas nth_rule = gwp_SPEC_final[OF nth_spec]
lemmas upd_rule = gwp_SPEC_final[OF upd_spec]
lemmas new_rule = gwp_SPEC_final[OF new_spec]

subsection \<open>Correctness of the set-up\<close>

context prr_csr
begin

definition initial_cell :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "initial_cell x j i = (if i < num_regions then region_base n m' i
     else if region_base n m' 18 \<le> i \<and> i < region_base n m' 18 + x then off ! (i - region_base n m' 18)
     else if region_base n m' 19 \<le> i \<and> i < region_base n m' 19 + j then dst ! (i - region_base n m' 19)
     else if region_base n m' 20 \<le> i \<and> i < region_base n m' 20 + j then wt ! (i - region_base n m' 20)
     else 0)"

definition initial_memory :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "initial_memory x j = map (initial_cell x j) [0..<memory_size n m']"

definition header_memory :: "nat \<Rightarrow> nat list" where
  "header_memory k = map (\<lambda>i. if i < k then region_base n m' i else 0) [0..<memory_size n m']"

lemma rb19: "region_base n m' 19 = region_base n m' 18 + Suc n"
  and rb20: "region_base n m' 20 = region_base n m' 19 + m'"
  and rb21: "region_base n m' 21 = region_base n m' 20 + m'"
  and rbm: "memory_size n m' = region_base n m' 21 + m'"
  by (simp_all add: region_base_vals)

lemma num_regions_22: "num_regions = 22" by (simp add: num_regions_def)

lemma header_memory_num_regions: "header_memory 22 = initial_memory 0 0"
  unfolding header_memory_def initial_memory_def initial_cell_def by (simp add: num_regions_22)

lemma header_initial_memory: "header_ok (initial_memory x j)"
  unfolding header_ok_def initial_memory_def initial_cell_def using num_regions_le_memory_size by simp

lemma header_memory_upd: "k < 22 \<Longrightarrow> (header_memory k)[k := region_base n m' k] = header_memory (Suc k)"
  unfolding header_memory_def using num_regions_le_memory_size
  by (intro nth_equalityI) (auto simp: nth_list_update num_regions_22)

lemma initial_memory_off: assumes "x < Suc n"
  shows "region_set 18 x (off ! x) (initial_memory x 0) = initial_memory (Suc x) 0"
proof -
  have b: "region_base n m' 18 + x < memory_size n m'" using region_base_lt_memory_size[of 18 x n m'] assms by simp
  have g: "num_regions \<le> region_base n m' 18" by (rule region_base_ge_num_regions)
  show ?thesis unfolding region_set_def initial_memory_def
    using b g by (intro nth_equalityI) (auto simp: nth_list_update initial_cell_def)
qed

lemma initial_memory_edge: assumes "j < m'"
  shows "region_set 20 j (wt ! j) (region_set 19 j (dst ! j) (initial_memory (Suc n) j)) = initial_memory (Suc n) (Suc j)"
proof -
  have b: "region_base n m' 20 + j < memory_size n m'" using region_base_lt_memory_size[of 20 j n m'] assms by simp
  have g: "num_regions \<le> region_base n m' 18" by (rule region_base_ge_num_regions)
  show ?thesis unfolding region_set_def initial_memory_def
    using b g assms rb19 rb20 by (intro nth_equalityI) (auto simp: nth_list_update initial_cell_def)
qed

lemma in_region:
  assumes "k < num_regions" "i < region_size n m' k" "k' < num_regions"
  shows "(region_base n m' k' \<le> region_base n m' k + i \<and> region_base n m' k + i < region_base n m' k' + region_size n m' k') \<longleftrightarrow> k = k'"
proof
  assume a: "region_base n m' k' \<le> region_base n m' k + i \<and> region_base n m' k + i < region_base n m' k' + region_size n m' k'"
  let ?i = "region_base n m' k + i - region_base n m' k'"
  have "region_base n m' k + i = region_base n m' k' + ?i" "?i < region_size n m' k'" using a by auto
  then show "k = k'" using region_base_disj[of i n m' k ?i k'] assms by simp
qed (use assms in simp)

lemma region_get_initial_memory:
  assumes "k < num_regions" "i < region_size n m' k"
  shows "region_get k i (initial_memory (Suc n) m') = (if k = 18 then off ! i else if k = 19 then dst ! i
     else if k = 20 then wt ! i else 0)"
proof -
  have b: "region_base n m' k + i < memory_size n m'" by (rule region_base_lt_memory_size[OF assms])
  have g: "\<not> region_base n m' k + i < num_regions" using region_base_ge_num_regions[of n m' k] by simp
  note r18 = in_region[OF assms, of 18] and r19 = in_region[OF assms, of 19]
    and r20 = in_region[OF assms, of 20]
  show ?thesis unfolding region_get_def initial_memory_def using b g r18 r19 r20
    by (auto simp: initial_cell_def)
qed

lemma follow_links_0[simp]: "follow_links f 0 k = []"
  by (cases k) auto

lemma init_mem: "well_formed_memory (initial_memory (Suc n) m') \<and> alpha (initial_memory (Suc n) m') = initial_state"
proof -
  let ?M = "initial_memory (Suc n) m'"
  have G0: "region_get k i ?M = 0" if "k < 18" "i < region_size n m' k" for k i
    using region_get_initial_memory[of k i] that by (simp add: num_regions_22)
  have G21: "region_get 21 i ?M = 0" if "i < m'" for i using region_get_initial_memory[of 21 i] that by (simp add: num_regions_22)
  have Gsq: "region_get k (s * n + t) ?M = 0" if "k < 13" "s < n" "t < n" for k s t
    using G0[of k "s * n + t"] that by (simp add: region_size_def)
  have Gv: "region_get k s ?M = 0" if "13 \<le> k" "k < 17" "s < n" for k s
    using G0[of k s] that by (simp add: region_size_def)
  have G17: "region_get 17 0 ?M = 0" using G0[of 17 0] by (simp add: region_size_def)
  have hd: "length ?M = memory_size n m' \<and> (\<forall>k<num_regions. ?M ! k = region_base n m' k)"
    using header_initial_memory unfolding header_ok_def by blast
  have gG: "well_formed_graph ?M"
    unfolding well_formed_graph_def using region_get_initial_memory[of 18] region_get_initial_memory[of 19] region_get_initial_memory[of 20] by (simp add: num_regions_22)
  have gPS: "well_formed_parent_first_hop ?M" unfolding well_formed_parent_first_hop_def using Gsq G21 by auto
  have gL: "well_formed_settled_order ?M" unfolding well_formed_settled_order_def using Gv by auto
  have gH: "\<forall>s<n. \<exists>xs. well_formed_stack ?M s xs"
    using Gv Gsq by (auto simp: well_formed_stack_def doubly_linked_def intro!: exI[of _ "[]"])
  have gC: "\<forall>x<n. \<forall>u<n. \<exists>ys. well_formed_sources_via ?M x u ys"
    using Gsq by (auto simp: well_formed_sources_via_def intro!: exI[of _ "[]"])
  have gQ: "well_formed_queue ?M" using G17 Gv by (auto simp: well_formed_queue_def queue_list_def)
  have W: "well_formed_memory ?M" unfolding well_formed_memory_def using hd gG gPS gL gH gC gQ by blast
  have A: "alpha ?M = initial_state"
    unfolding alpha_defs initial_state_def using Gsq Gv G17 G21
    by (auto simp: fun_eq_iff region_row_def)
  show ?thesis using W A by blast
qed


subsection \<open>Specifications of the set-up loops\<close>

lemma header_ok_region_set[simp]: "header_ok mem \<Longrightarrow> header_ok (region_set k i v mem)"
  unfolding header_ok_def using region_set_header by simp

lemma header_memory_0: "header_memory 0 = replicate (memory_size n m') 0"
  unfolding header_memory_def by (simp add: map_replicate_const)

lemma memory_size_eq: "memory_size n m' = 24 + 13 * (n * n) + 5 * n + 3 * m'"
  by (simp add: region_base_vals)

lemma memory_size_word_bound: "memory_size n m' < word_bound" by (rule memory_size_lt)

lemma region_base_Suc_lt: "k < num_regions \<Longrightarrow> region_base n m' k + region_size n m' k < word_bound"
  using region_base_mono[of "Suc k" num_regions n m'] memory_size_lt by (simp add: region_base_Suc memory_size_def)

lemma region_size_prog_spec: "region_size_prog n m' k \<le> SPEC (\<lambda>r. r = region_size n m' k) (\<lambda>_. each_operation 10)"
proof -
  have n1: "n + 1 < word_bound" using memory_size_lt memory_size_eq by linarith
  show ?thesis
    unfolding region_size_prog_def SPEC_def arith_defs
    apply (spec_vcg rules: )
    using nn_lt n1 apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: region_size_def)?\<close>)
    done
qed

lemma header_body_spec:
  assumes "k < 22"
  shows "header_body n m' (k, region_base n m' k, header_memory k)
    \<le> SPEC (\<lambda>(k', b', r). k' = Suc k \<and> b' = region_base n m' (Suc k) \<and> r = header_memory (Suc k)) (\<lambda>_. each_operation 20)"
proof -
  have a: "k < length (header_memory k)" using assms num_regions_le_memory_size by (simp add: header_memory_def num_regions_22)
  have b: "region_base n m' k + region_size n m' k < word_bound" using region_base_Suc_lt assms by (simp add: num_regions_22)
  have c: "k + 1 < word_bound" using assms memory_size_lt memory_size_eq by linarith
  show ?thesis
    unfolding header_body_def SPEC_def arith_defs
    apply (spec_vcg rules: upd_rule gwp_SPEC_final[OF region_size_prog_spec])
    using assms a b c apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: header_memory_upd assms region_base_Suc)?\<close>)
    done
qed

lemma header_loop_spec:
  assumes "mem0 = header_memory 0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, b, mem). less_op k 22) (header_body n m') (0, 22, mem0)
    \<le> SPEC (\<lambda>(k, b, mem). mem = initial_memory 0 0) (\<lambda>_. each_operation 553)"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(k, b, mem). k \<le> 22 \<and> b = region_base n m' k \<and> mem = header_memory k"
        and E = "\<lambda>(k, b, mem). 25 * (22 - k)" and B = "\<lambda>(k, b, mem). k < 22" and cb = 1
        and cf = "\<lambda>_ _. 20"]])
  subgoal using assms by (simp add: region_base_vals)
  subgoal for st by (cases st) (simp add: less_op_spec)
  subgoal for st
    by (cases st) (auto intro!: SPEC_conseq[OF header_body_spec])
  subgoal for st by (cases st) (auto simp: header_memory_num_regions intro!: each_operation_mono)
  done

lemma offset_body_spec:
  assumes "x < Suc n"
  shows "offset_body off (x, initial_memory x 0) \<le> SPEC (\<lambda>(x', r). x' = Suc x \<and> r = initial_memory (Suc x) 0) (\<lambda>_. each_operation 15)"
proof -
  have a: "x < length off" using assms off_len by simp
  have b: "x + 1 < word_bound" using assms memory_size_lt memory_size_eq by linarith
  show ?thesis
    unfolding offset_body_def SPEC_def arith_defs
    apply (spec_vcg rules: nth_rule mem_write_rule)
    using assms a b header_initial_memory apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: initial_memory_off assms)?\<close>)
    done
qed

lemma off_loop_spec:
  assumes "mem0 = initial_memory 0 0" "n1 = Suc n"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, mem). less_op x n1) (offset_body off) (0, mem0)
    \<le> SPEC (\<lambda>(x, mem). mem = initial_memory (Suc n) 0) (\<lambda>_. each_operation (20 * n + 23))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(x, mem). x \<le> Suc n \<and> mem = initial_memory x 0"
        and E = "\<lambda>(x, mem). 20 * (Suc n - x)" and B = "\<lambda>(x, mem). x < Suc n" and cb = 1
        and cf = "\<lambda>_ _. 15"]])
  subgoal using assms by simp
  subgoal for st using assms by (cases st) (simp add: less_op_spec)
  subgoal for st
    by (cases st) (auto intro!: SPEC_conseq[OF offset_body_spec])
  subgoal for st by (cases st) (auto intro!: each_operation_mono)
  done

lemma edge_body_spec:
  assumes "j < m'"
  shows "edge_body dst wt (j, initial_memory (Suc n) j)
    \<le> SPEC (\<lambda>(j', r). j' = Suc j \<and> r = initial_memory (Suc n) (Suc j)) (\<lambda>_. each_operation 20)"
proof -
  have a: "j < length dst" "j < length wt" using assms wt_len by simp_all
  have b: "j + 1 < word_bound" using assms memory_size_lt memory_size_eq by linarith
  show ?thesis
    unfolding edge_body_def SPEC_def arith_defs
    apply (spec_vcg rules: nth_rule mem_write_rule)
    using assms a b header_initial_memory apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: initial_memory_edge assms)?\<close>)
    done
qed

lemma edge_loop_spec:
  assumes "mem0 = initial_memory (Suc n) 0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). less_op j m') (edge_body dst wt) (0, mem0)
    \<le> SPEC (\<lambda>(j, mem). mem = initial_memory (Suc n) m') (\<lambda>_. each_operation (25 * m' + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(j, mem). j \<le> m' \<and> mem = initial_memory (Suc n) j"
        and E = "\<lambda>(j, mem). 25 * (m' - j)" and B = "\<lambda>(j, mem). j < m'" and cb = 1
        and cf = "\<lambda>_ _. 20"]])
  subgoal using assms by simp
  subgoal for st by (cases st) (simp add: less_op_spec)
  subgoal for st
    by (cases st) (auto intro!: SPEC_conseq[OF edge_body_spec])
  subgoal for st by (cases st) (auto intro!: each_operation_mono)
  done

lemma setup_prog_spec:
  "setup_prog n m' off dst wt \<le> SPEC (\<lambda>r. r = initial_memory (Suc n) m') (\<lambda>_. each_operation (memory_size n m' + 20 * n + 25 * m' + 600))"
proof -
  have M: "24 + 13 * (n * n) + 5 * n + 3 * m' < word_bound" using memory_size_lt memory_size_eq by simp
  show ?thesis
    unfolding setup_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF mul_op_spec] new_rule
        gwp_SPEC_final[OF header_loop_spec] gwp_SPEC_final[OF off_loop_spec]
        gwp_SPEC_final[OF edge_loop_spec] gwp_case_prod)
    using M nn_lt apply (all \<open>(not_cost, (simp add: header_memory_0 memory_size_eq; fail))?\<close>)
    apply (all \<open>(post' simps: memory_size_eq)?\<close>)
    done
qed

end

end
