section \<open>The complete algorithm and its Hoare triple\<close>
theory PRR_Main
  imports PRR_Core.PRR_Setup PRR_Core.PRR_Rounds
begin

subsection \<open>The program\<close>

definition prr_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "prr_prog n m offA dstA wtA = doN {
     mem \<leftarrow> setup_prog n m offA dstA wtA;
     mem \<leftarrow> init_prog n mem;
     rounds_prog n mem }"

sepref_register prr_prog

sepref_def prr_impl is "uncurry4 prr_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding prr_prog_def nres_acost_bind_assoc by sepref

text \<open>The helper functions are inlined into one LLVM function. This only affects code
  generation: the refinement theorems are those proved above.\<close>
declare
  mem_read_impl_def[llvm_inline]
  mem_write_impl_def[llvm_inline]
  matrix_index_impl_def[llvm_inline]
  settled_order_push_impl_def[llvm_inline]
  stack_remove_impl_def[llvm_inline]
  stack_push_impl_def[llvm_inline]
  sources_via_push_impl_def[llvm_inline]
  queue_push_impl_def[llvm_inline]
  queue_pop_impl_def[llvm_inline]
  read_unsettled_impl_def[llvm_inline]
  read_distance_none_impl_def[llvm_inline]
  read_distance_value_impl_def[llvm_inline]
  read_distance_edges_impl_def[llvm_inline]
  read_parent_impl_def[llvm_inline]
  read_first_hop_impl_def[llvm_inline]
  read_key_value_impl_def[llvm_inline]
  read_key_edges_impl_def[llvm_inline]
  read_stack_empty_impl_def[llvm_inline]
  read_stack_top_impl_def[llvm_inline]
  read_not_in_stack_impl_def[llvm_inline]
  read_not_in_queue_impl_def[llvm_inline]
  read_queue_empty_impl_def[llvm_inline]
  read_settled_order_length_impl_def[llvm_inline]
  read_settled_order_impl_def[llvm_inline]
  read_edge_pointer_impl_def[llvm_inline]
  read_sources_via_head_impl_def[llvm_inline]
  read_offset_impl_def[llvm_inline]
  read_target_impl_def[llvm_inline]
  read_weight_impl_def[llvm_inline]
  write_distance_impl_def[llvm_inline]
  write_stack_key_impl_def[llvm_inline]
  write_parent_impl_def[llvm_inline]
  write_first_hop_impl_def[llvm_inline]
  write_settled_impl_def[llvm_inline]
  write_edge_pointer_impl_def[llvm_inline]
  read_sources_via_next_impl_def[llvm_inline]
  lex_less3_impl_def[llvm_inline]
  relax_impl_def[llvm_inline]
  settle_mark_impl_def[llvm_inline]
  offer_impl_def[llvm_inline]
  region_size_prog_impl_def[llvm_inline]
  header_body_impl_def[llvm_inline]
  offset_body_impl_def[llvm_inline]
  edge_body_impl_def[llvm_inline]
  setup_impl_def[llvm_inline]
  relax_body_impl_def[llvm_inline]
  relax_all_impl_def[llvm_inline]
  pop_settled_cond_impl_def[llvm_inline]
  pop_settled_body_impl_def[llvm_inline]
  pop_settled_impl_def[llvm_inline]
  settle_impl_def[llvm_inline]
  skip_settled_cond_impl_def[llvm_inline]
  skip_settled_impl_def[llvm_inline]
  initial_report_edge_impl_def[llvm_inline]
  initial_report_body_impl_def[llvm_inline]
  initial_report_impl_def[llvm_inline]
  scan_sources_body_impl_def[llvm_inline]
  additional_report_step_impl_def[llvm_inline]
  queue_nonempty_impl_def[llvm_inline]
  pop_all_impl_def[llvm_inline]
  run_body_impl_def[llvm_inline]
  run_impl_def[llvm_inline]
  round_impl_def[llvm_inline]
  rounds_body_impl_def[llvm_inline]
  rounds_impl_def[llvm_inline]
  init_body_impl_def[llvm_inline]
  init_impl_def[llvm_inline]

text \<open>The LLVM code is exported by \<open>PRR_APSP\<close>, which runs this program on the
  reweighted graph.\<close>

subsection \<open>Reading the result\<close>

text \<open>The output is the memory array. The distance pair of \<open>(s,t)\<close> is stored at
  \<open>22 + s*n + t\<close> (distance) and \<open>22 + n*n + s*n + t\<close> (number of edges plus one,
  0 for unreachable).\<close>
definition apsp_out :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option" where
  "apsp_out n mem s t = (if mem ! (22 + n * n + s * n + t) = 0 then None
     else Some (mem ! (22 + s * n + t), mem ! (22 + n * n + s * n + t) - 1))"

text \<open>The arithmetic of the final bound.\<close>
lemma final_arith:
  fixes n m R S p0 p1 p2 :: nat
  assumes "S = 24 + 13 * (n * n) + 5 * n + 3 * m"
    "(R + 10) * (n - 1) \<le> 600 * (m * n) + 400 * (n * n) + 110 * n"
    "p0 \<le> 700 * (n * n) + 1150 * (m * n)" "p1 \<le> p0 + 200 * n"
  shows "S + (20 * n + (25 * m + 600)) + (200 * n + p0 - p1 + 5 + ((R + 10) * (n - 1) + p1 - p2 + 5))
    \<le> 3000 * ((n + 1) * (n + m + 1))"
proof -
  have e: "3000 * ((n + 1) * (n + m + 1)) = 3000 * (n * n) + 3000 * (m * n) + 6000 * n + 3000 * m + 3000"
    by (simp add: algebra_simps)
  have a: "200 * n + p0 - p1 \<le> 200 * n + p0" "(R + 10) * (n - 1) + p1 - p2 \<le> (R + 10) * (n - 1) + p1"
    by simp_all
  show ?thesis using assms(1) e a assms(2-4) by linarith
qed

context prr_csr
begin

lemma distance_apsp_out: "s < n \<Longrightarrow> t < n \<Longrightarrow> distance (alpha mem) s t = apsp_out n mem s t"
  by (simp add: alpha_sel alpha_distance_def region_get_def region_base_vals apsp_out_def add.assoc)

subsection \<open>Correctness and running time\<close>

lemma round_cost_bound: "(round_cost + 10) * (n - 1) \<le> 600 * (m' * n) + 400 * (n * n) + 110 * n"
proof -
  have "(round_cost + 10) * (n - 1) \<le> (round_cost + 10) * n" by simp
  also have "\<dots> = 600 * (m' * n) + 400 * (n * n) + 110 * n" by (simp add: round_cost_def algebra_simps)
  finally show ?thesis .
qed

lemma psi_init': "psi initial_state \<le> 700 * (n * n) + 1150 * (m' * n)"
proof -
  have "700 * (n * (n + m')) + 450 * (n * m') = 700 * (n * n) + 1150 * (m' * n)" by (simp add: algebra_simps)
  then show ?thesis using psi_init by linarith
qed

lemma bound_expand: "3000 * ((n + 1) * (n + m' + 1)) = 3000 * (n * n) + 3000 * (m' * n) + 6000 * n + 3000 * m' + 3000"
  by (simp add: algebra_simps)

lemma well_formed_memory_len: "well_formed_memory mem \<Longrightarrow> length mem = memory_size n m'"
  by (simp add: header_ok_len)

lemma prr_prog_spec:
  "prr_prog n m' off dst wt \<le> SPEC (\<lambda>r. (\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t) \<and> length r = memory_size n m')
     (\<lambda>_. each_operation (3000 * ((n + 1) * (n + m' + 1))))"
  unfolding prr_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF setup_prog_spec] gwp_SPEC_final[OF init_prog_spec]
      gwp_SPEC_final[OF rounds_prog_spec])
  using init_mem apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(rule Some_le_SomeI, rule each_operation_leI, uc_le)?\<close>)
  apply (all \<open>(not_cost, (elim conjE)?, rule final_arith[OF memory_size_eq round_cost_bound psi_init'], assumption)?\<close>)
  apply (all \<open>(auto simp: distance_apsp_out[symmetric] well_formed_memory_len dest: final_correct(2))?\<close>)
  done

lemma ht_from_hnr_simple:
  assumes "hn_refine \<Gamma> c \<Gamma>' R (SPECT (emb Q T))"
  shows "llvm_htriple ($T ** \<Gamma>) c (\<lambda>r. (EXS ra. \<up>(Q ra) ** R ra r) ** \<Gamma>')"
  using ht_from_hnr[where E=TId and \<Phi>=True, of \<Gamma> c \<Gamma>' R Q T] assms
  by (simp add: timerefine_id timerefineA_TId_eq)

text \<open>The end-to-end result: on a graph in CSR form with \<open>n\<close> vertices and \<open>m'\<close> edges,
  the LLVM code returns an array from which \<open>apsp_out\<close> reads the lexicographically
  shortest distance pair \<open>\<delta> s t\<close> for every pair of vertices, in \<open>O(n (n + m))\<close> steps.\<close>
theorem prr_impl_correct:
  "llvm_htriple
     ($each_operation (3000 * ((n + 1) * (n + m' + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)
     (prr_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS mem. \<up>((\<forall>s<n. \<forall>t<n. apsp_out n mem s t = \<delta> s t) \<and> length mem = memory_size n m') ** nat64_array_assn mem r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)"
  apply (rule ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule prr_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using prr_prog_spec unfolding SPEC_REST_emb'_conv .

end

end
