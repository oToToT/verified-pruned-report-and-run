section \<open>The complete algorithm and its Hoare triple\<close>
theory PRR_Main
  imports PRR_Core.PRR_Setup PRR_Core.PRR_Rounds
begin

subsection \<open>The program\<close>

definition prr_c :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "prr_c n m offA dstA wtA = doN {
     mem \<leftarrow> setup_c n m offA dstA wtA;
     mem \<leftarrow> init_c n mem;
     rounds_c n mem }"

sepref_register prr_c

sepref_def prr_impl is "uncurry4 prr_c" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding prr_c_def nres_acost_bind_assoc by sepref

text \<open>The helper functions are inlined into one LLVM function. This only affects code
  generation: the refinement theorems are those proved above.\<close>
declare
  mrd_impl_def[llvm_inline]
  mwr_impl_def[llvm_inline]
  idx_impl_def[llvm_inline]
  Lpush_impl_def[llvm_inline]
  Hrem_impl_def[llvm_inline]
  Hpush_impl_def[llvm_inline]
  Cpush_impl_def[llvm_inline]
  Qpush_impl_def[llvm_inline]
  Qpop_impl_def[llvm_inline]
  rd_unset_impl_def[llvm_inline]
  rd_Dnone_impl_def[llvm_inline]
  rd_Dd_impl_def[llvm_inline]
  rd_Dh_impl_def[llvm_inline]
  rd_P_impl_def[llvm_inline]
  rd_S_impl_def[llvm_inline]
  rd_Kd_impl_def[llvm_inline]
  rd_Kh_impl_def[llvm_inline]
  rd_Hempty_impl_def[llvm_inline]
  rd_Htop_impl_def[llvm_inline]
  rd_Hnotin_impl_def[llvm_inline]
  rd_notinQ_impl_def[llvm_inline]
  rd_Qempty_impl_def[llvm_inline]
  rd_Llen_impl_def[llvm_inline]
  rd_L_impl_def[llvm_inline]
  rd_ptr_impl_def[llvm_inline]
  rd_Chead_impl_def[llvm_inline]
  rd_off_impl_def[llvm_inline]
  rd_dst_impl_def[llvm_inline]
  rd_wt_impl_def[llvm_inline]
  wr_D_impl_def[llvm_inline]
  wr_K_impl_def[llvm_inline]
  wr_P_impl_def[llvm_inline]
  wr_S_impl_def[llvm_inline]
  wr_set_impl_def[llvm_inline]
  wr_ptr_impl_def[llvm_inline]
  rd_Cnext_impl_def[llvm_inline]
  lt3_impl_def[llvm_inline]
  relax_impl_def[llvm_inline]
  settle_mark_impl_def[llvm_inline]
  offer_impl_def[llvm_inline]
  rsz_impl_def[llvm_inline]
  hdr_body_impl_def[llvm_inline]
  off_body_impl_def[llvm_inline]
  edge_body_impl_def[llvm_inline]
  setup_impl_def[llvm_inline]
  relax_body_impl_def[llvm_inline]
  relax_all_impl_def[llvm_inline]
  popc_cond_impl_def[llvm_inline]
  popc_body_impl_def[llvm_inline]
  pop_settled_impl_def[llvm_inline]
  settle_impl_def[llvm_inline]
  skip_cond_impl_def[llvm_inline]
  skip_impl_def[llvm_inline]
  ireport_edge_impl_def[llvm_inline]
  ir_body_impl_def[llvm_inline]
  ir_impl_def[llvm_inline]
  cw_body_impl_def[llvm_inline]
  pop_step_impl_def[llvm_inline]
  qne_impl_def[llvm_inline]
  pop_all_impl_def[llvm_inline]
  run_body_impl_def[llvm_inline]
  run_impl_def[llvm_inline]
  round_impl_def[llvm_inline]
  rounds_body_impl_def[llvm_inline]
  rounds_impl_def[llvm_inline]
  init_body_impl_def[llvm_inline]
  init_impl_def[llvm_inline]

text \<open>The LLVM code is exported together with Johnson's variant, in
  \<open>PRR_Johnson_Impl\<close>.\<close>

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

lemma sD_apsp_out: "s < n \<Longrightarrow> t < n \<Longrightarrow> sD (alpha mem) s t = apsp_out n mem s t"
  by (simp add: alpha_sel aD_def G_def rbase_vals apsp_out_def add.assoc)

subsection \<open>Correctness and running time\<close>

lemma RC_bound: "(RC + 10) * (n - 1) \<le> 600 * (m' * n) + 400 * (n * n) + 110 * n"
proof -
  have "(RC + 10) * (n - 1) \<le> (RC + 10) * n" by simp
  also have "\<dots> = 600 * (m' * n) + 400 * (n * n) + 110 * n" by (simp add: RC_def algebra_simps)
  finally show ?thesis .
qed

lemma psi_init': "psi init_st \<le> 700 * (n * n) + 1150 * (m' * n)"
proof -
  have "700 * (n * (n + m')) + 450 * (n * m') = 700 * (n * n) + 1150 * (m' * n)" by (simp add: algebra_simps)
  then show ?thesis using psi_init by linarith
qed

lemma bound_expand: "3000 * ((n + 1) * (n + m' + 1)) = 3000 * (n * n) + 3000 * (m' * n) + 6000 * n + 3000 * m' + 3000"
  by (simp add: algebra_simps)

lemma wf_len: "wf mem \<Longrightarrow> length mem = msize n m'"
  by (simp add: hdr_len)

lemma prr_c_spec:
  "prr_c n m' off dst wt \<le> SPEC (\<lambda>r. (\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t) \<and> length r = msize n m')
     (\<lambda>_. Uc (3000 * ((n + 1) * (n + m' + 1))))"
  unfolding prr_c_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF setup_c_spec] gwp_SPEC_final[OF init_c_spec]
      gwp_SPEC_final[OF rounds_c_spec])
  using init_mem apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(rule Some_le_SomeI, rule Uc_leI, uc_le)?\<close>)
  apply (all \<open>(not_cost, (elim conjE)?, rule final_arith[OF msize_eq RC_bound psi_init'], assumption)?\<close>)
  apply (all \<open>(auto simp: sD_apsp_out[symmetric] wf_len dest: final_correct(2))?\<close>)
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
     ($Uc (3000 * ((n + 1) * (n + m' + 1)))
      ** hn_ctxt sa n ni ** hn_ctxt sa m' mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ma wt wti)
     (prr_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS mem. \<up>((\<forall>s<n. \<forall>t<n. apsp_out n mem s t = \<delta> s t) \<and> length mem = msize n m') ** ma mem r)
      ** hn_ctxt sa n ni ** hn_ctxt sa m' mi ** hn_ctxt ma off offi ** hn_ctxt ma dst dsti ** hn_ctxt ma wt wti)"
  apply (rule ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule prr_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using prr_c_spec unfolding SPEC_REST_emb'_conv .

end

end
