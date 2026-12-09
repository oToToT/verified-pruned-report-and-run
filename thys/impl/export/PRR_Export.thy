section \<open>The APSP entry points and the export\<close>
theory PRR_Export
  imports PRR_Variants_Impl.PRR_Bulldoze_Impl
begin

text \<open>Each variation runs inside the same wrapper as PR\&R (Bellman-Ford, reweighting,
  output), so the entry points share their specification \<open>apsp_result\<close>.\<close>

definition bull_apsp_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "bull_apsp_prog = apsp_with bull_prog"

sepref_register bull_apsp_prog

sepref_def bull_apsp_impl is "uncurry4 bull_apsp_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a int64_array_assn\<^sup>k \<rightarrow>\<^sub>a int64_array_assn"
  unfolding bull_apsp_prog_def apsp_with_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? apply (annot_sint_const "TYPE(64)")? by sepref

context apsp_csr
begin

lemma bull_prog_reweighted_weights:
  assumes N: "\<not> J.negative_cycle" and wl: "wl = reweighted_weights"
  shows "bull_prog n mm off dst wl \<le> SPEC (\<lambda>mem. (\<forall>s<n. \<forall>t<n. apsp_out n mem s t = DW s t) \<and> length mem = memory_size n mm)
    (\<lambda>_. each_operation (3000 * ((n + 1) * (n + mm + 1))))"
  using prr_csr.bull_prog_spec[OF prr_reweighted_weights[OF N]] wl by simp

lemma bull_apsp_prog_spec:
  "bull_apsp_prog n mm off dst wt \<le> SPEC apsp_result (\<lambda>_. each_operation (3100 * ((n + 1) * (n + mm + 1))))"
  unfolding bull_apsp_prog_def by (rule apsp_with_spec, rule bull_prog_reweighted_weights)

text \<open>The end-to-end result for Bulldoze: the same output and bound as \<open>apsp_impl\<close>.\<close>
theorem bull_apsp_impl_correct:
  "llvm_htriple
     ($each_operation (3100 * ((n + 1) * (n + mm + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)
     (bull_apsp_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS out. \<up>(apsp_result out) ** int64_array_assn out r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn mm mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt int64_array_assn wt wti)"
  apply (rule Z.ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule bull_apsp_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using bull_apsp_prog_spec unfolding SPEC_REST_emb'_conv .

end

text \<open>The helper functions are inlined into the entry points. This only affects code
  generation.\<close>
declare
  set_flag_impl_def[llvm_inline] bull_advance_impl_def[llvm_inline] bull_consider_impl_def[llvm_inline]
  bull_edge_body_impl_def[llvm_inline] bull_step_impl_def[llvm_inline] bull_source_cond_impl_def[llvm_inline]
  bull_source_body_impl_def[llvm_inline] bull_source_impl_def[llvm_inline] bull_phase_body_impl_def[llvm_inline]
  bull_phase_impl_def[llvm_inline] unfinished_body_impl_def[llvm_inline] unfinished_impl_def[llvm_inline]
  min_len_body_impl_def[llvm_inline] min_len_impl_def[llvm_inline] is_active_impl_def[llvm_inline]
  ireport_on_body_impl_def[llvm_inline] ireport_on_impl_def[llvm_inline] scan_on_body_impl_def[llvm_inline]
  areport_on_step_impl_def[llvm_inline] pop_all_on_impl_def[llvm_inline] run_on_body_impl_def[llvm_inline]
  run_on_impl_def[llvm_inline] bull_rr_impl_def[llvm_inline] bull_rounds_body_impl_def[llvm_inline]
  bull_rounds_impl_def[llvm_inline] bull_impl_def[llvm_inline]

export_llvm
  "apsp_impl :: 64 word \<Rightarrow> 64 word \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr llM"
    is "int64_t *prr_apsp(int64_t, int64_t, int64_t*, int64_t*, int64_t*)"
  "bull_apsp_impl :: 64 word \<Rightarrow> 64 word \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr llM"
    is "int64_t *prr_bulldoze_apsp(int64_t, int64_t, int64_t*, int64_t*, int64_t*)"
  file "../../../build/generated/prr.ll"

end
