section \<open>The Bull+DP variation in LLVM\<close>
theory PRR_Bulldoze_Double_Pruned_Impl
  imports PRR_Double_Pruned_Impl "PRR_Variants.PRR_Bulldoze_Double_Pruned"
begin

text \<open>
  The arrays of the Double-Pruned implementation and the finished flags of the Bulldoze
  implementation. A Bulldoze step makes three passes over the out-edges of \<open>s\<close>: the pass
  of the Bulldoze implementation advances the pointers, a second pass relaxes the edges
  behind the Found candidates (\<open>guarded_relax_dp\<close>), and a second run of the first pass,
  which no longer moves any pointer, compares the candidates on the relaxed distances.
  Report-and-Run uses the Report of the Double-Pruned implementation for the active
  sources.
\<close>

subsection \<open>Programs\<close>

definition grelax_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<times> nat list \<Rightarrow> (nat \<times> nat list \<times> nat list, ecost) nrest" where
  "grelax_body n s st = (case st of (j, mem, cA) \<Rightarrow> doN {
     u \<leftarrow> read_target mem j;
     p \<leftarrow> read_edge_pointer mem j;
     len \<leftarrow> read_settled_order_length mem u;
     f \<leftarrow> less_op p len;
     (mem, cA) \<leftarrow> MIf f (doN {
         v \<leftarrow> read_settled_order n mem u p;
         e \<leftarrow> eq_op v u;
         x \<leftarrow> MIf e (RETURNT s) (read_parent n mem u v);
         nx \<leftarrow> read_unsettled n mem s x;
         MIf nx (RETURNT (mem, cA)) (doN {
           k \<leftarrow> cache_code n x v;
           c \<leftarrow> mop_array_nth cA j;
           hit \<leftarrow> eq_op c k;
           MIf hit (RETURNT (mem, cA)) (doN {
             w \<leftarrow> MIf e (read_weight mem j) (dist_weight n mem u x v);
             mem \<leftarrow> relax_prog n mem s x v w;
             cA \<leftarrow> mop_array_upd cA j k;
             RETURNT (mem, cA) }) }) })
       (RETURNT (mem, cA));
     j \<leftarrow> add_op j 1;
     RETURNT (j, mem, cA) })"

text \<open>A Bulldoze step. The result is 0 (Settled), 1 (Blocked) or 2 (Finished).\<close>
definition bdp_step_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays \<times> nat, ecost) nrest" where
  "bdp_step_prog n finA s X = (case X of (mem, spA, cA) \<Rightarrow> doN {
     lo \<leftarrow> read_offset mem s;
     s1 \<leftarrow> add_op s 1;
     hi \<leftarrow> read_offset mem s1;
     (j, b0, c0, d0, h0, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, blk, c, kd, kh, mem). less_op j hi) (bull_edge_body n finA s)
       (lo, False, 0, 0, 0, mem);
     (j, mem, cA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem, cA). less_op j hi) (grelax_body n s) (lo, mem, cA);
     (j, blk, c, kd, kh, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, blk, c, kd, kh, mem). less_op j hi) (bull_edge_body n finA s)
       (lo, False, 0, 0, 0, mem);
     MIf blk (RETURNT ((mem, spA, cA), 1)) (doN {
       z \<leftarrow> eq_op c 0;
       MIf z (RETURNT ((mem, spA, cA), 2)) (doN {
         x \<leftarrow> sub_op c 1;
         mem \<leftarrow> settle_dp_prog n mem s x;
         RETURNT ((mem, spA, cA), 0) }) }) })"

definition bdp_source_cond :: "dp_arrays \<times> nat \<Rightarrow> (bool, ecost) nrest" where
  "bdp_source_cond st = (case st of (X, r) \<Rightarrow> eq_op r 0)"

definition bdp_source_body :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<times> nat \<Rightarrow> (dp_arrays \<times> nat, ecost) nrest" where
  "bdp_source_body n finA s st = (case st of (X, r) \<Rightarrow> bdp_step_prog n finA s X)"

definition bdp_source_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays \<times> bool, ecost) nrest" where
  "bdp_source_prog n finA s X = doN {
     (X, r) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) bdp_source_cond (bdp_source_body n finA s) (X, 0);
     f \<leftarrow> eq_op r 2;
     RETURNT (X, f) }"

definition bdp_phase_body :: "nat \<Rightarrow> nat \<times> dp_arrays \<times> nat list \<Rightarrow> (nat \<times> dp_arrays \<times> nat list, ecost) nrest" where
  "bdp_phase_body n st = (case st of (s, X, finA) \<Rightarrow> doN {
     f \<leftarrow> mop_array_nth finA s;
     z \<leftarrow> eq_op f 0;
     (X, fs) \<leftarrow> MIf z (bdp_source_prog n finA s X) (RETURNT (X, False));
     finA \<leftarrow> MIf fs (set_flag finA s 1) (RETURNT finA);
     s \<leftarrow> add_op s 1;
     RETURNT (s, X, finA) })"

definition bdp_phase_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat list \<Rightarrow> (dp_arrays \<times> nat list, ecost) nrest" where
  "bdp_phase_prog n X finA = doN {
     (s, X, finA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, X, finA). less_op s n) (bdp_phase_body n) (0, X, finA);
     RETURNT (X, finA) }"

definition run_on_dp_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<times> nat list \<Rightarrow> (nat \<times> nat list \<times> nat list, ecost) nrest" where
  "run_on_dp_body n mu st = (case st of (i, mem, finA) \<Rightarrow> doN {
     a \<leftarrow> is_active mem finA mu i;
     (mem, finA) \<leftarrow> MIf a (doN {
         he \<leftarrow> read_stack_empty mem i;
         MIf he (doN { finA \<leftarrow> set_flag finA i 1; RETURNT (mem, finA) })
           (doN { x \<leftarrow> read_stack_top mem i; mem \<leftarrow> settle_dp_prog n mem i x; RETURNT (mem, finA) }) })
       (RETURNT (mem, finA));
     i \<leftarrow> add_op i 1;
     RETURNT (i, mem, finA) })"

definition run_on_dp_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat list, ecost) nrest" where
  "run_on_dp_prog n mu mem finA = doN {
     (i, mem, finA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem, finA). less_op i n) (run_on_dp_body n mu) (0, mem, finA);
     RETURNT (mem, finA) }"

text \<open>The Report-and-Run Phase.\<close>
definition bdp_rr_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat list \<Rightarrow> (dp_arrays \<times> nat list, ecost) nrest" where
  "bdp_rr_prog n X finA = (case X of (mem, spA, cA) \<Rightarrow> doN {
     mu \<leftarrow> min_len_prog n mem finA;
     m \<leftarrow> read_offset mem n;
     (mem, spA, cA) \<leftarrow> report_dp_prog n m False finA mu (mem, spA, cA);
     (mem, finA) \<leftarrow> run_on_dp_prog n mu mem finA;
     RETURNT ((mem, spA, cA), finA) })"

definition bdp_rounds_body :: "nat \<Rightarrow> bool \<times> dp_arrays \<times> nat list \<Rightarrow> (bool \<times> dp_arrays \<times> nat list, ecost) nrest" where
  "bdp_rounds_body n st = (case st of (go, X, finA) \<Rightarrow> doN {
     (X, finA) \<leftarrow> bdp_phase_prog n X finA;
     u \<leftarrow> unfinished_prog n finA;
     MIf u (doN {
       (X, finA) \<leftarrow> bdp_rr_prog n X finA;
       u \<leftarrow> unfinished_prog n finA;
       RETURNT (u, X, finA) })
     (RETURNT (False, X, finA)) })"

definition bdp_rounds_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat list \<Rightarrow> (dp_arrays \<times> nat list, ecost) nrest" where
  "bdp_rounds_prog n X finA = doN {
     go \<leftarrow> unfinished_prog n finA;
     (go, X, finA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(go, X, finA). RETURNT go) (bdp_rounds_body n) (go, X, finA);
     RETURNT (X, finA) }"

definition bdp_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "bdp_prog n m offA dstA wtA = doN {
     mem \<leftarrow> setup_prog n m offA dstA wtA;
     mem \<leftarrow> init_dp_prog n mem;
     nn \<leftarrow> mul_op n n;
     spA \<leftarrow> mop_array_new nat64_assn 0 nn;
     cA \<leftarrow> mop_array_new nat64_assn 0 m;
     finA \<leftarrow> mop_array_new nat64_assn 0 n;
     ((mem, spA, cA), finA) \<leftarrow> bdp_rounds_prog n (mem, spA, cA) finA;
     RETURNT mem }"

sepref_register grelax_body bdp_step_prog bdp_source_cond bdp_source_body bdp_source_prog bdp_phase_body bdp_phase_prog
  run_on_dp_body run_on_dp_prog bdp_rr_prog bdp_rounds_body bdp_rounds_prog bdp_prog

sepref_def grelax_body_impl is "uncurry2 grelax_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding grelax_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_step_impl is "uncurry3 bdp_step_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_assn"
  unfolding bdp_step_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_source_cond_impl is "bdp_source_cond" :: "(dp_arrays_assn \<times>\<^sub>a nat64_assn)\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding bdp_source_cond_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_source_body_impl is "uncurry3 bdp_source_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (dp_arrays_assn \<times>\<^sub>a nat64_assn)\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_assn"
  unfolding bdp_source_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_source_impl is "uncurry3 bdp_source_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn \<times>\<^sub>a bool1_assn"
  unfolding bdp_source_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_phase_body_impl is "uncurry bdp_phase_body"
  :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bdp_phase_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_phase_impl is "uncurry2 bdp_phase_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bdp_phase_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_on_dp_body_impl is "uncurry2 run_on_dp_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding run_on_dp_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_on_dp_impl is "uncurry3 run_on_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding run_on_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_rr_impl is "uncurry2 bdp_rr_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bdp_rr_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_rounds_body_impl is "uncurry bdp_rounds_body"
  :: "nat64_assn\<^sup>k *\<^sub>a (bool1_assn \<times>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bdp_rounds_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_rounds_impl is "uncurry2 bdp_rounds_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bdp_rounds_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bdp_impl is "uncurry4 bdp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding bdp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

end
