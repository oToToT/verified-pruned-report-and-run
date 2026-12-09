section \<open>The Bull+DP variation in LLVM\<close>
theory PRR_Bulldoze_Double_Pruned_Impl
  imports PRR_Variants_Impl.PRR_Double_Pruned_Impl "PRR_Variants.PRR_Bulldoze_Double_Pruned"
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

text \<open>The guarded relaxation of \<open>(x,v)\<close> for the out-edge \<open>j\<close> of \<open>s\<close>, with weight \<open>w\<close>.\<close>
definition grelax_try :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat list \<times> nat list, ecost) nrest" where
  "grelax_try n s j mem cA x v w = doN {
     nx \<leftarrow> read_unsettled n mem s x;
     MIf nx (RETURNT (mem, cA)) (doN {
       k \<leftarrow> cache_code n x v;
       c \<leftarrow> mop_array_nth cA j;
       hit \<leftarrow> eq_op c k;
       MIf hit (RETURNT (mem, cA)) (doN {
         mem \<leftarrow> relax_prog n mem s x v w;
         cA \<leftarrow> mop_array_upd cA j k;
         RETURNT (mem, cA) }) }) }"

definition grelax_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<times> nat list \<Rightarrow> (nat \<times> nat list \<times> nat list, ecost) nrest" where
  "grelax_body n s st = (case st of (j, mem, cA) \<Rightarrow> doN {
     u \<leftarrow> read_target mem j;
     p \<leftarrow> read_edge_pointer mem j;
     len \<leftarrow> read_settled_order_length mem u;
     f \<leftarrow> less_op p len;
     (mem, cA) \<leftarrow> MIf f (doN {
         v \<leftarrow> read_settled_order n mem u p;
         e \<leftarrow> eq_op v u;
         MIf e (doN { w \<leftarrow> read_weight mem j; grelax_try n s j mem cA s v w })
           (doN { x \<leftarrow> read_parent n mem u v; w \<leftarrow> dist_weight n mem u x v; grelax_try n s j mem cA x v w }) })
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

definition run_on_dp_arrays :: "nat \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> nat list \<Rightarrow> (dp_arrays \<times> nat list, ecost) nrest" where
  "run_on_dp_arrays n mu X finA = (case X of (mem, spA, cA) \<Rightarrow> doN {
     (mem, finA) \<leftarrow> run_on_dp_prog n mu mem finA;
     RETURNT ((mem, spA, cA), finA) })"

text \<open>The Report-and-Run Phase.\<close>
definition bdp_rr_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat list \<Rightarrow> (dp_arrays \<times> nat list, ecost) nrest" where
  "bdp_rr_prog n X finA = (case X of (mem, spA, cA) \<Rightarrow> doN {
     mu \<leftarrow> min_len_prog n mem finA;
     m \<leftarrow> read_offset mem n;
     X \<leftarrow> report_dp_prog n m False finA mu (mem, spA, cA);
     run_on_dp_arrays n mu X finA })"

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

sepref_register grelax_try grelax_body bdp_step_prog bdp_source_cond bdp_source_body bdp_source_prog bdp_phase_body bdp_phase_prog
  run_on_dp_body run_on_dp_prog run_on_dp_arrays bdp_rr_prog bdp_rounds_body bdp_rounds_prog bdp_prog

sepref_def grelax_try_impl is "uncurry7 grelax_try"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d
      *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding grelax_try_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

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

sepref_def run_on_dp_arrays_impl is "uncurry3 run_on_dp_arrays"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn \<times>\<^sub>a nat64_array_assn"
  unfolding run_on_dp_arrays_def by sepref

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

subsection \<open>The step\<close>

context prr_csr
begin

lemma grelax_try_spec:
  assumes W: "wf_dp (mem, spA, cA)" and sxv: "s < n" "x < n" "v < n" and j: "j < m'"
    and xv: "(x, v) \<in> set es'" and w: "w = w' x v"
    and D: "settled (alpha mem) s x \<Longrightarrow> distance (alpha mem) s x \<noteq> None
      \<and> fst (the (distance (alpha mem) s x)) + w' x v < word_bound \<and> snd (the (distance (alpha mem) s x)) + 2 < word_bound"
  shows "grelax_try n s j mem cA x v w \<le> SPEC (\<lambda>(r, cA'). wf_dp (r, spA, cA') \<and> beta (r, spA, cA')
      = (if settled (alpha mem) s x \<and> cache_of cA j \<noteq> Some (x, v)
         then (relax s x v (alpha mem), \<lparr>stack_pred = sp_of spA, cache = (cache_of cA)(j := Some (x, v))\<rparr>)
         else beta (mem, spA, cA))) (\<lambda>_. each_operation 190)"
  unfolding grelax_try_def SPEC_def
  apply (spec_vcg rules: read_write_rules cache_code_rule nth_rule upd_rule gwp_SPEC_final[OF eq_op_spec]
      gwp_SPEC_final[OF relax_prog_spec])
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms beta_def cache_of_Suc)?\<close>)
  done

lemma grelax_body_spec:
  assumes W: "wf_dp (mem, spA, cA)" and s: "s < n" and j: "off ! s \<le> j" "j < off ! Suc s"
    and I: "inv_rows_dp (beta (mem, spA, cA))"
  shows "grelax_body n s (j, mem, cA) \<le> SPEC (\<lambda>(j', r, cA'). j' = Suc j \<and> wf_dp (r, spA, cA')
      \<and> beta (r, spA, cA') = guarded_relax_dp s j (beta (mem, spA, cA))) (\<lambda>_. each_operation 290)"
proof -
  have jm: "j < m'" and esj: "es' ! j = (s, dst ! j)" using edge_in_out[OF s j] by auto
  define u where "u = dst ! j"
  have un: "u < n" using dst_V[OF jm] by (simp add: u_def)
  have W0: "well_formed_memory mem" using W by simp
  have R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (beta (mem, spA, cA)) v" using I by (simp add: inv_rows_dp_def)
  note RU = R[OF un] and RS = R[OF s]
  note RSD = inv_row_dp_D[OF RS]
  have RSo: "row_ok (alpha mem) s" using row_okI[OF RSD(1) RSD(2) s] by simp
  have Dx: "\<And>x. settled (alpha mem) s x \<Longrightarrow> distance (alpha mem) s x \<noteq> None" using settled_distance(2)[OF RS] by simp
  have suE: "(s, u) \<in> set es'" using nth_mem[of j es'] jm esj by (simp add: u_def)
  have wsu: "wt ! j = w' s u" using csr_weight_nth[OF jm] es'_nth[OF jm] esj by (simp add: u_def)
  have Lu: "\<And>p. p < length (settled_order (alpha mem) u) \<Longrightarrow> settled_order (alpha mem) u ! p < n"
    using L_range[OF W0 un] .
  have DE: "\<And>v. v \<in> set (settled_order (alpha mem) u) \<Longrightarrow> v \<noteq> u \<Longrightarrow> (parent (alpha mem) u v, v) \<in> set es'
      \<and> distance (alpha mem) u v \<noteq> None \<and> distance (alpha mem) u (parent (alpha mem) u v) \<noteq> None
      \<and> fst (the (distance (alpha mem) u v)) = fst (the (distance (alpha mem) u (parent (alpha mem) u v))) + w' (parent (alpha mem) u v) v"
  proof -
    fix v assume vL: "v \<in> set (settled_order (alpha mem) u)" and vu: "v \<noteq> u"
    have C: "v \<in> set (settled_order (fst (beta (mem, spA, cA))) u) \<or> (stack (fst (beta (mem, spA, cA))) u \<noteq> [] \<and> v = hd (stack (fst (beta (mem, spA, cA))) u))"
      using vL by simp
    show "(parent (alpha mem) u v, v) \<in> set es'
      \<and> distance (alpha mem) u v \<noteq> None \<and> distance (alpha mem) u (parent (alpha mem) u v) \<noteq> None
      \<and> fst (the (distance (alpha mem) u v)) = fst (the (distance (alpha mem) u (parent (alpha mem) u v))) + w' (parent (alpha mem) u v) v"
      using deliver_edge[OF RU C vu un] deliver_weight[OF RU C vu un] by simp
  qed
  have pn: "\<And>v. v \<in> set (settled_order (alpha mem) u) \<Longrightarrow> v \<noteq> u \<Longrightarrow> parent (alpha mem) u v < n" using DE es'_V by blast
  have wle: "\<And>x v. (x, v) \<in> set es' \<Longrightarrow> w' x v \<le> max_weight wt" using w'_le_max_weight by blast
  have RX: "\<And>x. settled (alpha mem) s x \<Longrightarrow> fst (the (distance (alpha mem) s x)) + max_weight wt < word_bound
      \<and> snd (the (distance (alpha mem) s x)) + 2 < word_bound" using RSo Dx by (fastforce simp: row_ok_def)
  have j1: "j + 1 < word_bound" using jm m_lt by simp
  have F2: "\<forall>p. p < length (settled_order (alpha mem) u) \<longrightarrow> settled_order (alpha mem) u ! p \<noteq> u \<longrightarrow>
      parent (alpha mem) u (settled_order (alpha mem) u ! p) < n
      \<and> (parent (alpha mem) u (settled_order (alpha mem) u ! p), settled_order (alpha mem) u ! p) \<in> set es'
      \<and> distance (alpha mem) u (settled_order (alpha mem) u ! p) \<noteq> None
      \<and> distance (alpha mem) u (parent (alpha mem) u (settled_order (alpha mem) u ! p)) \<noteq> None
      \<and> fst (the (distance (alpha mem) u (parent (alpha mem) u (settled_order (alpha mem) u ! p))))
         \<le> fst (the (distance (alpha mem) u (settled_order (alpha mem) u ! p)))
      \<and> fst (the (distance (alpha mem) u (settled_order (alpha mem) u ! p)))
         - fst (the (distance (alpha mem) u (parent (alpha mem) u (settled_order (alpha mem) u ! p))))
         = w' (parent (alpha mem) u (settled_order (alpha mem) u ! p)) (settled_order (alpha mem) u ! p)"
  proof (intro allI impI)
    fix p assume p: "p < length (settled_order (alpha mem) u)" and vu: "settled_order (alpha mem) u ! p \<noteq> u"
    have vL: "settled_order (alpha mem) u ! p \<in> set (settled_order (alpha mem) u)" using p by simp
    note D = DE[OF vL vu]
    show "parent (alpha mem) u (settled_order (alpha mem) u ! p) < n
      \<and> (parent (alpha mem) u (settled_order (alpha mem) u ! p), settled_order (alpha mem) u ! p) \<in> set es'
      \<and> distance (alpha mem) u (settled_order (alpha mem) u ! p) \<noteq> None
      \<and> distance (alpha mem) u (parent (alpha mem) u (settled_order (alpha mem) u ! p)) \<noteq> None
      \<and> fst (the (distance (alpha mem) u (parent (alpha mem) u (settled_order (alpha mem) u ! p))))
         \<le> fst (the (distance (alpha mem) u (settled_order (alpha mem) u ! p)))
      \<and> fst (the (distance (alpha mem) u (settled_order (alpha mem) u ! p)))
         - fst (the (distance (alpha mem) u (parent (alpha mem) u (settled_order (alpha mem) u ! p))))
         = w' (parent (alpha mem) u (settled_order (alpha mem) u ! p)) (settled_order (alpha mem) u ! p)"
      using D pn[OF vL vu] by simp
  qed
  have F3: "\<forall>x v. settled (alpha mem) s x \<longrightarrow> (x, v) \<in> set es' \<longrightarrow> distance (alpha mem) s x \<noteq> None
      \<and> fst (the (distance (alpha mem) s x)) + w' x v < word_bound \<and> snd (the (distance (alpha mem) s x)) + 2 < word_bound"
    using RX Dx wle by (meson add_le_mono le_less_trans order_refl)
  have GR: "guarded_relax_dp s j (alpha mem, \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>) = (let st = alpha mem; a = \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr> in
      if \<not> edge_pointer st j < length (settled_order st u) then (st, a) else
      (let v = settled_order st u ! edge_pointer st j; x = (if v = u then s else parent st u v) in
       if settled st s x \<and> cache a j \<noteq> Some (x, v) then (relax s x v st, a\<lparr>cache := (cache a)(j := Some (x, v))\<rparr>) else (st, a)))"
    by (auto simp: guarded_relax_dp_def beta_def edge_found_def edge_candidate_def esj u_def Let_def)
  define p0 where "p0 = edge_pointer (alpha mem) j"
  define v0 where "v0 = settled_order (alpha mem) (dst ! j) ! p0"
  have GE: "\<not> p0 < length (settled_order (alpha mem) (dst ! j)) \<Longrightarrow> guarded_relax_dp s j (beta (mem, spA, cA)) = beta (mem, spA, cA)"
    "p0 < length (settled_order (alpha mem) (dst ! j)) \<Longrightarrow> v0 = dst ! j \<Longrightarrow> guarded_relax_dp s j (beta (mem, spA, cA))
      = (if settled (alpha mem) s s \<and> cache_of cA j \<noteq> Some (s, v0)
         then (relax s s v0 (alpha mem), \<lparr>stack_pred = sp_of spA, cache = (cache_of cA)(j := Some (s, v0))\<rparr>)
         else beta (mem, spA, cA))"
    "p0 < length (settled_order (alpha mem) (dst ! j)) \<Longrightarrow> v0 \<noteq> dst ! j \<Longrightarrow> guarded_relax_dp s j (beta (mem, spA, cA))
      = (if settled (alpha mem) s (parent (alpha mem) (dst ! j) v0) \<and> cache_of cA j \<noteq> Some (parent (alpha mem) (dst ! j) v0, v0)
         then (relax s (parent (alpha mem) (dst ! j) v0) v0 (alpha mem),
           \<lparr>stack_pred = sp_of spA, cache = (cache_of cA)(j := Some (parent (alpha mem) (dst ! j) v0, v0))\<rparr>)
         else beta (mem, spA, cA))"
    unfolding beta_def using GR by (auto simp: u_def v0_def p0_def Let_def)
  have v0n: "p0 < length (settled_order (alpha mem) (dst ! j)) \<Longrightarrow> v0 < n" using Lu by (simp add: v0_def p0_def u_def)
  show ?thesis
  proof (cases "p0 < length (settled_order (alpha mem) (dst ! j))")
    case False
    note G = GE(1)[OF False, unfolded v0_def p0_def]
    show ?thesis
      unfolding grelax_body_def SPEC_def prod.case less_op_def
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec])
      using W0 W s jm un[unfolded u_def] j1 False apply (all \<open>(not_cost, (simp add: p0_def; fail))?\<close>)
      apply (all \<open>(post' simps: G False[unfolded p0_def])?\<close>)
      done
  next
    case True
    note vn = v0n[OF True]
    show ?thesis
    proof (cases "v0 = dst ! j")
      case True': True
      note G = GE(2)[OF True True', unfolded v0_def p0_def]
      have E: "(s, v0) \<in> set es'" "wt ! j = w' s v0" using suE wsu True' by (simp_all add: u_def)
      have D: "settled (alpha mem) s s \<Longrightarrow> distance (alpha mem) s s \<noteq> None
          \<and> fst (the (distance (alpha mem) s s)) + w' s v0 < word_bound \<and> snd (the (distance (alpha mem) s s)) + 2 < word_bound"
        using F3 E(1) by blast
      note facts = True[unfolded p0_def] True'[unfolded v0_def p0_def] vn[unfolded v0_def p0_def]
        E[unfolded v0_def p0_def] D[unfolded v0_def p0_def]
      show ?thesis
        unfolding grelax_body_def SPEC_def prod.case less_op_def
        apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF eq_op_spec] gwp_SPEC_final[OF grelax_try_spec] gwp_SPEC_final[OF add_op_spec])
        using W0 W s jm un[unfolded u_def] j1 facts apply (all \<open>(not_cost, (simp; fail))?\<close>)
        apply (all \<open>(post' simps: G facts)?\<close>)
        apply (all \<open>(simp add: G facts; fail)?\<close>)
        apply (all \<open>(use G facts in \<open>auto split: if_splits\<close>)?\<close>)
        done
    next
      case False
      note G = GE(3)[OF True False, unfolded v0_def p0_def]
      define x0 where "x0 = parent (alpha mem) (dst ! j) v0"
      have FF: "x0 < n" "(x0, v0) \<in> set es'" "distance (alpha mem) (dst ! j) v0 \<noteq> None" "distance (alpha mem) (dst ! j) x0 \<noteq> None"
        "fst (the (distance (alpha mem) (dst ! j) x0)) \<le> fst (the (distance (alpha mem) (dst ! j) v0))"
        "fst (the (distance (alpha mem) (dst ! j) v0)) - fst (the (distance (alpha mem) (dst ! j) x0)) = w' x0 v0"
        using F2 True False by (simp_all add: v0_def p0_def x0_def u_def)
      have D: "settled (alpha mem) s x0 \<Longrightarrow> distance (alpha mem) s x0 \<noteq> None
          \<and> fst (the (distance (alpha mem) s x0)) + w' x0 v0 < word_bound \<and> snd (the (distance (alpha mem) s x0)) + 2 < word_bound"
        using F3 FF(2) by blast
      note facts = True[unfolded p0_def] False[unfolded v0_def p0_def] vn[unfolded v0_def p0_def]
        FF[unfolded x0_def v0_def p0_def] D[unfolded x0_def v0_def p0_def]
      show ?thesis
        unfolding grelax_body_def SPEC_def prod.case less_op_def
        apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF eq_op_spec] gwp_SPEC_final[OF dist_weight_spec]
            gwp_SPEC_final[OF grelax_try_spec] gwp_SPEC_final[OF add_op_spec])
        using W0 W s jm un[unfolded u_def] j1 facts apply (all \<open>(not_cost, (simp; fail))?\<close>)
        apply (all \<open>(post' simps: G facts)?\<close>)
        apply (all \<open>(simp add: G facts; fail)?\<close>)
        apply (all \<open>(use G facts in \<open>auto split: if_splits\<close>)?\<close>)
        done
    qed
  qed
qed

lemma grelax_loop_spec:
  assumes W: "wf_dp (mem, spA, cA)" and I: "inv_rows_dp (beta (mem, spA, cA))" and O: "inv_orders st"
    and RF: "relaxed_from s st (beta (mem, spA, cA))" and s: "s < n" and lo: "lo = off ! s" and hi: "hi = off ! Suc s"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem, cA). less_op j hi) (grelax_body n s) (lo, mem, cA)
    \<le> SPEC (\<lambda>(j, r, cA'). wf_dp (r, spA, cA') \<and> beta (r, spA, cA') = fold (guarded_relax_dp s) (out_edges s) (beta (mem, spA, cA)))
       (\<lambda>_. each_operation (293 * out_degree s + 3))"
proof -
  have lohi: "lo \<le> hi" using s lo hi off_mono by simp
  have oe: "out_edges s = [lo..<hi]" using out_edges_csr[OF s] lo hi by simp
  define Inv where "Inv = (\<lambda>(j, r, cA'). wf_dp (r, spA, cA') \<and> lo \<le> j \<and> j \<le> hi
      \<and> beta (r, spA, cA') = fold (guarded_relax_dp s) [lo..<j] (beta (mem, spA, cA)))"
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where I = Inv and E = "\<lambda>(j, r, cA'). 293 * (hi - j)"
          and B = "\<lambda>(j, r, cA'). j < hi" and cb = 1 and cf = "\<lambda>_ _. 290"]])
    subgoal using W lohi by (simp add: Inv_def)
    subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain j r cA' where st: "st = (j, r, cA')" by (metis prod.collapse)
      have J: "wf_dp (r, spA, cA')" "lo \<le> j" "j < hi" "beta (r, spA, cA') = fold (guarded_relax_dp s) [lo..<j] (beta (mem, spA, cA))"
        using p by (auto simp: Inv_def st)
      have jj: "off ! s \<le> j" "j < off ! Suc s" using J(2,3) lo hi by simp_all
      have sub: "set [lo..<j] \<subseteq> set (out_edges s)" using oe J(3) by auto
      have Ir: "inv_rows_dp (beta (r, spA, cA'))" using fold_guarded_relax_inv[OF I O RF s sub] J(4) by simp
      have upt: "fold (guarded_relax_dp s) [lo..<Suc j] (beta (mem, spA, cA)) = guarded_relax_dp s j (beta (r, spA, cA'))"
        using J(2,4) by simp
      have ar: "290 + 1 + 2 + 293 * (hi - Suc j) \<le> 293 * (hi - j)" using J(3) by (simp add: mult_diff_Suc)
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF grelax_body_spec[OF J(1) s jj Ir]])
        using J upt ar by (auto simp: Inv_def)
    qed
    subgoal premises p for st
    proof -
      obtain j r cA' where st: "st = (j, r, cA')" by (metis prod.collapse)
      have J: "wf_dp (r, spA, cA')" "j = hi" "beta (r, spA, cA') = fold (guarded_relax_dp s) [lo..<j] (beta (mem, spA, cA))"
        using p by (auto simp: Inv_def st)
      have "293 * (hi - lo) - 293 * (hi - j) + 1 + 2 \<le> 293 * out_degree s + 3" using J(2) s lo hi by (simp add: out_degree_csr)
      then show ?thesis using J oe by (auto simp: st intro!: each_operation_mono)
    qed
    done
qed

lemma advanced_relaxed:
  assumes RF: "relaxed_from s st Y" and P: "inv_edge_pointer st"
  shows "advanced s (fst Y) = fst Y"
proof -
  have sk: "skip_settled (fst Y) = skip_settled st"
    by (rule skip_settled_cong) (use RF in \<open>simp_all add: relaxed_from_def advanced_simps\<close>)
  have ep: "edge_pointer (fst Y) = edge_pointer (advanced s st)" using RF by (simp add: relaxed_from_def)
  have "edge_pointer (advanced s (fst Y)) e = edge_pointer (fst Y) e" for e
  proof (cases "e \<in> set (out_edges s)")
    case True
    have em: "e < m'" using True by (simp add: out_edges_iff)
    define p0 where "p0 = edge_pointer st e"
    have P0: "p0 \<le> length (settled_order st (snd (es'!e)))" using P em by (simp add: inv_edge_pointer_def p0_def)
    note SK = skip_settled_props[OF P0, of "fst (es'!e)"]
    have idem: "skip_settled st (fst (es'!e)) (snd (es'!e)) (skip_settled st (fst (es'!e)) (snd (es'!e)) p0)
        = skip_settled st (fst (es'!e)) (snd (es'!e)) p0"
      by (rule skip_settled_eq) (use SK in auto)
    show ?thesis using True idem by (simp add: advanced_simps sk ep p0_def)
  next
    case False then show ?thesis by (simp add: advanced_simps ep)
  qed
  then have "edge_pointer (advanced s (fst Y)) = edge_pointer (fst Y)" by auto
  moreover have "advanced s (fst Y) = (fst Y)\<lparr>edge_pointer := edge_pointer (advanced s (fst Y))\<rparr>"
    by (simp add: advanced_def fold_advance_edge[OF distinct_out_edges])
  ultimately show ?thesis by simp
qed

text \<open>The potential of Bull+DP: that of Double-Pruned, and \<open>Phi_bull\<close> for the three passes
  over the out-edges in steps that settle a vertex.\<close>
definition psiBD :: "nat dp_state \<Rightarrow> nat" where
  "psiBD X = psiD X + 650 * Phi_bull (fst X)"

lemma psiD_guarded: "psiD (guarded_relax_dp s e X) = psiD X"
proof (cases rule: guarded_relax_cases[of s e X])
  case skip then show ?thesis by simp
next
  case (relax x v)
  show ?thesis unfolding relax(1) psiD_def
    by (simp add: Phi_settle_def Phi_stack_def Phi_pointer_def Phi_scan_dp_def available_dp_def Let_def cong: if_cong)
qed

lemma psiBD_fold_guarded: "psiBD (fold (guarded_relax_dp s) l X) = psiBD X"
proof (induction l arbitrary: X)
  case Nil then show ?case by simp
next
  case (Cons e l)
  have "psiBD (guarded_relax_dp s e X) = psiBD X"
    using psiD_guarded[of s e X] Phi_bull_same[OF guarded_relax_frame(2)] by (simp add: psiBD_def)
  then show ?case using Cons.IH by simp
qed

lemma psiBD_advanced:
  fixes s :: nat and a :: dp_aux
  assumes W: "well_formed_memory mem" and P: "inv_edge_pointer (alpha mem)"
  shows "psiBD (advanced_dp s (alpha mem, a)) + 40 * (Phi_pointer (alpha mem) - Phi_pointer (advanced s (alpha mem))) = psiBD (alpha mem, a)"
    "Phi_pointer (advanced s (alpha mem)) \<le> Phi_pointer (alpha mem)"
proof -
  have oe: "set (out_edges s) \<subseteq> {..<m'}" by (auto simp: out_edges_iff)
  have adv: "advanced s (alpha mem) = fold advance_edge (out_edges s) (alpha mem)" by (simp add: advanced_def)
  note PA = psi_fold_advance[OF P oe L_len_le[of mem], folded adv]
  show le: "Phi_pointer (advanced s (alpha mem)) \<le> Phi_pointer (alpha mem)" using PA(2) .
  have sc: "Phi_scan_dp (advanced_dp s (alpha mem, a)) = Phi_scan_dp (alpha mem, a)"
    by (simp add: Phi_scan_dp_def available_dp_def advanced_dp_def advanced_simps Let_def cong: if_cong)
  have o: "Phi_settle (advanced s (alpha mem)) = Phi_settle (alpha mem)" "Phi_stack (advanced s (alpha mem)) = Phi_stack (alpha mem)"
    "Phi_bull (advanced s (alpha mem)) = Phi_bull (alpha mem)"
    by (simp_all add: Phi_settle_def Phi_stack_def Phi_bull_def advanced_simps)
  show "psiBD (advanced_dp s (alpha mem, a)) + 40 * (Phi_pointer (alpha mem) - Phi_pointer (advanced s (alpha mem))) = psiBD (alpha mem, a)"
    using sc o le by (simp add: psiBD_def psiD_def advanced_dp_def)
qed

lemma Phi_bull_settle_dp:
  assumes "v < n" "length (settled_order st v) < n"
  shows "Phi_bull (settle_dp v x st) + out_degree v = Phi_bull st"
  using Phi_bull_settle[OF assms, of x] Phi_bull_same[of "settle_dp v x st" "settle v x st"]
  by (simp add: settle_dp_simps settle_simps)

lemma choice_in_candidates: "bulldoze_candidates st s \<noteq> {} \<Longrightarrow> bulldoze_choice st s \<in> bulldoze_candidates st s"
proof -
  assume ne: "bulldoze_candidates st s \<noteq> {}"
  let ?K = "(\<lambda>v. (the (distance st s v), v)) ` bulldoze_candidates st s"
  have "Min ?K \<in> ?K" using ne by (intro Min_in) auto
  then show ?thesis by (auto simp: bulldoze_choice_def)
qed

lemma bdp_step_prog_spec:
  assumes W: "wf_dp (mem, spA, cA)" and I: "inv_rows_dp (beta (mem, spA, cA))" and F: "fin_sound (fin_of finA) (alpha mem)"
    and s: "s < n" and L: "length finA = n"
  shows "bdp_step_prog n finA s (mem, spA, cA) \<le> SPEC (\<lambda>(Y, res). wf_dp Y
        \<and> bulldoze_step_dp (fin_of finA) s (beta (mem, spA, cA)) = (beta Y, res_of res)
        \<and> psiBD (beta Y) + (if res = 0 then 10 else 0) \<le> psiBD (beta (mem, spA, cA)) \<and> res \<le> 2)
     (\<lambda>(Y, res). each_operation (if res = 0 then psiBD (beta (mem, spA, cA)) - psiBD (beta Y) - 10
        else 650 * out_degree s + 60 + psiBD (beta (mem, spA, cA)) - psiBD (beta Y)))"
proof -
  define st where "st = alpha mem"
  define a where "a = \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>"
  have bX: "beta (mem, spA, cA) = (st, a)" by (simp add: beta_def st_def a_def)
  have W0: "well_formed_memory mem" using W by simp
  have IR: "inv_rows_dp (st, a)" using I bX by simp
  have P: "inv_edge_pointer st" using IR by (simp add: inv_rows_dp_def)
  have O: "inv_orders st" using inv_rows_dp_orders[OF IR] by simp
  define A where "A = advanced s st"
  have adA: "advanced_dp s (st, a) = (A, a)" by (simp add: advanced_dp_def A_def)
  have IA: "inv_rows_dp (A, a)" using advanced_dp_inv[OF IR, of s] adA by simp
  have RFA: "relaxed_from s st (A, a)" by (simp add: relaxed_from_def A_def)
  define X1 where "X1 = fold (guarded_relax_dp s) (out_edges s) (A, a)"
  obtain st1 a1 where X1p: "X1 = (st1, a1)" by (cases X1)
  have FG: "inv_rows_dp X1 \<and> relaxed_from s st X1" unfolding X1_def by (rule fold_guarded_relax_inv[OF IA O RFA s]) simp
  have adv1: "advanced s st1 = st1" using advanced_relaxed[OF FG[THEN conjunct2] P] by (simp add: X1p)
  have IR1: "inv_rows_dp (st1, a1)" using FG by (simp add: X1p)
  have P1: "inv_edge_pointer st1" using IR1 by (simp add: inv_rows_dp_def)
  have Q1: "queue st1 = []" using IR1 by (simp add: inv_rows_dp_def)
  have RF1: "relaxed_from s st (st1, a1)" using FG by (simp add: X1p)
  note RD1 = relaxed_from_D[OF RF1, simplified]
  define Out where "Out = outcomes st1 (fin_of finA) s (out_edges s)"
  note OC = outcomes_correct[where s=s and st=st1 and fin="fin_of finA", folded Out_def, unfolded adv1]
  obtain Ob Oc Okd Okh where Oeq: "Out = (Ob, Oc, Okd, Okh)" by (cases Out)
  have C: "Ob = (\<exists>e\<in>set (out_edges s). edge_blocked (fin_of finA) st1 e)" "(Oc = 0) = (bulldoze_candidates st1 s = {})"
    "bulldoze_candidates st1 s \<noteq> {} \<Longrightarrow> Oc = Suc (bulldoze_choice st1 s)" using OC by (simp_all add: Oeq)
  have stepX: "bulldoze_step_dp (fin_of finA) s (st, a) = (if Ob then ((st1, a1), Blocked) else if Oc = 0 then ((st1, a1), Finished)
      else ((settle_dp s (Oc - 1) st1, a1), Settled))"
    unfolding bulldoze_step_dp_def Let_def adA X1_def[symmetric] X1p fst_conv snd_conv using C by auto
  have SP: "Oc - 1 < n \<and> \<not> settled st1 s (Oc - 1) \<and> length (settled_order st1 s) < n
      \<and> (\<forall>u'. s \<noteq> Oc - 1 \<longrightarrow> u' < n \<longrightarrow> s \<notin> set (sources_via st1 (Oc - 1) u'))" if nb: "\<not> Ob" and nz: "Oc \<noteq> 0"
  proof -
    have Cne: "bulldoze_candidates st1 s \<noteq> {}" using C(2) nz by simp
    have x: "Oc - 1 = bulldoze_choice st1 s" using C(3)[OF Cne] by simp
    obtain e where e: "e \<in> set (out_edges s)" "edge_found st1 e" "Oc - 1 = edge_candidate st1 e"
      using choice_in_candidates[OF Cne] x by (auto simp: bulldoze_candidates_def)
    have fA: "edge_found (advanced s st) e" "edge_candidate st1 e = edge_candidate (advanced s st) e"
      using relaxed_from_found(1,2)[OF RF1] e(2) by (simp_all add: fun_eq_iff)
    have cu: "Oc - 1 \<in> unsettled st s" using found_candidate(1)[OF O s e(1) fA(1)] fA(2) e(3) by simp
    then have cu1: "Oc - 1 \<in> unsettled st1 s" using RD1 by simp
    then have rx: "reachable s (Oc - 1)" and nx: "\<not> settled st1 s (Oc - 1)" by (auto simp: unsettled'_def)
    have RS: "inv_row_dp (st1, a1) s" using IR1 s by (simp add: inv_rows_dp_def)
    note RSD = inv_row_dp_D[OF RS, simplified]
    have len: "length (settled_order st1 s) < n" using length_settled_order_le(2)[OF RSD(1) s] cu1 by blast
    have xn: "Oc - 1 < n" using reachable_V[OF rx] s by auto
    have xL: "Oc - 1 \<notin> set (settled_order st1 s)" using nx inv_settled_order_settled[OF RSD(1)] by simp
    have SV: "inv_sources_via st1" using IR1 by (simp add: inv_rows_dp_def)
    show ?thesis using xn nx len SV xL by (auto simp: inv_sources_via_def)
  qed
  note pA = psiBD_advanced(1)[OF W0 P[unfolded st_def], where s = s and a = a, folded st_def A_def, unfolded adA]
    psiBD_advanced(2)[OF W0 P[unfolded st_def], where s = s, folded st_def A_def]
  have p1: "psiBD (st1, a1) = psiBD (A, a)" using psiBD_fold_guarded[of s "out_edges s" "(A, a)"] by (simp add: X1_def[symmetric] X1p)
  have settle_cost: "psiBD (settle_dp s (Oc - 1) st1, a1) + 100 * (length (stack st1 s) - length (stack (settle_dp s (Oc - 1) st1) s)) + 800
      + 650 * out_degree s + 40 * (Phi_pointer st - Phi_pointer A) \<le> psiBD (st, a)" if nb: "\<not> Ob" and nz: "Oc \<noteq> 0"
  proof -
    note S = SP[OF nb nz]
    have "psiD (settle_dp s (Oc - 1) st1, a1) + 100 * (length (stack st1 s) - length (stack (settle_dp s (Oc - 1) st1) s)) + 800
        \<le> psiD (st1, a1)" using psiD_settle[OF s _ _ Q1] S by blast
    moreover have "Phi_bull (settle_dp s (Oc - 1) st1) + out_degree s = Phi_bull st1" using Phi_bull_settle_dp[OF s] S by blast
    ultimately show ?thesis using pA(1) p1 unfolding psiBD_def A_def fst_conv by linarith
  qed
  have s1: "s + 1 < word_bound" using s n2_lt by simp
  have bR: "\<And>r cA'. beta (r, spA, cA') = (alpha r, \<lparr>stack_pred = sp_of spA, cache = cache_of cA'\<rparr>)" by (simp add: beta_def)
  have outO: "outcomes st1 (fin_of finA) s (out_edges s) = (Ob, Oc, Okd, Okh)" using Oeq by (simp add: Out_def)
  have Pst: "inv_edge_pointer (alpha mem)" using P by (simp add: st_def)
  have IA': "inv_rows_dp (advanced s (alpha mem), \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>)" using IA by (simp add: A_def st_def a_def)
  have RFA': "relaxed_from s (alpha mem) (advanced s (alpha mem), \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>)"
    using RFA by (simp add: A_def st_def a_def)
  have X1': "fold (guarded_relax_dp s) (out_edges s) (advanced s (alpha mem), \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>) = (st1, a1)"
    using X1p by (simp add: X1_def A_def st_def a_def)
  have stepX': "bulldoze_step_dp (fin_of finA) s (beta (mem, spA, cA)) = (if Ob then ((st1, a1), Blocked) else if Oc = 0 then ((st1, a1), Finished)
      else ((settle_dp s (Oc - 1) st1, a1), Settled))" using stepX bX by simp
  have pA': "psiBD (st1, a1) + 40 * (Phi_pointer (alpha mem) - Phi_pointer (advanced s (alpha mem))) = psiBD (beta (mem, spA, cA))"
    using pA(1) p1 bX by (simp add: A_def st_def)
  have pass1: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, blk, c, kd, kh, mem). less_op j hi) (bull_edge_body n finA s) (lo, False, 0, 0, 0, mem)
      \<le> SPEC (\<lambda>(j, blk, c, kd, kh, r). well_formed_memory r \<and> alpha r = A)
        (\<lambda>_. each_operation (163 * out_degree s + 40 * (Phi_pointer st - Phi_pointer A) + 3))"
    if "lo = off ! s" "hi = off ! Suc s" for lo hi
    by (rule SPEC_conseq[OF bull_edge_loop_spec[OF W0 s Pst L that]]) (auto simp: A_def st_def)
  have pass2: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem, cA). less_op j hi) (grelax_body n s) (lo, r, cA)
      \<le> SPEC (\<lambda>(j, r', cA'). well_formed_memory r' \<and> length cA' = m' \<and> alpha r' = st1 \<and> \<lparr>stack_pred = sp_of spA, cache = cache_of cA'\<rparr> = a1)
        (\<lambda>_. each_operation (293 * out_degree s + 3))"
    if "lo = off ! s" "hi = off ! Suc s" "well_formed_memory r" "alpha r = A" for lo hi r
  proof -
    have Wr: "wf_dp (r, spA, cA)" using that(3) W by simp
    have b: "beta (r, spA, cA) = (A, a)" using that(4) by (simp add: beta_def a_def)
    have Ir: "inv_rows_dp (beta (r, spA, cA))" "relaxed_from s st (beta (r, spA, cA))" using IA RFA b by simp_all
    show ?thesis
      apply (rule SPEC_conseq[OF grelax_loop_spec[OF Wr Ir(1) O Ir(2) s that(1,2)]])
      using X1p b by (auto simp: X1_def beta_def)
  qed
  have pass3: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, blk, c, kd, kh, mem). less_op j hi) (bull_edge_body n finA s) (lo, False, 0, 0, 0, r)
      \<le> SPEC (\<lambda>(j, blk, c, kd, kh, r'). well_formed_memory r' \<and> alpha r' = st1 \<and> (blk, c, kd, kh) = (Ob, Oc, Okd, Okh))
        (\<lambda>_. each_operation (163 * out_degree s + 3))"
    if "lo = off ! s" "hi = off ! Suc s" "well_formed_memory r" "alpha r = st1" for lo hi r
    by (rule SPEC_conseq[OF bull_edge_loop_spec[OF that(3) s _ L that(1,2)]]) (use that P1 adv1 Oeq in \<open>auto simp: Out_def\<close>)
  have bY: "beta (r, spA, cA') = (st1, a1)" if "alpha r = st1" "\<lparr>stack_pred = sp_of spA, cache = cache_of cA'\<rparr> = a1" for r cA'
    using that by (simp add: beta_def)
  have bS: "beta (r, spA, cA') = (settle_dp s (Oc - 1) st1, a1)"
    if "alpha r = settle_dp s (Oc - 1) st1" "\<lparr>stack_pred = sp_of spA, cache = cache_of cA'\<rparr> = a1" for r cA'
    using that by (simp add: beta_def)
  have stepX': "bulldoze_step_dp (fin_of finA) s (beta (mem, spA, cA)) = (if Ob then ((st1, a1), Blocked) else if Oc = 0 then ((st1, a1), Finished)
      else ((settle_dp s (Oc - 1) st1, a1), Settled))" using stepX bX by simp
  have pA': "psiBD (st1, a1) + 40 * (Phi_pointer st - Phi_pointer A) = psiBD (beta (mem, spA, cA))"
    using pA(1) p1 bX by (simp add: A_def)
  have s1: "s + 1 < word_bound" using s n2_lt by simp
  show ?thesis
  proof (cases "\<not> Ob \<and> Oc \<noteq> 0")
    case True
    note S = SP[OF True[THEN conjunct1] True[THEN conjunct2]]
    note SC = settle_cost[OF True[THEN conjunct1] True[THEN conjunct2], unfolded bX[symmetric]]
    have stS: "bulldoze_step_dp (fin_of finA) s (beta (mem, spA, cA)) = ((settle_dp s (Oc - 1) st1, a1), Settled)" using stepX' True by simp
    show ?thesis
      unfolding bdp_step_prog_def SPEC_def eq_op_def sub_op_def prod.case
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF pass1] gwp_SPEC_final[OF pass2]
          gwp_SPEC_final[OF pass3] gwp_SPEC_final[OF settle_dp_prog_spec] gwp_case_prod)
      using W0 s s1 S True apply (all \<open>(not_cost, (simp; fail))?\<close>)
      apply (all \<open>(clarsimp)?\<close>)
      using W S True stS bS SC apply (all \<open>(simp add: res_of_def; fail)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le)?\<close>)
      using SC bS True apply (all \<open>(simp; linarith)?\<close>)
      done
  next
    case False
    have stB: "bulldoze_step_dp (fin_of finA) s (beta (mem, spA, cA)) = ((st1, a1), if Ob then Blocked else Finished)"
      using stepX' False by auto
    show ?thesis
      unfolding bdp_step_prog_def SPEC_def eq_op_def sub_op_def prod.case
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF pass1] gwp_SPEC_final[OF pass2]
          gwp_SPEC_final[OF pass3] gwp_SPEC_final[OF settle_dp_prog_spec] gwp_case_prod)
      using W0 s s1 False apply (all \<open>(not_cost, (simp; fail))?\<close>)
      apply (all \<open>(clarsimp)?\<close>)
      using W False stB bY pA' apply (all \<open>(simp add: res_of_def; fail)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le)?\<close>)
      using pA' bY False apply (all \<open>(simp; linarith)?\<close>)
      done
  qed
qed

lemma fin_sound_step_dp: "step_post fst s S S' r \<Longrightarrow> fin_sound fin (fst S) \<Longrightarrow> fin_sound fin (fst S')"
  by (cases "r = Settled") (auto simp: step_post_def fin_sound_def unsettled'_def)

lemma bdp_step_prog_spec':
  assumes W: "wf_dp X" and I: "inv_rows_dp (beta X)" and F: "fin_sound (fin_of finA) (fst (beta X))"
    and s: "s < n" and L: "length finA = n"
  shows "bdp_step_prog n finA s X \<le> SPEC (\<lambda>(Y, res). wf_dp Y
        \<and> bulldoze_step_dp (fin_of finA) s (beta X) = (beta Y, res_of res)
        \<and> psiBD (beta Y) + (if res = 0 then 10 else 0) \<le> psiBD (beta X) \<and> res \<le> 2)
     (\<lambda>(Y, res). each_operation (if res = 0 then psiBD (beta X) - psiBD (beta Y) - 10
        else 650 * out_degree s + 60 + psiBD (beta X) - psiBD (beta Y)))"
proof -
  obtain mem spA cA where X: "X = (mem, spA, cA)" by (metis prod.collapse)
  have F': "fin_sound (fin_of finA) (alpha mem)" using F by (simp add: X)
  show ?thesis unfolding X by (rule bdp_step_prog_spec[OF W[unfolded X] I[unfolded X] F' s L])
qed

lemma bdp_source_prog_spec:
  assumes W: "wf_dp X" and I: "inv_rows_dp (beta X)" and F: "fin_sound (fin_of finA) (fst (beta X))"
    and s: "s < n" and L: "length finA = n"
  shows "bdp_source_prog n finA s X \<le> SPEC (\<lambda>(r, f). wf_dp r
        \<and> bulldoze_source bulldoze_step_dp (fin_of finA) s (beta X) = (beta r, f) \<and> psiBD (beta r) \<le> psiBD (beta X))
     (\<lambda>(r, f). each_operation (650 * out_degree s + 80 + psiBD (beta X) - psiBD (beta r)))"
proof -
  define fin where "fin = fin_of finA"
  define C where "C = (\<lambda>(S :: nat dp_state, r). r = Settled)"
  define G where "G = (\<lambda>(S, r :: bulldoze_result). bulldoze_step_dp fin s S)"
  define Inv where "Inv = (\<lambda>(r, res). wf_dp r \<and> inv_rows_dp (beta r) \<and> fin_sound fin (fst (beta r)) \<and> res \<le> (2::nat)
      \<and> while C G (beta r, res_of res) = while C G (beta X, Settled) \<and> psiBD (beta r) \<le> psiBD (beta X))"
  define E where "E = (\<lambda>(r, res). (if res = (0::nat) then 650 * out_degree s + 70 else 0) + psiBD (beta r))"
  have loop: "monadic_WHILEIT (\<lambda>_. True) bdp_source_cond (bdp_source_body n finA s) (X, 0)
      \<le> SPEC (\<lambda>st. Inv st \<and> \<not> (case st of (r, res) \<Rightarrow> res = 0) \<and> E st \<le> E (X, 0)) (\<lambda>st. each_operation (E (X, 0) - E st + 1 + 2))"
  proof (rule while_each_operation[where I = Inv and E = E and B = "\<lambda>(r, res). res = 0" and cb = 1
        and cf = "\<lambda>(r, res) (r', res'). if res' = 0 then psiBD (beta r) - psiBD (beta r') - 10
           else 650 * out_degree s + 60 + psiBD (beta r) - psiBD (beta r')"])
    show "Inv (X, 0)" using W I F by (simp add: Inv_def fin_def res_of_def)
  next
    fix st :: "dp_arrays \<times> nat" assume "Inv st"
    show "bdp_source_cond st \<le> SPEC (\<lambda>b. b = (case st of (r, res) \<Rightarrow> res = 0)) (\<lambda>_. each_operation 1)"
      by (cases st) (simp only: bdp_source_cond_def prod.case, rule eq_op_spec)
  next
    fix st :: "dp_arrays \<times> nat" assume IS: "Inv st" and B: "case st of (r, res) \<Rightarrow> res = 0"
    obtain r res where st: "st = (r, res)" by (cases st)
    have J: "wf_dp r" "inv_rows_dp (beta r)" "fin_sound fin (fst (beta r))" "res = 0"
      "while C G (beta r, Settled) = while C G (beta X, Settled)" "psiBD (beta r) \<le> psiBD (beta X)"
      using IS B by (auto simp: Inv_def st res_of_def)
    show "bdp_source_body n finA s st \<le> SPEC (\<lambda>s'. Inv s' \<and> (case st of (r, res) \<Rightarrow> \<lambda>(r', res'). if res' = 0 then psiBD (beta r) - psiBD (beta r') - 10
           else 650 * out_degree s + 60 + psiBD (beta r) - psiBD (beta r')) s' + 1 + 2 + E s' \<le> E st)
       (\<lambda>s'. each_operation ((case st of (r, res) \<Rightarrow> \<lambda>(r', res'). if res' = 0 then psiBD (beta r) - psiBD (beta r') - 10
           else 650 * out_degree s + 60 + psiBD (beta r) - psiBD (beta r')) s'))"
      unfolding st bdp_source_body_def prod.case
      apply (rule SPEC_conseq[OF bdp_step_prog_spec'[OF J(1,2) J(3)[unfolded fin_def] s L]])
      subgoal premises P for x
      proof -
        obtain r' res' where x: "x = (r', res')" by (cases x)
        have P': "wf_dp r'" "bulldoze_step_dp fin s (beta r) = (beta r', res_of res')"
          "psiBD (beta r') + (if res' = 0 then 10 else 0) \<le> psiBD (beta r)" "res' \<le> 2"
          using P by (simp_all add: x fin_def)
        have SP: "inv_rows_dp (beta r') \<and> step_post fst s (beta r) (beta r') (res_of res')"
          using step_specD(2)[OF bulldoze_step_dp_spec J(2) _ s P'(2)] J(3) by simp
        have "while C G (beta r, Settled) = while C G (G (beta r, Settled))" by (subst while_unfold) (simp add: C_def)
        then have wh: "while C G (beta r', res_of res') = while C G (beta X, Settled)"
          using J(5) P'(2) by (simp add: G_def)
        have "Inv (r', res')" using P' SP wh J(6) fin_sound_step_dp[OF SP[THEN conjunct2] J(3)] by (simp add: Inv_def)
        moreover have "(if res' = 0 then psiBD (beta r) - psiBD (beta r') - 10 else 650 * out_degree s + 60 + psiBD (beta r) - psiBD (beta r'))
            + 1 + 2 + E (r', res') \<le> E (r, res)"
          using P'(3) J(4) by (auto simp: E_def)
        ultimately show ?thesis by (simp add: x)
      qed
      done
  qed
  have fin_res: "bulldoze_source bulldoze_step_dp fin s (beta X) = (beta r, res = 2)" if "Inv (r, res)" "res \<noteq> 0" for r res
  proof -
    have "while C G (beta r, res_of res) = (beta r, res_of res)" using that by (subst while_unfold) (simp add: C_def res_of_def)
    then have "while C G (beta X, Settled) = (beta r, res_of res)" using that by (simp add: Inv_def)
    moreover have "(res_of res = Finished) = (res = 2)" using that by (auto simp: Inv_def res_of_def)
    ultimately show ?thesis by (simp add: bulldoze_source_def C_def G_def)
  qed
  show ?thesis
    unfolding bdp_source_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_SPEC_final[OF eq_op_spec] gwp_case_prod)
    subgoal premises p for r mema ra rb
    proof -
      have J: "Inv (mema, ra)" "ra \<noteq> 0" using p by auto
      have le: "psiBD (beta mema) \<le> psiBD (beta X)" using J(1) by (simp add: Inv_def)
      have "E (X, 0) - E r + 1 + 2 + 1 \<le> 650 * out_degree s + 80 + psiBD (beta X) - psiBD (beta mema)"
        using J le p by (simp add: E_def)
      then show ?thesis using p by (simp only: add_0_left each_operation_add prod.case) (rule Some_le_SomeI, rule each_operation_mono)
    qed
    subgoal premises p for r mema ra rb
    proof -
      have J: "Inv (mema, ra)" "ra \<noteq> 0" using p by auto
      have "bulldoze_source bulldoze_step_dp (fin_of finA) s (beta X) = (beta mema, ra = 2)"
        using fin_res[OF J] by (simp add: fin_def)
      then show ?thesis using p J(1) by (simp add: Inv_def)
    qed
    done
qed


lemma bdp_phase_body_spec:
  assumes W: "wf_dp X" and I: "inv_bulldoze fst inv_rows_dp (beta X, fin_of finA)" and s: "s < n" and L: "length finA = n"
  shows "bdp_phase_body n (s, X, finA) \<le> SPEC (\<lambda>(s', r, fA). s' = Suc s \<and> wf_dp r \<and> length fA = n
        \<and> (beta r, fin_of fA) = phase_step bulldoze_step_dp s (beta X, fin_of finA) \<and> psiBD (beta r) \<le> psiBD (beta X))
     (\<lambda>(s', r, fA). each_operation (650 * out_degree s + 100 + psiBD (beta X) - psiBD (beta r)))"
proof -
  have IR: "inv_rows_dp (beta X)" "fin_sound (fin_of finA) (fst (beta X))" using I by (auto simp: inv_bulldoze_def)
  have sL: "s < length finA" using s L by simp
  have s1: "s + 1 < word_bound" using s n2_lt by simp
  have PS1: "finA ! s \<noteq> 0 \<Longrightarrow> phase_step bulldoze_step_dp s (beta X, fin_of finA) = (beta X, fin_of finA)"
    by (simp add: phase_step_def fin_of_def)
  have PS2: "finA ! s = 0 \<Longrightarrow> phase_step bulldoze_step_dp s (beta X, fin_of finA)
      = (case bulldoze_source bulldoze_step_dp (fin_of finA) s (beta X) of (st', f) \<Rightarrow> (st', fin_of (if f then finA[s := Suc 0] else finA)))"
    using fin_of_set_flag[OF sL] by (auto simp: phase_step_def fin_of_def fun_eq_iff split: prod.splits)
  obtain mem spA cA where X: "X = (mem, spA, cA)" by (metis prod.collapse)
  note PS1 = PS1[unfolded X] and PS2 = PS2[unfolded X]
  have W': "wf_dp (mem, spA, cA)" and IR': "inv_rows_dp (beta (mem, spA, cA))" "fin_sound (fin_of finA) (alpha mem)"
    using W IR by (simp_all add: X)
  show ?thesis
    unfolding bdp_phase_body_def SPEC_def eq_op_def X
    apply (spec_vcg rules: nth_rule gwp_SPEC_final[OF bdp_source_prog_spec] set_flag_rule gwp_SPEC_final[OF add_op_spec] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using W' IR' s sL s1 apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp)?\<close>)
    apply (all \<open>(rule L)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    apply (all \<open>(insert L, simp add: PS1 PS2; fail)?\<close>)
    done
qed

lemma bdp_phase_prog_spec:
  assumes W: "wf_dp X" and I: "inv_bulldoze fst inv_rows_dp (beta X, fin_of finA)" and L: "length finA = n"
  shows "bdp_phase_prog n X finA \<le> SPEC (\<lambda>(r, fA). wf_dp r \<and> length fA = n
        \<and> (beta r, fin_of fA) = bulldoze_phase bulldoze_step_dp (beta X, fin_of finA) \<and> psiBD (beta r) \<le> psiBD (beta X))
     (\<lambda>(r, fA). each_operation (650 * m' + 110 * n + psiBD (beta X) - psiBD (beta r) + 5))"
proof -
  define X0 where "X0 = (beta X, fin_of finA)"
  define Inv where "Inv = (\<lambda>(s, r, fA). wf_dp r \<and> length fA = n \<and> s \<le> n
      \<and> (beta r, fin_of fA) = fold (phase_step bulldoze_step_dp) [0..<s] X0 \<and> inv_bulldoze fst inv_rows_dp (beta r, fin_of fA)
      \<and> psiBD (beta r) \<le> psiBD (beta X))"
  define E where "E = (\<lambda>(s, r :: dp_arrays, fA :: nat list). 650 * (m' - off ! s) + 110 * (n - s) + psiBD (beta r))"
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, X, finA). less_op s n) (bdp_phase_body n) (0, X, finA)
      \<le> SPEC (\<lambda>st. Inv st \<and> \<not> (case st of (s, r, fA) \<Rightarrow> s < n) \<and> E st \<le> E (0, X, finA)) (\<lambda>st. each_operation (E (0, X, finA) - E st + 1 + 2))"
  proof (rule while_each_operation[where I = Inv and E = E and B = "\<lambda>(s, r, fA). s < n" and cb = 1
        and cf = "\<lambda>(s, r, fA) (s', r', fA'). 650 * out_degree s + 100 + psiBD (beta r) - psiBD (beta r')"])
    show "Inv (0, X, finA)" using W I L by (simp add: Inv_def X0_def)
  next
    fix st :: "nat \<times> dp_arrays \<times> nat list" assume "Inv st"
    show "(case st of (s, X, finA) \<Rightarrow> less_op s n) \<le> SPEC (\<lambda>b. b = (case st of (s, r, fA) \<Rightarrow> s < n)) (\<lambda>_. each_operation 1)"
      by (cases st) (simp only: prod.case, rule less_op_spec)
  next
    fix st :: "nat \<times> dp_arrays \<times> nat list" assume IS: "Inv st" and B: "case st of (s, r, fA) \<Rightarrow> s < n"
    obtain s r fA where st: "st = (s, r, fA)" by (metis prod.collapse)
    have J: "wf_dp r" "length fA = n" "s < n" "(beta r, fin_of fA) = fold (phase_step bulldoze_step_dp) [0..<s] X0"
      "inv_bulldoze fst inv_rows_dp (beta r, fin_of fA)" "psiBD (beta r) \<le> psiBD (beta X)"
      using IS B by (auto simp: Inv_def st)
    have deg: "out_degree s = off ! Suc s - off ! s" "off ! Suc s \<le> m'" "off ! s \<le> off ! Suc s"
      using out_degree_csr[OF J(3)] off_le_m[of "Suc s"] off_mono[OF J(3)] J(3) by simp_all
    show "bdp_phase_body n st \<le> SPEC (\<lambda>s'. Inv s' \<and> (case st of (s, r, fA) \<Rightarrow> \<lambda>(s', r', fA'). 650 * out_degree s + 100
        + psiBD (beta r) - psiBD (beta r')) s' + 1 + 2 + E s' \<le> E st)
       (\<lambda>s'. each_operation ((case st of (s, r, fA) \<Rightarrow> \<lambda>(s', r', fA'). 650 * out_degree s + 100 + psiBD (beta r) - psiBD (beta r')) s'))"
      unfolding st
      apply (rule SPEC_conseq[OF bdp_phase_body_spec[OF J(1) J(5) J(3) J(2)]])
      subgoal premises P for x
      proof -
        obtain s' r' fA' where x: "x = (s', r', fA')" by (metis prod.collapse)
        have P': "s' = Suc s" "wf_dp r'" "length fA' = n"
          "(beta r', fin_of fA') = phase_step bulldoze_step_dp s (beta r, fin_of fA)" "psiBD (beta r') \<le> psiBD (beta r)"
          using P by (simp_all add: x)
        have inv': "inv_bulldoze fst inv_rows_dp (beta r', fin_of fA')"
          using phase_step_correct(1)[OF bulldoze_step_dp_spec J(5) J(3)] P'(4) by simp
        have "Inv (s', r', fA')" using P' J inv' by (simp add: Inv_def)
        moreover have "650 * out_degree s + 100 + psiBD (beta r) - psiBD (beta r') + 1 + 2 + E (s', r', fA') \<le> E (s, r, fA)"
          using P'(1,5) deg J(3) by (simp add: E_def)
        ultimately show ?thesis by (simp add: x)
      qed
      done
  qed
  show ?thesis
    unfolding bdp_phase_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_case_prod)
    subgoal premises p for st s b r fA
    proof -
      have J: "Inv (s, r, fA)" "\<not> s < n" using p by auto
      have le: "psiBD (beta r) \<le> psiBD (beta X)" using J(1) by (simp add: Inv_def)
      have "E (0, X, finA) - E st + 1 + 2 \<le> 650 * m' + 110 * n + psiBD (beta X) - psiBD (beta r) + 5"
        using p le by (simp add: E_def off_0)
      then show ?thesis using p by (simp only: add_0_left prod.case) (rule Some_le_SomeI, rule each_operation_mono)
    qed
    subgoal premises p for st s b r fA
    proof -
      have J: "Inv (s, r, fA)" "\<not> s < n" using p by auto
      then have "s = n" by (simp add: Inv_def)
      then show ?thesis using p J by (simp add: Inv_def bulldoze_phase_def X0_def)
    qed
    done
qed

subsection \<open>The Report-and-Run Phase\<close>

lemma report_dp_prog_specB:
  assumes W: "wf_dp X" and IR: "inv_report_dp_on A 0 (beta X)" and L: "length finA = n" and mm: "mm = m'"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta X)) v) = mu))"
  shows "report_dp_prog n mm all finA mu X \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = report_dp_on A (beta X)
       \<and> psiBD (beta Y) \<le> psiBD (beta X) + 810 * m' + 30 * n)
     (\<lambda>Y. each_operation (810 * m' + 30 * n + psiBD (beta X) - psiBD (beta Y) + 20))"
proof -
  have pb: "Phi_bull (fst (report_dp_on A (beta X))) = Phi_bull (fst (beta X))"
    by (rule Phi_bull_same) (rule report_dp_on_frame(1)[OF IR])
  show ?thesis
    apply (rule SPEC_conseq[OF report_dp_prog_spec[OF assms]])
    using pb by (auto simp: psiBD_def intro!: each_operation_mono)
qed

lemma psiBD_settle:
  assumes "i < n" "x < n" "\<not> settled st i x" "queue st = []" "length (settled_order st i) < n"
  shows "psiBD (settle_dp i x st, a) + 100 * (length (stack st i) - length (stack (settle_dp i x st) i)) + 800 \<le> psiBD (st, a)"
  using psiD_settle[OF assms(1-4), of a] Phi_bull_settle_dp[OF assms(1,5), of x] unfolding psiBD_def by simp

lemma run_on_dp_body_spec:
  assumes I0: "inv_bulldoze fst inv_rows_dp (S0, fin0)" and mu: "mu = min_len fst (S0, fin0)"
  defines "A \<equiv> active fst (S0, fin0)"
  defines "Y \<equiv> report_dp_on A S0"
  assumes W: "well_formed_memory mem" and i: "i < n" and L: "length fA = n"
    and J: "run_inv_bdp A (fst S0) Y fin0 i ((alpha mem, a), fin_of fA)"
  shows "run_on_dp_body n mu (i, mem, fA) \<le> SPEC (\<lambda>(i', r, fA'). i' = Suc i \<and> well_formed_memory r \<and> length fA' = n
        \<and> ((alpha r, a), fin_of fA') = run_active_dp A i ((alpha mem, a), fin_of fA) \<and> psiBD (alpha r, a) \<le> psiBD (alpha mem, a))
     (\<lambda>(i', r, fA'). each_operation (50 + psiBD (alpha mem, a) - psiBD (alpha r, a)))"
proof -
  note SU = report_run_setup_dp[OF I0, folded A_def Y_def]
  have J1: "inv_rows_dp (alpha mem, a)" "same_row (fst Y) (alpha mem) i" "fin_of fA i = fin0 i"
    using J by (auto simp: run_inv_bdp_def)
  have so: "settled_order (alpha mem) i = settled_order (fst S0) i"
    using J1(2) SU(6) by (auto simp: same_row_def Y_def)
  have Ai: "(fA ! i = 0 \<and> length (settled_order (alpha mem) i) = mu) = A i"
    using J1(3) so i by (auto simp: A_def active_def mu fin_of_def)
  have iL: "i < length fA" "i + 1 < word_bound" using i L n2_lt by simp_all
  have R: "inv_row_dp (alpha mem, a) i" "inv_sources_via (alpha mem)" "queue (alpha mem) = []"
    using J1(1) i by (auto simp: inv_rows_dp_def)
  show ?thesis
  proof (cases "A i")
    case False
    have PA: "run_active_dp A i ((alpha mem, a), fin_of fA) = ((alpha mem, a), fin_of fA)" using False by (simp add: run_active_dp_def)
    show ?thesis
      unfolding run_on_dp_body_def SPEC_def
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec] set_flag_rule
          gwp_SPEC_final[OF settle_dp_prog_spec] gwp_case_prod)
      using W i iL L False Ai PA apply (all \<open>(not_cost, (simp; fail))?\<close>)
      apply (all \<open>(clarsimp)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
      done
  next
    case True
    show ?thesis
    proof (cases "stack (alpha mem) i = []")
      case True': True
      have PE: "run_active_dp A i ((alpha mem, a), fin_of fA) = ((alpha mem, a), fin_of (fA[i := Suc 0]))"
        using True True' fin_of_set_flag[OF iL(1)] by (simp add: run_active_dp_def)
      show ?thesis
        unfolding run_on_dp_body_def SPEC_def
        apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec] set_flag_rule
            gwp_SPEC_final[OF settle_dp_prog_spec] gwp_case_prod)
        using W i iL L True True' Ai PE apply (all \<open>(not_cost, (simp; fail))?\<close>)
        apply (all \<open>(clarsimp)?\<close>)
        apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
        done
    next
      case False
      define x where "x = hd (stack (alpha mem) i)"
      note SP = run_dp_pre[OF R(1) R(2) i False, folded x_def]
      have xn: "x < n" using Htop_lt[OF W False] by (simp add: x_def)
      have PS: "run_active_dp A i ((alpha mem, a), fin_of fA) = ((settle_dp i x (alpha mem), a), fin_of fA)"
        using True False by (simp add: run_active_dp_def x_def)
      have cost: "psiBD (settle_dp i x (alpha mem), a) + 100 * (length (stack (alpha mem) i) - length (stack (settle_dp i x (alpha mem)) i)) + 800
          \<le> psiBD (alpha mem, a)" by (rule psiBD_settle[OF i xn SP(1) R(3) SP(2)])
      have SV: "\<And>u. i \<noteq> x \<Longrightarrow> u < n \<Longrightarrow> i \<notin> set (sources_via (alpha mem) x u)" using SP(3) by blast
      show ?thesis
        unfolding run_on_dp_body_def SPEC_def
        apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec] set_flag_rule
            gwp_SPEC_final[OF settle_dp_prog_spec] gwp_case_prod)
        using W i iL L True False Ai PS SP xn SV x_def apply (all \<open>(not_cost, (simp add: x_def[symmetric]; fail))?\<close>)
        apply (all \<open>(clarsimp simp: x_def[symmetric])?\<close>)
        apply (all \<open>(insert cost, simp add: PS; fail)?\<close>)
        apply (all \<open>(rule each_operation_leI, uc_le, insert cost, simp, linarith?)?\<close>)
        done
    qed
  qed
qed

lemma run_on_dp_loop_spec:
  assumes I0: "inv_bulldoze fst inv_rows_dp (S0, fin0)" and mu: "mu = min_len fst (S0, fin0)"
  defines "A \<equiv> active fst (S0, fin0)"
  defines "Y \<equiv> report_dp_on A S0"
  assumes W: "well_formed_memory mem" and S: "(alpha mem, a) = Y" and L: "length fA = n" and F: "fin_of fA = fin0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem, finA). less_op i n) (run_on_dp_body n mu) (0, mem, fA)
    \<le> SPEC (\<lambda>(i, r, fA'). well_formed_memory r \<and> length fA' = n \<and> ((alpha r, a), fin_of fA') = fold (run_active_dp A) [0..<n] (Y, fin0)
        \<and> psiBD (alpha r, a) \<le> psiBD Y) (\<lambda>(i, r, fA'). each_operation (53 * n + psiBD Y - psiBD (alpha r, a) + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(i, r, fA'). well_formed_memory r \<and> length fA' = n \<and> i \<le> n \<and> ((alpha r, a), fin_of fA') = fold (run_active_dp A) [0..<i] (Y, fin0)
          \<and> run_inv_bdp A (fst S0) Y fin0 i ((alpha r, a), fin_of fA') \<and> psiBD (alpha r, a) \<le> psiBD Y"
        and E = "\<lambda>(i, r, fA'). 53 * (n - i) + psiBD (alpha r, a)" and B = "\<lambda>(i, r, fA'). i < n" and cb = 1
        and cf = "\<lambda>(i, r, fA') (i', r', fA''). 50 + psiBD (alpha r, a) - psiBD (alpha r', a)"]])
  subgoal using W S L F run_inv_bdp_0[OF I0] by (simp add: A_def Y_def)
  subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
  subgoal premises p for st
  proof -
    obtain i r fA' where st: "st = (i, r, fA')" by (metis prod.collapse)
    have J: "well_formed_memory r" "length fA' = n" "i < n" "((alpha r, a), fin_of fA') = fold (run_active_dp A) [0..<i] (Y, fin0)"
      "run_inv_bdp A (fst S0) Y fin0 i ((alpha r, a), fin_of fA')" "psiBD (alpha r, a) \<le> psiBD Y"
      using p st by auto
    have J': "run_inv_bdp A (fst S0) Y fin0 (Suc i) (run_active_dp A i ((alpha r, a), fin_of fA'))"
      using run_inv_bdp_step[OF I0, of i "((alpha r, a), fin_of fA')"] J(3,5) by (simp add: A_def Y_def)
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF run_on_dp_body_spec[OF I0 mu J(1) J(3) J(2), folded A_def, OF J(5)[unfolded Y_def]]])
      using J J' mult_diff_Suc[OF J(3), of 53] by (auto simp: Y_def split: prod.splits)
  qed
  subgoal using S by (auto split: prod.splits intro!: each_operation_mono)
  done

lemma run_on_dp_prog_spec:
  assumes I0: "inv_bulldoze fst inv_rows_dp (S0, fin0)" and mu: "mu = min_len fst (S0, fin0)"
    and W: "well_formed_memory mem" and S: "(alpha mem, a) = report_dp_on (active fst (S0, fin0)) S0" and L: "length fA = n"
    and F: "fin_of fA = fin0"
  shows "run_on_dp_prog n mu mem fA \<le> SPEC (\<lambda>(r, fA'). well_formed_memory r \<and> length fA' = n
        \<and> ((alpha r, a), fin_of fA') = report_run_phase_dp (S0, fin0) \<and> psiBD (alpha r, a) \<le> psiBD (alpha mem, a))
     (\<lambda>(r, fA'). each_operation (53 * n + psiBD (alpha mem, a) - psiBD (alpha r, a) + 5))"
  unfolding run_on_dp_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF run_on_dp_loop_spec[OF I0 mu W S L F]] gwp_case_prod)
  apply (all \<open>(clarsimp simp: report_run_phase_dp_def S)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  done

lemma run_on_dp_arrays_spec:
  assumes I0: "inv_bulldoze fst inv_rows_dp (S0, fin0)" and mu: "mu = min_len fst (S0, fin0)"
    and W: "wf_dp X" and S: "beta X = report_dp_on (active fst (S0, fin0)) S0" and L: "length fA = n"
    and F: "fin_of fA = fin0"
  shows "run_on_dp_arrays n mu X fA \<le> SPEC (\<lambda>(Y, fA'). wf_dp Y \<and> length fA' = n
        \<and> (beta Y, fin_of fA') = report_run_phase_dp (S0, fin0) \<and> psiBD (beta Y) \<le> psiBD (beta X))
     (\<lambda>(Y, fA'). each_operation (53 * n + psiBD (beta X) - psiBD (beta Y) + 5))"
proof -
  obtain mem spA cA where X: "X = (mem, spA, cA)" by (metis prod.collapse)
  define a where "a = \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>"
  have bX: "beta X = (alpha mem, a)" by (simp add: X beta_def a_def)
  have W0: "well_formed_memory mem" using W by (simp add: X)
  have S': "(alpha mem, a) = report_dp_on (active fst (S0, fin0)) S0" using S bX by simp
  have bR: "beta (r, spA, cA) = (alpha r, a)" for r by (simp add: beta_def a_def)
  show ?thesis
    unfolding run_on_dp_arrays_def X SPEC_def prod.case
    apply (spec_vcg rules: gwp_SPEC_final[OF run_on_dp_prog_spec[OF I0 mu W0 S' L F]] gwp_case_prod)
    using W apply (all \<open>(clarsimp simp: bR X bX[unfolded X])?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
qed

lemma bdp_rr_prog_spec:
  assumes W: "wf_dp X" and I: "inv_bulldoze fst inv_rows_dp (beta X, fin_of finA)"
    and U: "\<exists>s<n. \<not> fin_of finA s" and L: "length finA = n"
  shows "bdp_rr_prog n X finA \<le> SPEC (\<lambda>(Y, fA). wf_dp Y \<and> length fA = n
        \<and> (beta Y, fin_of fA) = report_run_phase_dp (beta X, fin_of finA) \<and> psiBD (beta Y) \<le> psiBD (beta X) + (810 * m' + 110 * n + 50))
     (\<lambda>(Y, fA). each_operation (810 * m' + 110 * n + 50 + psiBD (beta X) - psiBD (beta Y)))"
proof -
  obtain mem spA cA where X: "X = (mem, spA, cA)" by (metis prod.collapse)
  define S0 where "S0 = beta X"
  define A where "A = active fst (S0, fin_of finA)"
  define mu where "mu = min_len_upto (alpha mem) finA n"
  have W0: "well_formed_memory mem" using W by (simp add: X)
  have mu': "mu = min_len fst (S0, fin_of finA)"
    using min_len_upto_eq[OF U, where mem = mem] by (simp add: mu_def S0_def X min_len_def)
  note SU = report_run_setup_dp[OF I[folded S0_def], folded A_def]
  have AA0: "\<And>v. v < n \<Longrightarrow> A v = (False \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta X)) v) = mu))"
    by (auto simp: A_def active_def mu' fin_of_def S0_def)
  have mm: "off ! n = m'" by (rule off_n)
  have IR0: "inv_report_dp_on A 0 (beta (mem, spA, cA))" using SU(1) by (simp add: S0_def X)
  have AA0': "\<And>v. v < n \<Longrightarrow> A v = (False \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta (mem, spA, cA))) v) = mu))"
    using AA0 by (simp add: X)
  have RS: "\<And>r spA' cA'. beta (r, spA', cA') = report_dp_on A (beta (mem, spA, cA)) \<Longrightarrow>
      (alpha r, snd (beta (r, spA', cA'))) = report_dp_on (active fst (S0, fin_of finA)) S0"
    by (metis A_def S0_def X beta_simps(1) prod.collapse)
  have bb: "\<And>r spA' cA'. psiBD (beta (r, spA', cA')) = psiBD (alpha r, snd (beta (r, spA', cA')))" by (simp add: beta_def)
  show ?thesis
    unfolding bdp_rr_prog_def X SPEC_def prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF min_len_prog_spec]
        gwp_SPEC_final[OF report_dp_prog_specB[where A = A]] gwp_SPEC_final[OF run_on_dp_arrays_spec[OF I[folded S0_def]]] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using W W0 IR0 AA0' mm mu' apply (all \<open>(not_cost, (simp add: mu_def[symmetric]; fail))?\<close>)
    apply (all \<open>(not_cost, (simp add: A_def S0_def; fail))?\<close>)
    apply (all \<open>(clarsimp simp: mu_def[symmetric] A_def[symmetric] S0_def[symmetric])?\<close>)
    using W[unfolded X] apply (all \<open>(simp; fail)?\<close>)
    apply (all \<open>(simp add: S0_def X beta_def; fail)?\<close>)
    apply (all \<open>(simp only: beta_def prod.case)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp, linarith?)?\<close>)
    apply (all \<open>(clarsimp, linarith?)?\<close>)
    done
qed

subsection \<open>The rounds and the whole program\<close>

lemma bdp_rounds_body_spec:
  assumes W: "wf_dp X" and I: "inv_bulldoze fst inv_rows_dp (beta X, fin_of fA)"
    and U: "\<exists>s<n. \<not> fin_of fA s" and L: "length fA = n"
  shows "bdp_rounds_body n (go, X, fA) \<le> SPEC (\<lambda>(go', r, fA'). wf_dp r \<and> length fA' = n
        \<and> (beta r, fin_of fA') = bulldoze_round bulldoze_step_dp report_run_phase_dp (beta X, fin_of fA)
        \<and> go' = (\<exists>s<n. \<not> fin_of fA' s) \<and> psiBD (beta r) \<le> psiBD (beta X) + 1460 * m' + 236 * n + 75)
     (\<lambda>(go', r, fA'). each_operation (1460 * m' + 236 * n + 75 + psiBD (beta X) - psiBD (beta r)))"
proof -
  define Y where "Y = bulldoze_phase bulldoze_step_dp (beta X, fin_of fA)"
  have IY: "inv_bulldoze fst inv_rows_dp Y" using bulldoze_phase_correct(1)[OF bulldoze_step_dp_spec I] by (simp add: Y_def)
  have R1: "\<forall>s<n. snd Y s \<Longrightarrow> bulldoze_round bulldoze_step_dp report_run_phase_dp (beta X, fin_of fA) = Y"
    by (simp add: bulldoze_round_def Y_def)
  have R2: "\<not> (\<forall>s<n. snd Y s) \<Longrightarrow> bulldoze_round bulldoze_step_dp report_run_phase_dp (beta X, fin_of fA) = report_run_phase_dp Y"
    by (auto simp: bulldoze_round_def Y_def Let_def)
  show ?thesis
    unfolding bdp_rounds_body_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF bdp_phase_prog_spec] gwp_SPEC_final[OF unfinished_prog_spec]
        gwp_SPEC_final[OF bdp_rr_prog_spec] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using W I apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(not_cost, (simp add: Y_def[symmetric] IY; fail))?\<close>)
    apply (all \<open>(clarsimp simp: Y_def[symmetric])?\<close>)
    apply (all \<open>(insert IY R1 R2, auto simp: Y_def[symmetric]; fail)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp, linarith?)?\<close>)
    apply (all \<open>(linarith)?\<close>)
    apply (all \<open>(rule L)?\<close>)
    done
qed


lemma min_len_pos_bdp:
  assumes I: "inv_bulldoze fst inv_rows_dp X" and U: "\<exists>s<n. \<not> snd X s"
  shows "1 \<le> min_len fst X"
proof -
  obtain v where v: "v < n" "\<not> snd X v" "min_len fst X = length (settled_order (fst (fst X)) v)"
    using min_len_in[OF U, where proj = fst] by blast
  have "inv_row_dp (fst X) v" using I v(1) by (simp add: inv_bulldoze_def inv_rows_dp_def)
  then show ?thesis using inv_row_dp_D(4) v(3) by simp
qed

lemma bdp_rounds_loop_spec:
  assumes W: "wf_dp X" and I: "inv_bulldoze fst inv_rows_dp (beta X, fin_of fA)" and L: "length fA = n"
    and go: "go = (\<exists>s<n. \<not> fin_of fA s)"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(go, X, finA). RETURNT go) (bdp_rounds_body n) (go, X, fA)
    \<le> SPEC (\<lambda>(go', r, fA'). wf_dp r \<and> inv_bulldoze fst inv_rows_dp (beta r, fin_of fA') \<and> (\<forall>s<n. fin_of fA' s)
         \<and> psiBD (beta r) \<le> n * (1460 * m' + 236 * n + 85) + psiBD (beta X))
      (\<lambda>(go', r, fA'). each_operation (n * (1460 * m' + 236 * n + 85) + psiBD (beta X) - psiBD (beta r) + 2))"
proof -
  have E0: "(if go then (n + 1 - min_len fst (beta X, fin_of fA)) * (1460 * m' + 236 * n + 85) else 0) \<le> n * (1460 * m' + 236 * n + 85)"
  proof (cases go)
    case True
    then have "1 \<le> min_len fst (beta X, fin_of fA)" using min_len_pos_bdp[OF I] go by simp
    then show ?thesis using True by (simp add: mult_le_mono1)
  qed simp
  show ?thesis
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(go, r, fA'). wf_dp r \<and> length fA' = n \<and> inv_bulldoze fst inv_rows_dp (beta r, fin_of fA') \<and> go = (\<exists>s<n. \<not> fin_of fA' s)"
        and E = "\<lambda>(go, r, fA'). (if go then (n + 1 - min_len fst (beta r, fin_of fA')) * (1460 * m' + 236 * n + 85) else 0) + psiBD (beta r)"
        and B = "\<lambda>(go, r, fA'). go" and cb = 0
        and cf = "\<lambda>(go, r, fA') (go', r', fA''). 1460 * m' + 236 * n + 75 + psiBD (beta r) - psiBD (beta r')"]])
  subgoal using W I L go by simp
  subgoal for st by (cases st) (simp only: prod.case, rule return_spec)
  subgoal premises p for st
  proof -
    obtain g r fA' where st: "st = (g, r, fA')" by (metis prod.collapse)
    have J: "wf_dp r" "length fA' = n" "inv_bulldoze fst inv_rows_dp (beta r, fin_of fA')" "g" "\<exists>s<n. \<not> fin_of fA' s"
      using p st by auto
    have U': "\<exists>s<n. \<not> snd (beta r, fin_of fA') s" using J(5) by simp
    have mu: "min_len fst (beta r, fin_of fA') \<le> n" using min_len_le_n[OF bulldoze_step_dp_spec J(3) U'] .
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF bdp_rounds_body_spec[OF J(1) J(3) J(5) J(2)]])
      subgoal premises q for x
      proof -
        obtain g' r' fA'' where x: "x = (g', r', fA'')" by (metis prod.collapse)
        have Q: "wf_dp r'" "length fA'' = n"
          "(beta r', fin_of fA'') = bulldoze_round bulldoze_step_dp report_run_phase_dp (beta r, fin_of fA')"
          "g' = (\<exists>s<n. \<not> fin_of fA'' s)" "psiBD (beta r') \<le> psiBD (beta r) + 1460 * m' + 236 * n + 75"
          using q by (simp_all add: x)
        have inv': "inv_bulldoze fst inv_rows_dp (beta r', fin_of fA'')"
          using bulldoze_round_correct[OF bulldoze_step_dp_spec report_run_dp_spec J(3) U'] Q(3) by simp
        have prog: "min_len fst (beta r, fin_of fA') < min_len fst (beta r', fin_of fA'')" if g': g'
        proof -
          have "\<exists>s<n. \<not> snd (bulldoze_round bulldoze_step_dp report_run_phase_dp (beta r, fin_of fA')) s"
            using Q(4) g' by (simp add: Q(3)[symmetric])
          from bulldoze_round_progress[OF bulldoze_step_dp_spec report_run_dp_progress J(3) U' this] show ?thesis by (simp add: Q(3)[symmetric])
        qed
        have M: "(if g' then (n + 1 - min_len fst (beta r', fin_of fA'')) * (1460 * m' + 236 * n + 85) else 0) + (1460 * m' + 236 * n + 85)
            \<le> (n + 1 - min_len fst (beta r, fin_of fA')) * (1460 * m' + 236 * n + 85)"
          by (rule round_measure[OF mu prog])
        show ?thesis using Q inv' M J(4) by (simp add: x)
      qed
      done
  qed
  subgoal premises p for st
  proof -
    obtain a b c where st: "st = (a, b, c)" by (metis prod.collapse)
    have na: "a = False" using p st by auto
    have P: "wf_dp b" "inv_bulldoze fst inv_rows_dp (beta b, fin_of c)" "\<forall>s<n. fin_of c s"
      "psiBD (beta b) \<le> (if go then (n + 1 - min_len fst (beta X, fin_of fA)) * (1460 * m' + 236 * n + 85) else 0) + psiBD (beta X)"
      using p st by auto
    define K where "K = (if go then (n + 1 - min_len fst (beta X, fin_of fA)) * (1460 * m' + 236 * n + 85) else 0)"
    have K1: "K \<le> n * (1460 * m' + 236 * n + 85)" using E0 by (simp only: K_def)
    have K2: "psiBD (beta b) \<le> K + psiBD (beta X)" using P(4) by (simp only: K_def)
    show ?thesis unfolding st
      apply (simp only: prod.case na if_False K_def[symmetric] add_0_left add_0_right)
      apply (intro conjI each_operation_mono)
      apply (all \<open>insert P(1-3) K1 K2\<close>)
      apply (all \<open>assumption | linarith\<close>)
      done
  qed
  done
qed


lemma bdp_rounds_prog_spec:
  assumes W: "wf_dp X" and I: "inv_bulldoze fst inv_rows_dp (beta X, fin_of fA)" and L: "length fA = n"
  shows "bdp_rounds_prog n X fA \<le> SPEC (\<lambda>(r, fA'). wf_dp r \<and> inv_bulldoze fst inv_rows_dp (beta r, fin_of fA')
        \<and> (\<forall>s<n. fin_of fA' s) \<and> psiBD (beta r) \<le> n * (1460 * m' + 236 * n + 85) + psiBD (beta X))
     (\<lambda>(r, fA'). each_operation (8 * n + 10 + n * (1460 * m' + 236 * n + 85) + psiBD (beta X) - psiBD (beta r)))"
  unfolding bdp_rounds_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF unfinished_prog_spec] gwp_SPEC_final[OF bdp_rounds_loop_spec] gwp_case_prod)
  apply (all \<open>(not_cost, rule L)?\<close>)
  using W I apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(clarsimp)?\<close>)
  apply (all \<open>(simp only: each_operation_add, rule each_operation_mono, linarith)?\<close>)
  done


lemma rows_dp_final:
  assumes I: "inv_rows_dp X" and un: "unsettled (fst X) v = {}" and v: "v < n"
  shows "distance (fst X) v z = \<delta> v z"
proof -
  have RV: "inv_row_dp X v" using I v by (simp add: inv_rows_dp_def)
  note RD = inv_row_dp_D[OF RV]
  have eq: "set (settled_order (fst X) v) = reachable_set v" using inv_settled_order_full_iff[OF RD(1)] un by simp
  show ?thesis
  proof (cases "reachable v z")
    case True then show ?thesis using RD(2) eq by (auto simp: inv_distance_dp_def)
  next
    case False
    then have zL: "z \<notin> set (settled_order (fst X) v)" using eq by simp
    have "distance (fst X) v z = None" using distance_dp_lower(1)[OF RD(1) RD(2) zL] False by blast
    moreover have "\<delta> v z = None" using False by (simp add: delta_None_iff)
    ultimately show ?thesis by simp
  qed
qed

lemma psiBD_init: "psiBD (fold init_source_dp [0..<n] initial_state, initial_aux) \<le> 800 * (n * (n + m')) + 1340 * (n * m')"
  using psiD_init Phi_bull_le[of "fold init_source_dp [0..<n] initial_state"] unfolding psiBD_def by simp

lemma bdp_final_arith:
  assumes "x \<le> 800 * (n * (n + m')) + 1340 * (n * m')"
  shows "memory_size n m' + (20 * n + (25 * m' + 600)) + (135 * n + 5 + (Suc 0 + (n * n + 5 + (m' + 5 + (n + 5
      + (8 * n + (10 + (n * (1460 * m' + (236 * n + 85)) + x)) - y)))))) \<le> 5000 + (10000 * n + (5000 * m' + 5000 * (n * (n + m'))))"
proof -
  have f: "n * (1460 * m' + (236 * n + 85)) = 1460 * (m' * n) + 236 * (n * n) + 85 * n" by (simp add: algebra_simps)
  have g: "800 * (n * (n + m')) + 1340 * (n * m') = 800 * (n * n) + 2140 * (m' * n)" by (simp add: algebra_simps)
  have h: "5000 * (n * (n + m')) = 5000 * (n * n) + 5000 * (m' * n)" by (simp add: algebra_simps)
  have k: "8 * n + (10 + (n * (1460 * m' + (236 * n + 85)) + x)) - y \<le> 8 * n + (10 + (n * (1460 * m' + (236 * n + 85)) + x))" by simp
  have ms: "memory_size n m' = 24 + 13 * (n * n) + 5 * n + 3 * m'" by (rule memory_size_eq)
  from assms have a: "x \<le> 800 * (n * n) + 2140 * (m' * n)" using g by simp
  show ?thesis using a k ms f h by linarith
qed

lemma bdp_prog_spec:
  "bdp_prog n m' off dst wt \<le> SPEC (\<lambda>r. (\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t) \<and> length r = memory_size n m')
     (\<lambda>_. each_operation (5000 * ((n + 1) * (n + m' + 1))))"
proof -
  have fin: "\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t"
    if "inv_bulldoze fst inv_rows_dp (beta (r, spA, cA), fin_of fA)" "\<forall>s<n. fin_of fA s" for r spA cA fA
  proof (intro allI impI)
    fix s t assume st: "s < n" "t < n"
    have I: "inv_rows_dp (beta (r, spA, cA))" "fin_sound (fin_of fA) (alpha r)" using that(1) by (auto simp: inv_bulldoze_def)
    have "unsettled (alpha r) s = {}" using I(2) that(2) st by (auto simp: fin_sound_def)
    then have "distance (alpha r) s t = \<delta> s t" using rows_dp_final[OF I(1), of s t] st by simp
    then show "apsp_out n r s t = \<delta> s t" using distance_apsp_out[OF st] by simp
  qed
  have init_inv: "inv_bulldoze fst inv_rows_dp ((fold init_source_dp [0..<n] initial_state, initial_aux), fin_of (replicate n 0))"
    using init_round_dp by (simp add: inv_bulldoze_def inv_round_dp_def fin_sound_def fin_of_def)
  have nn: "n * n < word_bound" using nn_lt .
  have e: "5000 * ((n + 1) * (n + m' + 1)) = 5000 + (10000 * n + (5000 * m' + 5000 * (n * (n + m'))))"
    by (simp add: algebra_simps)
  show ?thesis
    unfolding bdp_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF setup_prog_spec] gwp_SPEC_final[OF init_dp_prog_spec] new_rule
        gwp_SPEC_final[OF mul_op_spec] gwp_SPEC_final[OF bdp_rounds_prog_spec] gwp_case_prod)
    using init_mem nn apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(not_cost, (simp add: beta_init init_inv; fail))?\<close>)
    apply (all \<open>(clarsimp simp: well_formed_memory_len beta_init fin)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le)?\<close>)
    apply (all \<open>(rule bdp_final_arith[OF psiBD_init])?\<close>)
    done
qed

text \<open>The end-to-end result for Bull+DP: the same output as the base algorithm, in
  \<open>O(n (n + m))\<close> with a larger constant.\<close>
theorem bdp_impl_correct:
  "llvm_htriple
     ($each_operation (5000 * ((n + 1) * (n + m' + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)
     (bdp_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS mem. \<up>((\<forall>s<n. \<forall>t<n. apsp_out n mem s t = \<delta> s t) \<and> length mem = memory_size n m') ** nat64_array_assn mem r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)"
  apply (rule ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule bdp_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using bdp_prog_spec unfolding SPEC_REST_emb'_conv .

end

end
