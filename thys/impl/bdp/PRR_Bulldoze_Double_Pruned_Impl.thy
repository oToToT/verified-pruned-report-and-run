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

sepref_register grelax_try grelax_body bdp_step_prog bdp_source_cond bdp_source_body bdp_source_prog bdp_phase_body bdp_phase_prog
  run_on_dp_body run_on_dp_prog bdp_rr_prog bdp_rounds_body bdp_rounds_prog bdp_prog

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

end

end
