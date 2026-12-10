section \<open>The Bulldoze variation in LLVM\<close>
theory PRR_Bulldoze_Impl
  imports PRR_APSP.PRR_APSP "PRR_Variants.PRR_Bulldoze"
begin

text \<open>
  The state of PR\&R is the memory array of theory \<open>PRR_Memory\<close>, unchanged. The flags
  \<open>fin\<close> of the Bulldoze variation are a second array of \<open>n\<close> words (1 = finished).
\<close>

subsection \<open>Programs\<close>

text \<open>Setting a flag goes through a function call, as the value is a constant.\<close>
definition set_flag :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "set_flag finA i v = mop_array_upd finA i v"

text \<open>Advance the pointer of the out-edge \<open>j = (s,u)\<close>.\<close>
definition bull_advance :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "bull_advance n mem s j = doN {
     u \<leftarrow> read_target mem j;
     p0 \<leftarrow> read_edge_pointer mem j;
     p \<leftarrow> skip_settled_prog n mem s u p0;
     mem \<leftarrow> write_edge_pointer mem j p;
     RETURNT (u, p, mem) }"

text \<open>Then either compare its candidate \<open>L[u][p]\<close> with the best one so far (\<open>c\<close> is 0 or
  the best vertex plus one, \<open>kd\<close>, \<open>kh\<close> its distance pair), or note that the edge blocks.\<close>
definition bull_consider :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<times> nat \<times> nat \<times> nat
    \<Rightarrow> (bool \<times> nat \<times> nat \<times> nat, ecost) nrest" where
  "bull_consider n finA mem s u p b = (case b of (blk, c, kd, kh) \<Rightarrow> doN {
     len \<leftarrow> read_settled_order_length mem u;
     found \<leftarrow> less_op p len;
     MIf found (doN {
       v \<leftarrow> read_settled_order n mem u p;
       dn \<leftarrow> read_distance_none n mem s v;
       MIf dn (RETURNT (blk, c, kd, kh)) (doN {
         d \<leftarrow> read_distance_value n mem s v;
         h \<leftarrow> read_distance_edges n mem s v;
         c0 \<leftarrow> eq_op c 0;
         better \<leftarrow> MIf c0 (RETURNT True) (doN { c1 \<leftarrow> sub_op c 1; lex_less3 d h v kd kh c1 });
         MIf better (doN { v1 \<leftarrow> add_op v 1; RETURNT (blk, v1, d, h) }) (RETURNT (blk, c, kd, kh)) }) })
     (doN {
       self \<leftarrow> eq_op u s;
       MIf self (RETURNT (blk, c, kd, kh)) (doN {
         f \<leftarrow> mop_array_nth finA u;
         nf \<leftarrow> eq_op f 0;
         MIf nf (RETURNT (True, c, kd, kh)) (RETURNT (blk, c, kd, kh)) }) }) })"

text \<open>One out-edge \<open>j\<close> of \<open>s\<close> in a Bulldoze step.\<close>
definition bull_edge_body :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> bool \<times> nat \<times> nat \<times> nat \<times> nat list
    \<Rightarrow> (nat \<times> bool \<times> nat \<times> nat \<times> nat \<times> nat list, ecost) nrest" where
  "bull_edge_body n finA s st = (case st of (j, blk, c, kd, kh, mem) \<Rightarrow> doN {
     (u, p, mem) \<leftarrow> bull_advance n mem s j;
     (blk, c, kd, kh) \<leftarrow> bull_consider n finA mem s u p (blk, c, kd, kh);
     j \<leftarrow> add_op j 1;
     RETURNT (j, blk, c, kd, kh, mem) })"

text \<open>A Bulldoze step. The result is 0 (Settled), 1 (Blocked) or 2 (Finished).\<close>
definition bull_step_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat, ecost) nrest" where
  "bull_step_prog n finA s mem = doN {
     lo \<leftarrow> read_offset mem s;
     s1 \<leftarrow> add_op s 1;
     hi \<leftarrow> read_offset mem s1;
     (j, blk, c, kd, kh, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, blk, c, kd, kh, mem). less_op j hi) (bull_edge_body n finA s)
       (lo, False, 0, 0, 0, mem);
     MIf blk (RETURNT (mem, 1)) (doN {
       c0 \<leftarrow> eq_op c 0;
       MIf c0 (RETURNT (mem, 2)) (doN {
         x \<leftarrow> sub_op c 1;
         mem \<leftarrow> settle_prog n mem s x;
         RETURNT (mem, 0) }) }) }"

definition bull_source_cond :: "nat list \<times> nat \<Rightarrow> (bool, ecost) nrest" where
  "bull_source_cond st = (case st of (mem, r) \<Rightarrow> eq_op r 0)"

definition bull_source_body :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<times> nat \<Rightarrow> (nat list \<times> nat, ecost) nrest" where
  "bull_source_body n finA s st = (case st of (mem, r) \<Rightarrow> bull_step_prog n finA s mem)"

text \<open>Steps for one source until it is blocked or finished; the result tells whether it is
  finished.\<close>
definition bull_source_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list \<times> bool, ecost) nrest" where
  "bull_source_prog n finA s mem = doN {
     (mem, r) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) bull_source_cond (bull_source_body n finA s) (mem, 0);
     f \<leftarrow> eq_op r 2;
     RETURNT (mem, f) }"

definition bull_phase_body :: "nat \<Rightarrow> nat \<times> nat list \<times> nat list \<Rightarrow> (nat \<times> nat list \<times> nat list, ecost) nrest" where
  "bull_phase_body n st = (case st of (s, mem, finA) \<Rightarrow> doN {
     f \<leftarrow> mop_array_nth finA s;
     z \<leftarrow> eq_op f 0;
     (mem, fs) \<leftarrow> MIf z (bull_source_prog n finA s mem) (RETURNT (mem, False));
     finA \<leftarrow> MIf fs (set_flag finA s 1) (RETURNT finA);
     s \<leftarrow> add_op s 1;
     RETURNT (s, mem, finA) })"

definition bull_phase_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat list, ecost) nrest" where
  "bull_phase_prog n mem finA = doN {
     (s, mem, finA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem, finA). less_op s n) (bull_phase_body n) (0, mem, finA);
     RETURNT (mem, finA) }"

text \<open>Whether some source is unfinished.\<close>
definition unfinished_body :: "nat list \<Rightarrow> nat \<times> bool \<Rightarrow> (nat \<times> bool, ecost) nrest" where
  "unfinished_body finA st = (case st of (s, b) \<Rightarrow> doN {
     f \<leftarrow> mop_array_nth finA s;
     z \<leftarrow> eq_op f 0;
     s \<leftarrow> add_op s 1;
     MIf z (RETURNT (s, True)) (RETURNT (s, b)) })"

definition unfinished_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (bool, ecost) nrest" where
  "unfinished_prog n finA = doN {
     (s, b) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, b). less_op s n) (unfinished_body finA) (0, False);
     RETURNT b }"

text \<open>The least number of settled vertices of an unfinished source (\<open>n + 1\<close> if there is none).\<close>
definition min_len_body :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat, ecost) nrest" where
  "min_len_body mem finA st = (case st of (s, mu) \<Rightarrow> doN {
     f \<leftarrow> mop_array_nth finA s;
     z \<leftarrow> eq_op f 0;
     len \<leftarrow> read_settled_order_length mem s;
     lt \<leftarrow> less_op len mu;
     s \<leftarrow> add_op s 1;
     MIf z (MIf lt (RETURNT (s, len)) (RETURNT (s, mu))) (RETURNT (s, mu)) })"

definition min_len_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat, ecost) nrest" where
  "min_len_prog n mem finA = doN {
     n1 \<leftarrow> add_op n 1;
     (s, mu) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mu). less_op s n) (min_len_body mem finA) (0, n1);
     RETURNT mu }"

text \<open>Whether \<open>s\<close> is in the set \<open>A\<close>: unfinished, with \<open>mu\<close> settled vertices.\<close>
definition is_active :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "is_active mem finA mu s = doN {
     f \<leftarrow> mop_array_nth finA s;
     z \<leftarrow> eq_op f 0;
     len \<leftarrow> read_settled_order_length mem s;
     e \<leftarrow> eq_op len mu;
     MIf z (RETURNT e) (RETURNT False) }"

definition ireport_on_body :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "ireport_on_body n finA mu st = (case st of (x, j, mem) \<Rightarrow> doN {
     x1 \<leftarrow> add_op x 1;
     hi \<leftarrow> read_offset mem x1;
     b \<leftarrow> less_op j hi;
     MIf b (doN {
       a \<leftarrow> is_active mem finA mu x;
       MIf a (doN {
         mem \<leftarrow> initial_report_edge_prog n mem x j;
         j \<leftarrow> add_op j 1;
         RETURNT (x, j, mem) })
       (RETURNT (x1, hi, mem)) })
     (RETURNT (x1, j, mem)) })"

definition ireport_on_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "ireport_on_prog n m finA mu mem = doN {
     (x, j, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, mem). less_op j m) (ireport_on_body n finA mu) (0, 0, mem);
     RETURNT mem }"

definition scan_on_body :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "scan_on_body n finA mu x u t st = (case st of (k, c, mem) \<Rightarrow> doN {
     s \<leftarrow> sub_op c 1;
     a \<leftarrow> is_active mem finA mu s;
     mem \<leftarrow> MIf a (offer_prog n mem s t) (RETURNT mem);
     c \<leftarrow> read_sources_via_next n mem x s;
     k \<leftarrow> add_op k 1;
     RETURNT (k, c, mem) })"

definition areport_on_step_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "areport_on_step_prog n finA mu mem = doN {
     (mem, u) \<leftarrow> queue_pop_prog mem;
     t \<leftarrow> read_stack_top mem u;
     x \<leftarrow> read_parent n mem u t;
     c \<leftarrow> read_sources_via_head n mem x u;
     (k, c, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, mem). less_op 0 c) (scan_on_body n finA mu x u t) (0, c, mem);
     RETURNT mem }"

definition pop_all_on_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "pop_all_on_prog n finA mu mem = monadic_WHILEIT (\<lambda>_. True) queue_nonempty (areport_on_step_prog n finA mu) mem"

definition run_on_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<times> nat list \<Rightarrow> (nat \<times> nat list \<times> nat list, ecost) nrest" where
  "run_on_body n mu st = (case st of (i, mem, finA) \<Rightarrow> doN {
     a \<leftarrow> is_active mem finA mu i;
     (mem, finA) \<leftarrow> MIf a (doN {
         he \<leftarrow> read_stack_empty mem i;
         MIf he (doN { finA \<leftarrow> set_flag finA i 1; RETURNT (mem, finA) })
           (doN { x \<leftarrow> read_stack_top mem i; mem \<leftarrow> settle_prog n mem i x; RETURNT (mem, finA) }) })
       (RETURNT (mem, finA));
     i \<leftarrow> add_op i 1;
     RETURNT (i, mem, finA) })"

definition run_on_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat list, ecost) nrest" where
  "run_on_prog n mu mem finA = doN {
     (i, mem, finA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem, finA). less_op i n) (run_on_body n mu) (0, mem, finA);
     RETURNT (mem, finA) }"

text \<open>The Report-and-Run Phase.\<close>
definition bull_rr_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat list, ecost) nrest" where
  "bull_rr_prog n mem finA = doN {
     mu \<leftarrow> min_len_prog n mem finA;
     m \<leftarrow> read_offset mem n;
     mem \<leftarrow> ireport_on_prog n m finA mu mem;
     mem \<leftarrow> pop_all_on_prog n finA mu mem;
     run_on_prog n mu mem finA }"

definition bull_rounds_body :: "nat \<Rightarrow> bool \<times> nat list \<times> nat list \<Rightarrow> (bool \<times> nat list \<times> nat list, ecost) nrest" where
  "bull_rounds_body n st = (case st of (go, mem, finA) \<Rightarrow> doN {
     (mem, finA) \<leftarrow> bull_phase_prog n mem finA;
     u \<leftarrow> unfinished_prog n finA;
     MIf u (doN {
       (mem, finA) \<leftarrow> bull_rr_prog n mem finA;
       u \<leftarrow> unfinished_prog n finA;
       RETURNT (u, mem, finA) })
     (RETURNT (False, mem, finA)) })"

definition bull_rounds_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat list, ecost) nrest" where
  "bull_rounds_prog n mem finA = doN {
     go \<leftarrow> unfinished_prog n finA;
     (go, mem, finA) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(go, mem, finA). RETURNT go) (bull_rounds_body n) (go, mem, finA);
     RETURNT (mem, finA) }"

text \<open>The whole Bulldoze variation: set up the memory and initialize as in PR\&R, then
  alternate the two phases. The flags are freed at the end.\<close>
definition bull_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "bull_prog n m offA dstA wtA = doN {
     mem \<leftarrow> setup_prog n m offA dstA wtA;
     mem \<leftarrow> init_prog n mem;
     finA \<leftarrow> mop_array_new nat64_assn 0 n;
     (mem, finA) \<leftarrow> bull_rounds_prog n mem finA;
     RETURNT mem }"

sepref_register set_flag bull_advance bull_consider bull_edge_body bull_step_prog bull_source_cond bull_source_body bull_source_prog bull_phase_body bull_phase_prog
  unfinished_body unfinished_prog min_len_body min_len_prog is_active ireport_on_body ireport_on_prog scan_on_body
  areport_on_step_prog pop_all_on_prog run_on_body run_on_prog bull_rr_prog bull_rounds_body bull_rounds_prog bull_prog

sepref_def set_flag_impl is "uncurry2 set_flag" :: "nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding set_flag_def by sepref

sepref_def bull_advance_impl is "uncurry3 bull_advance"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bull_advance_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_consider_impl is "uncurry6 bull_consider"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k
      *\<^sub>a (bool1_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn)\<^sup>d \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn"
  unfolding bull_consider_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_edge_body_impl is "uncurry3 bull_edge_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k
      *\<^sub>a (nat64_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bull_edge_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_step_impl is "uncurry3 bull_step_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_assn"
  unfolding bull_step_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_source_cond_impl is "bull_source_cond" :: "(nat64_array_assn \<times>\<^sub>a nat64_assn)\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding bull_source_cond_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_source_body_impl is "uncurry3 bull_source_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_array_assn \<times>\<^sub>a nat64_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_assn"
  unfolding bull_source_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_source_impl is "uncurry3 bull_source_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a bool1_assn"
  unfolding bull_source_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_phase_body_impl is "uncurry bull_phase_body"
  :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bull_phase_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_phase_impl is "uncurry2 bull_phase_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bull_phase_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def unfinished_body_impl is "uncurry unfinished_body"
  :: "nat64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a bool1_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a bool1_assn"
  unfolding unfinished_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def unfinished_impl is "uncurry unfinished_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding unfinished_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def min_len_body_impl is "uncurry2 min_len_body"
  :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn"
  unfolding min_len_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def min_len_impl is "uncurry2 min_len_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding min_len_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def is_active_impl is "uncurry3 is_active"
  :: "nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding is_active_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def ireport_on_body_impl is "uncurry3 ireport_on_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding ireport_on_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def ireport_on_impl is "uncurry4 ireport_on_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding ireport_on_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def scan_on_body_impl is "uncurry6 scan_on_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k
      *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding scan_on_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def areport_on_step_impl is "uncurry3 areport_on_step_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding areport_on_step_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_all_on_impl is "uncurry3 pop_all_on_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding pop_all_on_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_on_body_impl is "uncurry2 run_on_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding run_on_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_on_impl is "uncurry3 run_on_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding run_on_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_rr_impl is "uncurry2 bull_rr_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bull_rr_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_rounds_body_impl is "uncurry bull_rounds_body"
  :: "nat64_assn\<^sup>k *\<^sub>a (bool1_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bull_rounds_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_rounds_impl is "uncurry2 bull_rounds_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"
  unfolding bull_rounds_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def bull_impl is "uncurry4 bull_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding bull_prog_def nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref


subsection \<open>Specifications of the Bulldoze step\<close>

definition fin_of :: "nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "fin_of finA u \<longleftrightarrow> finA ! u \<noteq> 0"

text \<open>The best candidate so far: 0 or the vertex plus one, and its distance pair.\<close>
definition best_upd :: "nat \<times> nat \<times> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat \<times> nat \<times> nat" where
  "best_upd b v d = (case b of (c, kd, kh) \<Rightarrow> if c = 0 \<or> (d, v) < ((kd, kh), c - 1) then (v + 1, fst d, snd d) else b)"

lemma set_flag_spec: "i < length xs \<Longrightarrow> set_flag xs i v \<le> SPEC (\<lambda>r. r = xs[i := v]) (\<lambda>_. each_operation 2)"
  unfolding set_flag_def by (rule upd_spec)

lemmas set_flag_rule = gwp_SPEC_final[OF set_flag_spec]

context prr_csr
begin

lemma out_edges_csr: "s < n \<Longrightarrow> out_edges s = [off ! s..<off ! Suc s]"
proof -
  assume sn: "s < n"
  have "out_edges s = filter (\<lambda>j. csr_source off j = s) [0..<m']" unfolding out_edges_def m_eq by (intro filter_cong) (auto simp: es'_nth)
  also have "\<dots> = filter (\<lambda>j. off ! s \<le> j \<and> j < off ! Suc s) [0..<m']"
    using source_iff sn by (intro filter_cong) auto
  also have "\<dots> = [off ! s..<off ! Suc s]" using sn off_mono off_le_m by (intro filter_upt_interval) auto
  finally show ?thesis .
qed

lemma edge_in_out: "s < n \<Longrightarrow> off ! s \<le> j \<Longrightarrow> j < off ! Suc s \<Longrightarrow> j < m' \<and> es' ! j = (s, dst ! j)"
  using off_le_m[of "Suc s"] source_eqI es'_nth by fastforce

text \<open>The outcome of \<open>bull_consider\<close> for the candidate at position \<open>p\<close> of \<open>L[u]\<close>.\<close>
definition edge_outcome :: "nat prr_state \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<times> nat \<times> nat \<times> nat \<Rightarrow> bool \<times> nat \<times> nat \<times> nat" where
  "edge_outcome st fin s u p b = (case b of (blk, c, kd, kh) \<Rightarrow>
     if p < length (settled_order st u) then
       (if distance st s (settled_order st u ! p) = None then b
        else (blk, best_upd (c, kd, kh) (settled_order st u ! p) (the (distance st s (settled_order st u ! p)))))
     else (blk \<or> u \<noteq> s \<and> \<not> fin u, c, kd, kh))"

lemma bull_advance_spec:
  assumes W: "well_formed_memory mem" and s: "s < n" and j: "off ! s \<le> j" "j < off ! Suc s"
    and P: "inv_edge_pointer (alpha mem)"
  shows "bull_advance n mem s j \<le> SPEC (\<lambda>(u, p, r). u = dst ! j \<and> p = edge_pointer (advance_edge j (alpha mem)) j
       \<and> well_formed_memory r \<and> alpha r = advance_edge j (alpha mem))
     (\<lambda>(u, p, r). each_operation (40 * (p - edge_pointer (alpha mem) j) + 75))"
proof -
  have jm: "j < m'" and esj: "es' ! j = (s, dst ! j)" using edge_in_out[OF s j] by auto
  have u: "dst ! j < n" using dst_V[OF jm] .
  have P0: "edge_pointer (alpha mem) j \<le> length (settled_order (alpha mem) (dst ! j))"
    using P jm esj by (auto simp: inv_edge_pointer_def)
  have sk: "skip_settled (alpha mem) s (dst ! j) (edge_pointer (alpha mem) j) \<le> n"
    using skip_settled_props(2)[OF P0] L_len_le order_trans by blast
  have adv: "advance_edge j (alpha mem) = (alpha mem)\<lparr>edge_pointer := (edge_pointer (alpha mem))(j :=
      skip_settled (alpha mem) s (dst ! j) (edge_pointer (alpha mem) j))\<rparr>"
    by (simp add: advance_edge_def esj)
  show ?thesis
    unfolding bull_advance_def SPEC_def arith_defs adv
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF skip_settled_prog_spec])
    using W s jm u P0 sk apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

lemma L_range_bound: "well_formed_memory mem \<Longrightarrow> u < n \<Longrightarrow> p < length (settled_order (alpha mem) u) \<Longrightarrow> settled_order (alpha mem) u ! p + 1 < word_bound"
  using L_range[of mem u p] n2_lt by linarith

lemma bull_consider_spec:
  assumes W: "well_formed_memory mem" and s: "s < n" and u: "u < n" and F: "u < length finA"
  shows "bull_consider n finA mem s u p b \<le> SPEC (\<lambda>r. r = edge_outcome (alpha mem) (fin_of finA) s u p b) (\<lambda>_. each_operation 80)"
  unfolding bull_consider_def SPEC_def arith_defs
  apply (cases b)
  apply (spec_vcg rules: read_write_rules nth_rule)
  using W s u F apply (all \<open>(not_cost, (simp add: L_range; fail))?\<close>)
  apply (all \<open>(not_cost, (metis L_range_bound; fail))?\<close>)
  apply (all \<open>(post' simps: )?\<close>)
  apply (all \<open>(auto simp: edge_outcome_def best_upd_def fin_of_def; fail)?\<close>)
  done


lemma edge_outcome_same:
  "settled_order st' = settled_order st \<Longrightarrow> distance st' = distance st \<Longrightarrow> edge_outcome st' fin s u p b = edge_outcome st fin s u p b"
  by (cases b) (simp add: edge_outcome_def)

lemma bull_edge_body_spec:
  assumes W: "well_formed_memory mem" and s: "s < n" and j: "off ! s \<le> j" "j < off ! Suc s"
    and P: "inv_edge_pointer (alpha mem)" and F: "length finA = n"
  shows "bull_edge_body n finA s (j, blk, c, kd, kh, mem) \<le> SPEC (\<lambda>(j', blk', c', kd', kh', r). j' = Suc j
       \<and> well_formed_memory r \<and> alpha r = advance_edge j (alpha mem)
       \<and> (blk', c', kd', kh') = edge_outcome (alpha mem) (fin_of finA) s (dst ! j) (edge_pointer (advance_edge j (alpha mem)) j) (blk, c, kd, kh))
     (\<lambda>_. each_operation (40 * (edge_pointer (advance_edge j (alpha mem)) j - edge_pointer (alpha mem) j) + 160))"
proof -
  have jm: "j < m'" using edge_in_out[OF s j] by auto
  have u: "dst ! j < n" "dst ! j < length finA" using dst_V[OF jm] F by auto
  have jM: "j + 1 < word_bound" using jm m_lt by linarith
  have eo: "edge_outcome (advance_edge j (alpha mem)) f s' u p b = edge_outcome (alpha mem) f s' u p b" for f s' u p b
    by (rule edge_outcome_same) (simp_all add: advance_edge_simps)
  show ?thesis
    unfolding bull_edge_body_def SPEC_def arith_defs
    apply (spec_vcg rules: gwp_SPEC_final[OF bull_advance_spec] gwp_SPEC_final[OF bull_consider_spec] gwp_case_prod)
    using W s j P u jM apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: eo)?\<close>)
    done
qed

subsubsection \<open>The edges of one step\<close>

text \<open>The outcome of the step's scan over a list of out-edges of \<open>s\<close>, and the candidates
  it has seen.\<close>
definition outcomes :: "nat prr_state \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool \<times> nat \<times> nat \<times> nat" where
  "outcomes st fin s l = fold (\<lambda>e b. edge_outcome st fin s (dst ! e) (edge_pointer (advanced s st) e) b) l (False, 0, 0, 0)"

definition cands :: "nat prr_state \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat set" where
  "cands A s l = {edge_candidate A e | e. e \<in> set l \<and> edge_found A e \<and> distance A s (edge_candidate A e) \<noteq> None}"

lemma out_edge_nth: "e \<in> set (out_edges s) \<Longrightarrow> e < m' \<and> es' ! e = (s, dst ! e)"
  using es'_nth by (auto simp: out_edges_iff prod_eq_iff)

lemma outcomes_correct':
  fixes st :: "nat prr_state"
  assumes l: "set l \<subseteq> set (out_edges s)"
  defines "A \<equiv> advanced s st"
  defines "key \<equiv> \<lambda>v. (the (distance A s v), v)"
  shows "fst (outcomes st fin s l) = (\<exists>e\<in>set l. edge_blocked fin A e)
    \<and> (fst (snd (outcomes st fin s l)) = 0 \<longleftrightarrow> cands A s l = {})
    \<and> (cands A s l \<noteq> {} \<longrightarrow> snd (outcomes st fin s l) = (Suc (snd (Min (key ` cands A s l))), fst (Min (key ` cands A s l))))"
  using l
proof (induction l rule: rev_induct)
  case Nil show ?case by (simp add: outcomes_def cands_def)
next
  case (snoc e l)
  have el: "e \<in> set (out_edges s)" and ls: "set l \<subseteq> set (out_edges s)" using snoc.prems by auto
  have IH1: "fst (outcomes st fin s l) = (\<exists>e\<in>set l. edge_blocked fin A e)"
    and IH2: "fst (snd (outcomes st fin s l)) = 0 \<longleftrightarrow> cands A s l = {}"
    and IH3: "cands A s l \<noteq> {} \<Longrightarrow> snd (outcomes st fin s l) = (Suc (snd (Min (key ` cands A s l))), fst (Min (key ` cands A s l)))"
    using snoc.IH[OF ls] by auto
  have ee: "es' ! e = (s, dst ! e)" using out_edge_nth[OF el] by simp
  define b where "b = outcomes st fin s l"
  define p where "p = edge_pointer A e"
  have SO: "settled_order A = settled_order st" "distance A = distance st" by (simp_all add: A_def advanced_simps)
  have res: "outcomes st fin s (l @ [e]) = edge_outcome st fin s (dst ! e) p b"
    by (simp add: outcomes_def b_def p_def A_def)
  have found: "edge_found A e \<longleftrightarrow> p < length (settled_order st (dst ! e))"
    "edge_candidate A e = settled_order st (dst ! e) ! p"
    using SO by (simp_all add: edge_found_def edge_candidate_def ee p_def)
  have blocked: "edge_blocked fin A e \<longleftrightarrow> \<not> p < length (settled_order st (dst ! e)) \<and> dst ! e \<noteq> s \<and> \<not> fin (dst ! e)"
    using found by (simp add: edge_blocked_def ee)
  have K: "cands A s (l @ [e]) = cands A s l \<union> (if edge_found A e \<and> distance A s (edge_candidate A e) \<noteq> None then {edge_candidate A e} else {})"
    by (auto simp: cands_def)
  have finK: "finite (cands A s l)"
  proof -
    have "cands A s l \<subseteq> edge_candidate A ` set l" by (auto simp: cands_def)
    then show ?thesis by (rule finite_subset) simp
  qed
  obtain blk c kd kh where B: "b = (blk, c, kd, kh)" by (cases b)
  have Bo: "outcomes st fin s l = (blk, c, kd, kh)" using B by (simp add: b_def)
  have IH1': "blk = (\<exists>e\<in>set l. edge_blocked fin A e)" using IH1 Bo by simp
  have P1: "fst (outcomes st fin s (l @ [e])) = (\<exists>e\<in>set (l @ [e]). edge_blocked fin A e)"
    unfolding res B using IH1' found blocked by (auto simp: edge_outcome_def split: if_splits)
  have P23: "(fst (snd (outcomes st fin s (l @ [e]))) = 0 \<longleftrightarrow> cands A s (l @ [e]) = {})
    \<and> (cands A s (l @ [e]) \<noteq> {} \<longrightarrow> snd (outcomes st fin s (l @ [e])) = (Suc (snd (Min (key ` cands A s (l @ [e])))), fst (Min (key ` cands A s (l @ [e])))))"
  proof (cases "edge_found A e \<and> distance A s (edge_candidate A e) \<noteq> None")
    case False
    then have so: "snd (edge_outcome st fin s (dst ! e) p b) = (c, kd, kh)"
      using found SO by (auto simp: edge_outcome_def B)
    have ol: "snd (outcomes st fin s l) = (c, kd, kh)" using Bo by simp
    have Kl: "cands A s (l @ [e]) = cands A s l" using K False by auto
    show ?thesis unfolding res Kl so using IH2 IH3 ol by simp
  next
    case True
    define v where "v = edge_candidate A e"
    have Kv: "cands A s (l @ [e]) = insert v (cands A s l)" using K True by (simp add: v_def)
    have eo: "snd (edge_outcome st fin s (dst ! e) p b) = best_upd (c, kd, kh) v (the (distance A s v))"
      using True found SO by (auto simp: edge_outcome_def B v_def)
    show ?thesis
    proof (cases "cands A s l = {}")
      case True
      then have "c = 0" using IH2 Bo by simp
      then show ?thesis unfolding res eo Kv using True by (simp add: best_upd_def key_def)
    next
      case ne: False
      define M where "M = Min (key ` cands A s l)"
      have cM: "(c, kd, kh) = (Suc (snd M), fst M)" using IH3[OF ne] Bo by (simp add: M_def)
      have Mins: "Min (key ` insert v (cands A s l)) = min (key v) M"
        using finK ne by (simp add: M_def Min_insert)
      have kv: "key v = (the (distance A s v), v)" by (simp add: key_def)
      show ?thesis unfolding res eo Kv Mins
        using cM kv by (cases M) (auto simp: best_upd_def min_def not_less dest: antisym)
    qed
  qed
  show ?case using P1 P23 by blast
qed

lemma outcomes_correct:
  fixes st :: "nat prr_state" and s :: nat
  defines "A \<equiv> advanced s st"
  shows "fst (outcomes st fin s (out_edges s)) = (\<exists>e\<in>set (out_edges s). edge_blocked fin A e)"
    "fst (snd (outcomes st fin s (out_edges s))) = 0 \<longleftrightarrow> bulldoze_candidates A s = {}"
    "bulldoze_candidates A s \<noteq> {} \<Longrightarrow> fst (snd (outcomes st fin s (out_edges s))) = Suc (bulldoze_choice A s)"
proof -
  have C: "cands A s (out_edges s) = bulldoze_candidates A s" by (auto simp: cands_def bulldoze_candidates_def)
  note O = outcomes_correct'[of "out_edges s" s st fin, folded A_def, unfolded C]
  show "fst (outcomes st fin s (out_edges s)) = (\<exists>e\<in>set (out_edges s). edge_blocked fin A e)"
    "fst (snd (outcomes st fin s (out_edges s))) = 0 \<longleftrightarrow> bulldoze_candidates A s = {}"
    using O by simp_all
  assume "bulldoze_candidates A s \<noteq> {}"
  then show "fst (snd (outcomes st fin s (out_edges s))) = Suc (bulldoze_choice A s)"
    using O by (simp add: bulldoze_choice_def)
qed

lemma fold_advance_edge_simps:
  "settled_order (fold advance_edge l st) = settled_order st" "settled (fold advance_edge l st) = settled st"
  "distance (fold advance_edge l st) = distance st" "queue (fold advance_edge l st) = queue st"
  by (induction l arbitrary: st) (simp_all add: advance_edge_simps)

lemma fold_advance_edge_inv: "inv_edge_pointer st \<Longrightarrow> inv_edge_pointer (fold advance_edge l st)"
  by (induction l arbitrary: st) (simp_all add: advance_edge_inv)

text \<open>Advancing pointers only lowers \<open>Phi_pointer\<close>.\<close>
lemma psi_fold_advance':
  assumes "inv_edge_pointer st" "set l \<subseteq> {..<m'}" "\<And>u. length (settled_order st u) \<le> n"
  shows "psi (fold advance_edge l st) + 50 * (Phi_pointer st - Phi_pointer (fold advance_edge l st)) = psi st
    \<and> Phi_pointer (fold advance_edge l st) \<le> Phi_pointer st \<and> Phi_bull (fold advance_edge l st) = Phi_bull st"
  using assms
proof (induction l arbitrary: st)
  case Nil show ?case by simp
next
  case (Cons e l)
  have e: "e < m'" using Cons.prems(2) by simp
  have Ph: "Phi_pointer (advance_edge e st) + (edge_pointer (advance_edge e st) e - edge_pointer st e) = Phi_pointer st"
    "Phi_scan (advance_edge e st) = Phi_scan st" "Phi_settle (advance_edge e st) = Phi_settle st"
    "Phi_stack (advance_edge e st) = Phi_stack st" "Phi_bull (advance_edge e st) = Phi_bull st"
    using advance_edge_Phi[OF Cons.prems(1) e[unfolded m_eq[symmetric]] Cons.prems(3)] by (simp_all add: advance_edge_simps)
  have P': "inv_edge_pointer (advance_edge e st)" by (rule advance_edge_inv[OF Cons.prems(1)])
  have l': "set l \<subseteq> {..<m'}" using Cons.prems(2) by simp
  have Ln': "\<And>u. length (settled_order (advance_edge e st) u) \<le> n" using Cons.prems(3) by (simp add: advance_edge_simps)
  note IH = Cons.IH[OF P' l' Ln']
  have ps: "psi (advance_edge e st) + 50 * (Phi_pointer st - Phi_pointer (advance_edge e st)) = psi st"
    "Phi_pointer (advance_edge e st) \<le> Phi_pointer st" using Ph unfolding psi_def by linarith+
  show ?case using IH ps Ph(5) by (simp add: psi_def) linarith
qed

lemmas psi_fold_advance = psi_fold_advance'[THEN conjunct1] psi_fold_advance'[THEN conjunct2, THEN conjunct1]
  psi_fold_advance'[THEN conjunct2, THEN conjunct2]

lemma bull_edge_loop_spec:
  assumes W: "well_formed_memory mem" and s: "s < n" and P: "inv_edge_pointer (alpha mem)" and F: "length finA = n"
    and lo: "lo = off ! s" and hi: "hi = off ! Suc s"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, blk, c, kd, kh, mem). less_op j hi) (bull_edge_body n finA s) (lo, False, 0, 0, 0, mem)
    \<le> SPEC (\<lambda>(j, blk, c, kd, kh, r). well_formed_memory r \<and> alpha r = advanced s (alpha mem)
        \<and> (blk, c, kd, kh) = outcomes (alpha mem) (fin_of finA) s (out_edges s))
       (\<lambda>_. each_operation (163 * out_degree s + 40 * (Phi_pointer (alpha mem) - Phi_pointer (advanced s (alpha mem))) + 3))"
proof -
  have lohi: "lo \<le> hi" using s lo hi off_mono by simp
  have oe: "out_edges s = [lo..<hi]" using out_edges_csr[OF s] lo hi by simp
  have adv: "advanced s (alpha mem) = fold advance_edge [lo..<hi] (alpha mem)" by (simp add: advanced_def oe)
  have sub: "set [lo..<hi] \<subseteq> {..<m'}" using hi off_le_m[of "Suc s"] s by auto
  note PA = psi_fold_advance[OF P sub L_len_le, folded adv]
  define I where "I = (\<lambda>(j, blk, c, kd, kh, r). well_formed_memory r \<and> lo \<le> j \<and> j \<le> hi
      \<and> alpha r = fold advance_edge [lo..<j] (alpha mem) \<and> (blk, c, kd, kh) = outcomes (alpha mem) (fin_of finA) s [lo..<j])"
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where I = I
          and E = "\<lambda>(j, blk, c, kd, kh, r). 163 * (hi - j) + 40 * Phi_pointer (alpha r)" and B = "\<lambda>(j, blk, c, kd, kh, r). j < hi"
          and cb = 1 and cf = "\<lambda>(j, blk, c, kd, kh, r) (j', blk', c', kd', kh', r'). 40 * (edge_pointer (alpha r') j - edge_pointer (alpha r) j) + 160"]])
    subgoal using W lohi by (simp add: I_def outcomes_def)
    subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain j blk c kd kh r where st: "st = (j, blk, c, kd, kh, r)" by (metis prod.collapse)
      have J: "well_formed_memory r" "lo \<le> j" "j < hi" "alpha r = fold advance_edge [lo..<j] (alpha mem)"
        "(blk, c, kd, kh) = outcomes (alpha mem) (fin_of finA) s [lo..<j]"
        using p by (auto simp: I_def st)
      have jj: "off ! s \<le> j" "j < off ! Suc s" using J(2,3) lo hi by simp_all
      have jm: "j < m'" using edge_in_out[OF s jj] by simp
      have Pr: "inv_edge_pointer (alpha r)" using fold_advance_edge_inv[OF P] J(4) by simp
      have je: "j \<in> set (out_edges s)" using oe J(2,3) by simp
      have upt: "[lo..<Suc j] = [lo..<j] @ [j]" using J(2) by simp
      have sk: "skip_settled (alpha r) = skip_settled (alpha mem)"
        by (rule skip_settled_cong) (simp_all add: J(4) fold_advance_edge_simps)
      have ep: "edge_pointer (alpha r) j = edge_pointer (alpha mem) j" using J(4) by (simp add: fold_advance_edge[OF distinct_upt])
      have ptr: "edge_pointer (advance_edge j (alpha r)) j = edge_pointer (advanced s (alpha mem)) j"
        using je by (simp add: advance_edge_simps advanced_simps sk ep)
      have eo: "edge_outcome (alpha r) = edge_outcome (alpha mem)"
        using J(4) by (simp add: fun_eq_iff edge_outcome_same fold_advance_edge_simps)
      have Ph: "Phi_pointer (advance_edge j (alpha r)) + (edge_pointer (advance_edge j (alpha r)) j - edge_pointer (alpha r) j) = Phi_pointer (alpha r)"
        using advance_edge_Phi(1)[OF Pr jm[unfolded m_eq[symmetric]] L_len_le] by (simp add: advance_edge_simps)
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF bull_edge_body_spec[OF J(1) s jj Pr F]])
        using J Ph upt ptr eo mult_diff_Suc[OF J(3), of 163]
        by (auto simp: I_def outcomes_def)
    qed
    subgoal premises p for st
    proof -
      obtain j blk c kd kh r where st: "st = (j, blk, c, kd, kh, r)" by (metis prod.collapse)
      have J: "well_formed_memory r" "j = hi" "alpha r = fold advance_edge [lo..<j] (alpha mem)"
        "(blk, c, kd, kh) = outcomes (alpha mem) (fin_of finA) s [lo..<j]"
        using p by (auto simp: I_def st)
      have "163 * (hi - lo) + 40 * Phi_pointer (alpha mem) - (163 * (hi - j) + 40 * Phi_pointer (alpha r)) + 1 + 2
          \<le> 163 * out_degree s + 40 * (Phi_pointer (alpha mem) - Phi_pointer (advanced s (alpha mem))) + 3"
        using J(2,3) PA(2) adv s lo hi by (simp add: out_degree_csr)
      then show ?thesis using J adv oe by (auto simp: st intro!: each_operation_mono)
    qed
    done
qed


subsubsection \<open>The step\<close>

definition res_of :: "nat \<Rightarrow> bulldoze_result" where
  "res_of r = (if r = 0 then Settled else if r = 1 then Blocked else Finished)"

text \<open>The potential of the Bulldoze variation: that of PR\&R, and \<open>Phi_bull\<close> for the scans of
  the out-edges in steps that settle a vertex.\<close>
definition psiB :: "nat prr_state \<Rightarrow> nat" where
  "psiB st = psi st + 170 * Phi_bull st"

text \<open>The preconditions of \<open>settle_prog\<close> for the target of a source.\<close>
lemma settle_pre_rows:
  assumes I: "inv_rows st" and s: "s < n" and ne: "unsettled st s \<noteq> {}"
  defines "x \<equiv> next_target st s"
  shows "x < n" "\<not> settled st s x" "length (settled_order st s) < n" "\<And>u. s \<noteq> x \<Longrightarrow> u < n \<Longrightarrow> s \<notin> set (sources_via st x u)"
    "distance st s x \<noteq> None" "fst (the (distance st s x)) + max_weight wt < word_bound" "snd (the (distance st s x)) + 2 < word_bound"
proof -
  have R: "inv_row st s" using I s by (simp add: inv_rows_def)
  note RD = inv_row_D[OF R]
  note TE = next_target_exact[OF RD(1) RD(4) RD(2) ne x_def[THEN meta_eq_to_obj_eq]]
  show "x < n" using reachable_V[OF TE(5)] s by auto
  show nx: "\<not> settled st s x" using TE(6) inv_settled_order_settled[OF RD(1)] by simp
  show "length (settled_order st s) < n" using length_settled_order_le(2)[OF RD(1) s ne] .
  show "\<And>u. s \<noteq> x \<Longrightarrow> u < n \<Longrightarrow> s \<notin> set (sources_via st x u)" using I TE(6) by (auto simp: inv_rows_def inv_sources_via_def)
  show D: "distance st s x \<noteq> None" using TE(3,5) reachable_delta by fastforce
  show "fst (the (distance st s x)) + max_weight wt < word_bound" "snd (the (distance st s x)) + 2 < word_bound"
    using D_ok[OF RD(1,2) s D] by auto
qed

lemma bull_step_prog_spec:
  assumes W: "well_formed_memory mem" and I: "inv_rows (alpha mem)" and F: "fin_sound (fin_of finA) (alpha mem)"
    and s: "s < n" and L: "length finA = n"
  shows "bull_step_prog n finA s mem \<le> SPEC (\<lambda>(r, res). well_formed_memory r
        \<and> bulldoze_step (fin_of finA) s (alpha mem) = (alpha r, res_of res) \<and> psiB (alpha r) + (if res = 0 then 10 else 0) \<le> psiB (alpha mem)
        \<and> res \<le> 2)
     (\<lambda>(r, res). each_operation (if res = 0 then psiB (alpha mem) - psiB (alpha r) - 10
        else 163 * out_degree s + 60 + psiB (alpha mem) - psiB (alpha r)))"
proof -
  define st where "st = alpha mem"
  define A where "A = advanced s st"
  define Out where "Out = outcomes st (fin_of finA) s (out_edges s)"
  note OC = outcomes_correct[where s=s and st=st and fin="fin_of finA", folded A_def Out_def]
  have IA: "inv_rows A" using advanced_rows[OF I] by (simp add: A_def st_def)
  have QA: "queue A = []" using IA by (simp add: inv_rows_def)
  have P: "inv_edge_pointer st" using I by (simp add: inv_rows_def st_def)
  have oe: "set (out_edges s) \<subseteq> {..<m'}" by (auto simp: out_edges_iff)
  have adv: "A = fold advance_edge (out_edges s) st" by (simp add: A_def advanced_def)
  note PA = psi_fold_advance[OF P oe L_len_le[of mem, folded st_def], folded adv]
  have pA: "psiB A + 50 * (Phi_pointer st - Phi_pointer A) = psiB st" using PA(1,3) by (simp add: psiB_def)
  have blocked: "fst Out \<Longrightarrow> bulldoze_step (fin_of finA) s st = (A, Blocked)"
    using OC(1) by (simp add: bulldoze_step_def A_def)
  have finished: "\<not> fst Out \<Longrightarrow> fst (snd Out) = 0 \<Longrightarrow> bulldoze_step (fin_of finA) s st = (A, Finished)"
    using OC(1,2) by (simp add: bulldoze_step_def A_def)
  have settled: "fst (snd Out) - 1 = next_target A s \<and> unsettled A s \<noteq> {}
      \<and> bulldoze_step (fin_of finA) s st = (settle s (fst (snd Out) - 1) A, Settled)"
    if nb: "\<not> fst Out" and nz: "fst (snd Out) \<noteq> 0"
  proof -
    have C: "bulldoze_candidates A s \<noteq> {}" using OC(2) nz by simp
    have ne: "unsettled st s \<noteq> {}" using bulldoze_candidates_empty[OF I[folded st_def] s] C A_def by blast
    have nb': "\<not> (\<exists>e\<in>set (out_edges s). edge_blocked (fin_of finA) (advanced s st) e)" using OC(1) nb by (simp add: A_def)
    have ch: "bulldoze_choice A s = next_target st s"
      using bulldoze_choice_next_target(2)[OF I[folded st_def] F[folded st_def] s ne nb'] by (simp add: A_def)
    have x: "fst (snd Out) - 1 = bulldoze_choice A s" using OC(3)[OF C] by simp
    have NA: "next_target A s = next_target st s" "unsettled A s = unsettled st s" by (simp_all add: A_def)
    show ?thesis using ch x C ne nb' NA by (simp add: bulldoze_step_def A_def[symmetric])
  qed
  have settle_cost: "psiB (settle s x A) + 300 * out_degree x + 100 * (length (stack A s) - length (stack (settle s x A) s)) + 700
      + 170 * out_degree s + 50 * (Phi_pointer st - Phi_pointer A) \<le> psiB st"
    if x: "x = next_target A s" and ne: "unsettled A s \<noteq> {}" for x
  proof -
    note SP = settle_pre_rows[OF IA s ne, folded x]
    have "psi (settle s x A) + 300 * out_degree x + 100 * (length (stack A s) - length (stack (settle s x A) s)) + 700 \<le> psi A"
      by (rule psi_settle[OF s SP(1,2) QA])
    moreover have "Phi_bull (settle s x A) + out_degree s = Phi_bull A" by (rule Phi_bull_settle[OF s SP(3)])
    ultimately show ?thesis using pA unfolding psiB_def by linarith
  qed
  obtain Ob Oc Okd Okh where Oeq: "Out = (Ob, Oc, Okd, Okh)" by (cases Out)
  have advA: "advanced s (alpha mem) = A" by (simp add: A_def st_def)
  have outO: "outcomes (alpha mem) (fin_of finA) s (out_edges s) = (Ob, Oc, Okd, Okh)" using Oeq by (simp add: Out_def st_def)
  have pA': "psiB A + 50 * (Phi_pointer (alpha mem) - Phi_pointer A) = psiB (alpha mem)" using pA by (simp add: st_def)
  have SX: "Oc - 1 < n \<and> \<not> settled A s (Oc - 1) \<and> length (settled_order A s) < n
      \<and> (\<forall>u. s \<noteq> Oc - 1 \<longrightarrow> u < n \<longrightarrow> s \<notin> set (sources_via A (Oc - 1) u))
      \<and> distance A s (Oc - 1) \<noteq> None \<and> fst (the (distance A s (Oc - 1))) + max_weight wt < word_bound
      \<and> snd (the (distance A s (Oc - 1))) + 2 < word_bound
      \<and> bulldoze_step (fin_of finA) s (alpha mem) = (settle s (Oc - 1) A, Settled)
      \<and> psiB (settle s (Oc - 1) A) + 300 * out_degree (Oc - 1) + 100 * (length (stack A s) - length (stack (settle s (Oc - 1) A) s)) + 700
      + 170 * out_degree s + 50 * (Phi_pointer (alpha mem) - Phi_pointer A) \<le> psiB (alpha mem)
      \<and> psiB (settle s (Oc - 1) A) + 10 \<le> psiB (alpha mem)"
    if "\<not> Ob" "Oc \<noteq> 0"
  proof -
    note SE = settled[unfolded Oeq fst_conv snd_conv, OF that]
    note SP = settle_pre_rows[OF IA s SE[THEN conjunct2, THEN conjunct1], folded SE[THEN conjunct1]]
    have "psiB (settle s (Oc - 1) A) + 300 * out_degree (Oc - 1) + 100 * (length (stack A s) - length (stack (settle s (Oc - 1) A) s)) + 700
      + 170 * out_degree s + 50 * (Phi_pointer st - Phi_pointer A) \<le> psiB st"
      by (rule settle_cost[OF SE[THEN conjunct1] SE[THEN conjunct2, THEN conjunct1]])
    then show ?thesis using SP SE by (simp add: st_def)
  qed
  have BX: "Ob \<Longrightarrow> bulldoze_step (fin_of finA) s (alpha mem) = (A, Blocked)" using blocked by (simp add: Oeq st_def)
  have FX: "\<not> Ob \<Longrightarrow> Oc = 0 \<Longrightarrow> bulldoze_step (fin_of finA) s (alpha mem) = (A, Finished)" using finished by (simp add: Oeq st_def)
  have s1: "s + 1 < word_bound" using s n2_lt by simp
  note SX' = SX[unfolded A_def st_def] and BX' = BX[unfolded A_def st_def] and FX' = FX[unfolded A_def st_def]
  have F1: "40 * (Phi_pointer (alpha mem) - Phi_pointer A) + psiB A \<le> psiB (alpha mem)" using pA' by linarith
  have F2: "163 * out_degree s + 40 * (Phi_pointer (alpha mem) - Phi_pointer A)
      + 180 * out_degree (Oc - 1) + 100 * (length (stack A s) - length (stack (settle s (Oc - 1) A) s)) + 200
      + psiB (settle s (Oc - 1) A) + 10 \<le> psiB (alpha mem)" if "\<not> Ob" "Oc \<noteq> 0"
    using SX[OF that] by linarith
  show ?thesis
  proof (cases "\<not> Ob \<and> Oc \<noteq> 0")
    case True
    note SXT = SX[OF True[THEN conjunct1] True[THEN conjunct2], unfolded A_def st_def]
    note F2T = F2[OF True[THEN conjunct1] True[THEN conjunct2], unfolded A_def st_def]
    show ?thesis
      unfolding bull_step_prog_def SPEC_def eq_op_def sub_op_def
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF bull_edge_loop_spec]
          gwp_SPEC_final[OF settle_prog_spec] gwp_case_prod)
      apply (all \<open>(not_cost, rule L)?\<close>)
      using W s P[unfolded st_def] s1 True apply (all \<open>(not_cost, (simp add: outO; fail))?\<close>)
      apply (all \<open>(clarsimp simp: outO)?\<close>)
      apply (all \<open>(not_cost, (insert SXT, simp; fail))?\<close>)
      apply (all \<open>(insert SXT, simp add: res_of_def; fail)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, insert F2T, simp, linarith?)?\<close>)
      done
  next
    case False
    have F1T: "40 * (Phi_pointer (alpha mem) - Phi_pointer (advanced s (alpha mem))) + psiB (advanced s (alpha mem)) \<le> psiB (alpha mem)"
      using F1 by (simp add: A_def st_def)
    have BF: "bulldoze_step (fin_of finA) s (alpha mem) = (advanced s (alpha mem), if Ob then Blocked else Finished)"
      using False BX FX by (auto simp: A_def st_def)
    show ?thesis
      unfolding bull_step_prog_def SPEC_def eq_op_def sub_op_def
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF bull_edge_loop_spec]
          gwp_SPEC_final[OF settle_prog_spec] gwp_case_prod)
      apply (all \<open>(not_cost, rule L)?\<close>)
      using W s P[unfolded st_def] s1 False apply (all \<open>(not_cost, (simp add: outO; fail))?\<close>)
      apply (all \<open>(clarsimp simp: outO)?\<close>)
      apply (all \<open>(insert BF F1T, simp add: res_of_def; fail)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, insert F1T, simp, linarith?)?\<close>)
      done
  qed
qed

subsubsection \<open>One source and the Bulldoze Phase\<close>

lemma eq_op_spec: "eq_op a b \<le> SPEC (\<lambda>r. r = (a = b)) (\<lambda>_. each_operation 1)"
  unfolding SPEC_def arith_defs
  apply (spec_vcg rules: )
  apply (all \<open>(post simps: )?\<close>)
  done

lemma fin_sound_step: "step_post id s st st' r \<Longrightarrow> fin_sound fin st \<Longrightarrow> fin_sound fin st'"
  by (cases "r = Settled") (auto simp: step_post_def fin_sound_def unsettled'_def)

lemma bull_source_prog_spec:
  assumes W: "well_formed_memory mem" and I: "inv_rows (alpha mem)" and F: "fin_sound (fin_of finA) (alpha mem)"
    and s: "s < n" and L: "length finA = n"
  shows "bull_source_prog n finA s mem \<le> SPEC (\<lambda>(r, f). well_formed_memory r
        \<and> bulldoze_source bulldoze_step (fin_of finA) s (alpha mem) = (alpha r, f) \<and> psiB (alpha r) \<le> psiB (alpha mem))
     (\<lambda>(r, f). each_operation (163 * out_degree s + 80 + psiB (alpha mem) - psiB (alpha r)))"
proof -
  define fin where "fin = fin_of finA"
  define C where "C = (\<lambda>(S :: nat prr_state, r). r = Settled)"
  define G where "G = (\<lambda>(S, r :: bulldoze_result). bulldoze_step fin s S)"
  define Inv where "Inv = (\<lambda>(r, res). well_formed_memory r \<and> inv_rows (alpha r) \<and> fin_sound fin (alpha r) \<and> res \<le> (2::nat)
      \<and> while C G (alpha r, res_of res) = while C G (alpha mem, Settled) \<and> psiB (alpha r) \<le> psiB (alpha mem))"
  define E where "E = (\<lambda>(r, res). (if res = (0::nat) then 163 * out_degree s + 70 else 0) + psiB (alpha r))"
  have loop: "monadic_WHILEIT (\<lambda>_. True) bull_source_cond (bull_source_body n finA s) (mem, 0)
      \<le> SPEC (\<lambda>st. Inv st \<and> \<not> (case st of (r, res) \<Rightarrow> res = 0) \<and> E st \<le> E (mem, 0)) (\<lambda>st. each_operation (E (mem, 0) - E st + 1 + 2))"
  proof (rule while_each_operation[where I = Inv and E = E and B = "\<lambda>(r, res). res = 0" and cb = 1
        and cf = "\<lambda>(r, res) (r', res'). if res' = 0 then psiB (alpha r) - psiB (alpha r') - 10
           else 163 * out_degree s + 60 + psiB (alpha r) - psiB (alpha r')"])
    show "Inv (mem, 0)" using W I F by (simp add: Inv_def fin_def res_of_def)
  next
    fix st :: "nat list \<times> nat" assume "Inv st"
    show "bull_source_cond st \<le> SPEC (\<lambda>b. b = (case st of (r, res) \<Rightarrow> res = 0)) (\<lambda>_. each_operation 1)"
      by (cases st) (simp only: bull_source_cond_def prod.case, rule eq_op_spec)
  next
    fix st :: "nat list \<times> nat" assume IS: "Inv st" and B: "case st of (r, res) \<Rightarrow> res = 0"
    obtain r res where st: "st = (r, res)" by (cases st)
    have J: "well_formed_memory r" "inv_rows (alpha r)" "fin_sound fin (alpha r)" "res = 0"
      "while C G (alpha r, Settled) = while C G (alpha mem, Settled)" "psiB (alpha r) \<le> psiB (alpha mem)"
      using IS B by (auto simp: Inv_def st res_of_def)
    show "bull_source_body n finA s st \<le> SPEC (\<lambda>s'. Inv s' \<and> (case st of (r, res) \<Rightarrow> \<lambda>(r', res'). if res' = 0 then psiB (alpha r) - psiB (alpha r') - 10
           else 163 * out_degree s + 60 + psiB (alpha r) - psiB (alpha r')) s' + 1 + 2 + E s' \<le> E st)
       (\<lambda>s'. each_operation ((case st of (r, res) \<Rightarrow> \<lambda>(r', res'). if res' = 0 then psiB (alpha r) - psiB (alpha r') - 10
           else 163 * out_degree s + 60 + psiB (alpha r) - psiB (alpha r')) s'))"
      unfolding st bull_source_body_def prod.case
      apply (rule SPEC_conseq[OF bull_step_prog_spec[OF J(1,2) J(3)[unfolded fin_def] s L]])
      subgoal premises P for x
      proof -
        obtain r' res' where x: "x = (r', res')" by (cases x)
        have P': "well_formed_memory r'" "bulldoze_step fin s (alpha r) = (alpha r', res_of res')"
          "psiB (alpha r') + (if res' = 0 then 10 else 0) \<le> psiB (alpha r)" "res' \<le> 2"
          using P by (simp_all add: x fin_def)
        have SP: "inv_rows (alpha r') \<and> step_post id s (alpha r) (alpha r') (res_of res')"
          using step_specD(2)[OF bulldoze_step_spec J(2) _ s P'(2)] J(3) by simp
        have "while C G (alpha r, Settled) = while C G (G (alpha r, Settled))" by (subst while_unfold) (simp add: C_def)
        then have wh: "while C G (alpha r', res_of res') = while C G (alpha mem, Settled)"
          using J(5) P'(2) by (simp add: G_def)
        have "Inv (r', res')" using P' SP wh J(6) fin_sound_step[OF SP[THEN conjunct2] J(3)] by (simp add: Inv_def)
        moreover have "(if res' = 0 then psiB (alpha r) - psiB (alpha r') - 10 else 163 * out_degree s + 60 + psiB (alpha r) - psiB (alpha r'))
            + 1 + 2 + E (r', res') \<le> E (r, res)"
          using P'(3) J(4) by (auto simp: E_def)
        ultimately show ?thesis by (simp add: x)
      qed
      done
  qed
  have fin_res: "bulldoze_source bulldoze_step fin s (alpha mem) = (alpha r, res = 2)" if "Inv (r, res)" "res \<noteq> 0" for r res
  proof -
    have "while C G (alpha r, res_of res) = (alpha r, res_of res)" using that by (subst while_unfold) (simp add: C_def res_of_def)
    then have "while C G (alpha mem, Settled) = (alpha r, res_of res)" using that by (simp add: Inv_def)
    moreover have "(res_of res = Finished) = (res = 2)" using that by (auto simp: Inv_def res_of_def)
    ultimately show ?thesis by (simp add: bulldoze_source_def C_def G_def)
  qed
  show ?thesis
    unfolding bull_source_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_SPEC_final[OF eq_op_spec] gwp_case_prod)
    subgoal premises p for r mema ra rb
    proof -
      have J: "Inv (mema, ra)" "ra \<noteq> 0" using p by auto
      have le: "psiB (alpha mema) \<le> psiB (alpha mem)" using J(1) by (simp add: Inv_def)
      have "E (mem, 0) - E r + 1 + 2 + 1 \<le> 163 * out_degree s + 80 + psiB (alpha mem) - psiB (alpha mema)"
        using J le p by (simp add: E_def)
      then show ?thesis using p by (simp only: add_0_left each_operation_add prod.case) (rule Some_le_SomeI, rule each_operation_mono)
    qed
    subgoal premises p for r mema ra rb
    proof -
      have J: "Inv (mema, ra)" "ra \<noteq> 0" using p by auto
      have "bulldoze_source bulldoze_step (fin_of finA) s (alpha mem) = (alpha mema, ra = 2)"
        using fin_res[OF J] by (simp add: fin_def)
      then show ?thesis using p J(1) by (simp add: Inv_def)
    qed
    done
qed


lemma fin_of_set_flag: "s < length finA \<Longrightarrow> fin_of (finA[s := 1]) = (fin_of finA)(s := True)"
  by (auto simp: fin_of_def fun_eq_iff nth_list_update)

lemma bull_phase_body_spec:
  assumes W: "well_formed_memory mem" and I: "inv_bulldoze id inv_rows (alpha mem, fin_of finA)" and s: "s < n" and L: "length finA = n"
  shows "bull_phase_body n (s, mem, finA) \<le> SPEC (\<lambda>(s', r, fA). s' = Suc s \<and> well_formed_memory r \<and> length fA = n
        \<and> (alpha r, fin_of fA) = phase_step bulldoze_step s (alpha mem, fin_of finA) \<and> psiB (alpha r) \<le> psiB (alpha mem))
     (\<lambda>(s', r, fA). each_operation (163 * out_degree s + 100 + psiB (alpha mem) - psiB (alpha r)))"
proof -
  have IR: "inv_rows (alpha mem)" "fin_sound (fin_of finA) (alpha mem)" using I by (auto simp: inv_bulldoze_def)
  have sL: "s < length finA" using s L by simp
  have s1: "s + 1 < word_bound" using s n2_lt by simp
  have PS1: "finA ! s \<noteq> 0 \<Longrightarrow> phase_step bulldoze_step s (alpha mem, fin_of finA) = (alpha mem, fin_of finA)"
    by (simp add: phase_step_def fin_of_def)
  have PS2: "finA ! s = 0 \<Longrightarrow> phase_step bulldoze_step s (alpha mem, fin_of finA)
      = (case bulldoze_source bulldoze_step (fin_of finA) s (alpha mem) of (st', f) \<Rightarrow> (st', fin_of (if f then finA[s := Suc 0] else finA)))"
    using fin_of_set_flag[OF sL] by (auto simp: phase_step_def fin_of_def fun_eq_iff split: prod.splits)
  show ?thesis
    unfolding bull_phase_body_def SPEC_def eq_op_def
    apply (spec_vcg rules: nth_rule gwp_SPEC_final[OF bull_source_prog_spec] set_flag_rule gwp_SPEC_final[OF add_op_spec] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using W IR s sL s1 apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp)?\<close>)
    apply (all \<open>(rule L)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    apply (all \<open>(insert L, simp add: PS1 PS2; fail)?\<close>)
    done
qed

lemma bull_phase_prog_spec:
  assumes W: "well_formed_memory mem" and I: "inv_bulldoze id inv_rows (alpha mem, fin_of finA)" and L: "length finA = n"
  shows "bull_phase_prog n mem finA \<le> SPEC (\<lambda>(r, fA). well_formed_memory r \<and> length fA = n
        \<and> (alpha r, fin_of fA) = bulldoze_phase bulldoze_step (alpha mem, fin_of finA) \<and> psiB (alpha r) \<le> psiB (alpha mem))
     (\<lambda>(r, fA). each_operation (163 * m' + 110 * n + psiB (alpha mem) - psiB (alpha r) + 5))"
proof -
  define X0 where "X0 = (alpha mem, fin_of finA)"
  define Inv where "Inv = (\<lambda>(s, r, fA). well_formed_memory r \<and> length fA = n \<and> s \<le> n
      \<and> (alpha r, fin_of fA) = fold (phase_step bulldoze_step) [0..<s] X0 \<and> inv_bulldoze id inv_rows (alpha r, fin_of fA)
      \<and> psiB (alpha r) \<le> psiB (alpha mem))"
  define E where "E = (\<lambda>(s, r :: nat list, fA :: nat list). 163 * (m' - off ! s) + 110 * (n - s) + psiB (alpha r))"
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem, finA). less_op s n) (bull_phase_body n) (0, mem, finA)
      \<le> SPEC (\<lambda>st. Inv st \<and> \<not> (case st of (s, r, fA) \<Rightarrow> s < n) \<and> E st \<le> E (0, mem, finA)) (\<lambda>st. each_operation (E (0, mem, finA) - E st + 1 + 2))"
  proof (rule while_each_operation[where I = Inv and E = E and B = "\<lambda>(s, r, fA). s < n" and cb = 1
        and cf = "\<lambda>(s, r, fA) (s', r', fA'). 163 * out_degree s + 100 + psiB (alpha r) - psiB (alpha r')"])
    show "Inv (0, mem, finA)" using W I L by (simp add: Inv_def X0_def)
  next
    fix st :: "nat \<times> nat list \<times> nat list" assume "Inv st"
    show "(case st of (s, mem, finA) \<Rightarrow> less_op s n) \<le> SPEC (\<lambda>b. b = (case st of (s, r, fA) \<Rightarrow> s < n)) (\<lambda>_. each_operation 1)"
      by (cases st) (simp only: prod.case, rule less_op_spec)
  next
    fix st :: "nat \<times> nat list \<times> nat list" assume IS: "Inv st" and B: "case st of (s, r, fA) \<Rightarrow> s < n"
    obtain s r fA where st: "st = (s, r, fA)" by (metis prod.collapse)
    have J: "well_formed_memory r" "length fA = n" "s < n" "(alpha r, fin_of fA) = fold (phase_step bulldoze_step) [0..<s] X0"
      "inv_bulldoze id inv_rows (alpha r, fin_of fA)" "psiB (alpha r) \<le> psiB (alpha mem)"
      using IS B by (auto simp: Inv_def st)
    have deg: "out_degree s = off ! Suc s - off ! s" "off ! Suc s \<le> m'" "off ! s \<le> off ! Suc s"
      using out_degree_csr[OF J(3)] off_le_m[of "Suc s"] off_mono[OF J(3)] J(3) by simp_all
    show "bull_phase_body n st \<le> SPEC (\<lambda>s'. Inv s' \<and> (case st of (s, r, fA) \<Rightarrow> \<lambda>(s', r', fA'). 163 * out_degree s + 100
        + psiB (alpha r) - psiB (alpha r')) s' + 1 + 2 + E s' \<le> E st)
       (\<lambda>s'. each_operation ((case st of (s, r, fA) \<Rightarrow> \<lambda>(s', r', fA'). 163 * out_degree s + 100 + psiB (alpha r) - psiB (alpha r')) s'))"
      unfolding st
      apply (rule SPEC_conseq[OF bull_phase_body_spec[OF J(1) J(5) J(3) J(2)]])
      subgoal premises P for x
      proof -
        obtain s' r' fA' where x: "x = (s', r', fA')" by (metis prod.collapse)
        have P': "s' = Suc s" "well_formed_memory r'" "length fA' = n"
          "(alpha r', fin_of fA') = phase_step bulldoze_step s (alpha r, fin_of fA)" "psiB (alpha r') \<le> psiB (alpha r)"
          using P by (simp_all add: x)
        have inv': "inv_bulldoze id inv_rows (alpha r', fin_of fA')"
          using phase_step_correct(1)[OF bulldoze_step_spec J(5) J(3)] P'(4) by simp
        have "Inv (s', r', fA')" using P' J inv' by (simp add: Inv_def)
        moreover have "163 * out_degree s + 100 + psiB (alpha r) - psiB (alpha r') + 1 + 2 + E (s', r', fA') \<le> E (s, r, fA)"
          using P'(1,5) deg J(3) by (simp add: E_def)
        ultimately show ?thesis by (simp add: x)
      qed
      done
  qed
  show ?thesis
    unfolding bull_phase_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF loop] gwp_case_prod)
    subgoal premises p for st s b r fA
    proof -
      have J: "Inv (s, r, fA)" "\<not> s < n" using p by auto
      have le: "psiB (alpha r) \<le> psiB (alpha mem)" using J(1) by (simp add: Inv_def)
      have "E (0, mem, finA) - E st + 1 + 2 \<le> 163 * m' + 110 * n + psiB (alpha mem) - psiB (alpha r) + 5"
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


subsection \<open>Specifications of the Report-and-Run Phase\<close>

lemma unfinished_body_spec:
  assumes "s < length finA" "s + 1 < word_bound"
  shows "unfinished_body finA (s, b) \<le> SPEC (\<lambda>(s', b'). s' = Suc s \<and> b' = (b \<or> finA ! s = 0)) (\<lambda>_. each_operation 5)"
  unfolding unfinished_body_def SPEC_def arith_defs
  apply (spec_vcg rules: nth_rule)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: )?\<close>)
  done

lemma unfinished_loop_spec:
  assumes L: "length finA = n"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, b). less_op s n) (unfinished_body finA) (0, False)
    \<le> SPEC (\<lambda>(s, b). b = (\<exists>i<n. finA ! i = 0)) (\<lambda>_. each_operation (8 * n + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where I = "\<lambda>(s, b). s \<le> n \<and> b = (\<exists>i < s. finA ! i = 0)"
        and E = "\<lambda>(s, b). 8 * (n - s)" and B = "\<lambda>(s, b). s < n" and cb = 1 and cf = "\<lambda>_ _. 5"]])
  subgoal by simp
  subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
  subgoal premises p for st
  proof -
    obtain s b where st: "st = (s, b)" by (cases st)
    have sn: "s < n" "s < length finA" "s + 1 < word_bound" using p L n2_lt by (simp_all add: st)
    show ?thesis unfolding st
      by (rule SPEC_conseq[OF unfinished_body_spec[OF sn(2,3)]]) (use p sn in \<open>auto simp: st less_Suc_eq\<close>)
  qed
  subgoal for st by (cases st) (auto intro!: each_operation_mono)
  done

lemma unfinished_prog_spec:
  assumes L: "length finA = n"
  shows "unfinished_prog n finA \<le> SPEC (\<lambda>b. b = (\<exists>s<n. \<not> fin_of finA s)) (\<lambda>_. each_operation (8 * n + 5))"
  unfolding unfinished_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF unfinished_loop_spec[OF L]] gwp_case_prod)
  apply (all \<open>(clarsimp simp: fin_of_def)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  done

lemma min_len_body_spec:
  assumes W: "well_formed_memory mem" and s: "s < n" "s < length finA"
  shows "min_len_body mem finA (s, mu) \<le> SPEC (\<lambda>(s', mu'). s' = Suc s
      \<and> mu' = (if finA ! s = 0 \<and> length (settled_order (alpha mem) s) < mu then length (settled_order (alpha mem) s) else mu))
    (\<lambda>_. each_operation 20)"
proof -
  have s1: "s + 1 < word_bound" using s n2_lt by simp
  show ?thesis
    unfolding min_len_body_def SPEC_def arith_defs
    apply (spec_vcg rules: read_write_rules nth_rule)
    using W s s1 apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: )?\<close>)
    done
qed

definition min_len_upto :: "nat prr_state \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "min_len_upto st finA s = Min (insert (Suc n) {length (settled_order st v) | v. v < s \<and> finA ! v = 0})"

lemma min_len_upto_Suc:
  "min_len_upto st finA (Suc s) = (if finA ! s = 0 \<and> length (settled_order st s) < min_len_upto st finA s
     then length (settled_order st s) else min_len_upto st finA s)"
proof -
  define S where "S = {length (settled_order st v) | v. v < s \<and> finA ! v = 0}"
  define l where "l = length (settled_order st s)"
  have fin: "finite (insert (Suc n) S)" by (simp add: S_def)
  have T: "min_len_upto st finA s = Min (insert (Suc n) S)" by (simp add: min_len_upto_def S_def)
  show ?thesis
  proof (cases "finA ! s = 0")
    case True
    have "insert (Suc n) {length (settled_order st v) | v. v < Suc s \<and> finA ! v = 0} = insert l (insert (Suc n) S)"
      using True by (auto simp: S_def l_def less_Suc_eq)
    then have "min_len_upto st finA (Suc s) = min l (Min (insert (Suc n) S))"
      using Min_insert[OF fin] by (simp add: min_len_upto_def)
    then show ?thesis using True T by (auto simp: min_def l_def)
  next
    case False
    have "{length (settled_order st v) | v. v < Suc s \<and> finA ! v = 0} = S"
      using False by (auto simp: S_def less_Suc_eq)
    then show ?thesis using False T by (simp add: min_len_upto_def)
  qed
qed

lemma min_len_upto_eq:
  assumes U: "\<exists>s<n. \<not> fin_of finA s"
  shows "min_len_upto (alpha mem) finA n = min_len id (alpha mem, fin_of finA)"
proof -
  define S where "S = {length (settled_order (alpha mem) v) | v. v < n \<and> finA ! v = 0}"
  have fin: "finite S" by (simp add: S_def)
  have ne: "S \<noteq> {}" using U by (auto simp: fin_of_def S_def)
  have "Min S \<le> n" using Min_in[OF fin ne] L_len_le by (auto simp: S_def)
  moreover have "Min (insert (Suc n) S) = min (Suc n) (Min S)" by (rule Min_insert[OF fin ne])
  moreover have "min_len id (alpha mem, fin_of finA) = Min S" by (simp add: min_len_def S_def fin_of_def)
  ultimately show ?thesis by (simp add: min_len_upto_def S_def[symmetric])
qed

lemma min_len_loop_spec:
  assumes W: "well_formed_memory mem" and L: "length finA = n" and n1: "n1 = Suc n"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mu). less_op s n) (min_len_body mem finA) (0, n1)
    \<le> SPEC (\<lambda>(s, mu). mu = min_len_upto (alpha mem) finA n) (\<lambda>_. each_operation (23 * n + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where I = "\<lambda>(s, mu). s \<le> n \<and> mu = min_len_upto (alpha mem) finA s"
        and E = "\<lambda>(s, mu). 23 * (n - s)" and B = "\<lambda>(s, mu). s < n" and cb = 1 and cf = "\<lambda>_ _. 20"]])
  subgoal by (simp add: min_len_upto_def n1)
  subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
  subgoal premises p for st
  proof -
    obtain s mu where st: "st = (s, mu)" by (cases st)
    have sn: "s < n" "s < length finA" using p L by (simp_all add: st)
    show ?thesis unfolding st
      by (rule SPEC_conseq[OF min_len_body_spec[OF W sn]]) (use p sn in \<open>auto simp: st min_len_upto_Suc\<close>)
  qed
  subgoal for st by (cases st) (auto intro!: each_operation_mono)
  done

lemma min_len_prog_spec:
  assumes W: "well_formed_memory mem" and L: "length finA = n"
  shows "min_len_prog n mem finA \<le> SPEC (\<lambda>mu. mu = min_len_upto (alpha mem) finA n) (\<lambda>_. each_operation (23 * n + 10))"
proof -
  have n1: "n + 1 < word_bound" using n2_lt by simp
  show ?thesis
    unfolding min_len_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF min_len_loop_spec] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using n1 W apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
qed

lemma is_active_spec:
  assumes W: "well_formed_memory mem" and s: "s < n" "s < length finA"
  shows "is_active mem finA mu s \<le> SPEC (\<lambda>r. r = (finA ! s = 0 \<and> length (settled_order (alpha mem) s) = mu)) (\<lambda>_. each_operation 15)"
  unfolding is_active_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules nth_rule)
  using W s apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: )?\<close>)
  done


subsubsection \<open>Initial Report restricted to \<open>A\<close>\<close>

lemma initial_report_on_frame[simp]:
  "settled_order (initial_report_on A j st) = settled_order st" "settled (initial_report_on A j st) = settled st"
  by (auto simp: initial_report_on_def initial_report_edge_def Let_def offer_def split: option.splits)

lemma fold_initial_report_on_frame:
  "settled_order (fold (initial_report_on A) l st) = settled_order st" "settled (fold (initial_report_on A) l st) = settled st"
  by (induction l arbitrary: st) simp_all

lemma ireport_on_body_spec:
  assumes W: "well_formed_memory mem" and x: "x < n" and j: "off ! x \<le> j" "j < m'" and L: "length finA = n"
    and IR: "inv_report_on A j (alpha mem)"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
  shows "ireport_on_body n finA mu (x, j, mem) \<le> SPEC (\<lambda>(x', j', r). well_formed_memory r \<and>
        (if j < off ! Suc x \<and> A x then x' = x \<and> j' = Suc j \<and> alpha r = initial_report_on A j (alpha mem)
         else if j < off ! Suc x then x' = Suc x \<and> j' = off ! Suc x \<and> r = mem
         else x' = Suc x \<and> j' = j \<and> r = mem))
     (\<lambda>(x', j', r). each_operation (if j < off ! Suc x \<and> A x then 40 * (edge_pointer (alpha r) j - edge_pointer (alpha mem) j) + 440 else if j < off ! Suc x then 40 else 15))"
proof -
  note D = inv_report_on_D[OF IR]
  have ptr: "j < off ! Suc x \<Longrightarrow> edge_pointer (alpha mem) j \<le> length (settled_order (alpha mem) (dst ! j))"
    using D(6) j(2) es'_nth[OF j(2)] by (auto simp: inv_edge_pointer_def)
  have Dx: "\<And>t. t < n \<Longrightarrow> distance (alpha mem) x t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) x t)) + 1 < word_bound"
    using D_ok(2)[OF D(1)[OF x] D(3)[OF x] x] by fastforce
  have src: "j < off ! Suc x \<Longrightarrow> fst (es' ! j) = x" using edge_in_out[OF x j(1)] by simp
  have IRA: "j < off ! Suc x \<Longrightarrow> initial_report_on A j (alpha mem) = (if A x then initial_report_edge j (alpha mem) else alpha mem)"
    using src by (simp add: initial_report_on_def)
  have xL: "x < length finA" using x L by simp
  have x1: "x + 1 < word_bound" "j + 1 < word_bound" using x n2_lt j(2) m_lt by simp_all
  show ?thesis
  proof (cases "j < off ! Suc x")
    case True
    show ?thesis
      unfolding ireport_on_body_def SPEC_def less_op_def eq_op_def sub_op_def
      apply (simp only: True simp_thms if_True)
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec]
          gwp_SPEC_final[OF initial_report_edge_prog_spec])
      using W x j ptr Dx xL x1 True apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
      apply (all \<open>(clarsimp simp: nth_plus1)?\<close>)
      apply (all \<open>(auto simp: IRA[OF True] AA[OF x]; fail)?\<close>)
      apply (all \<open>(intro conjI impI)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
      apply (all \<open>(simp add: AA[OF x]; fail)?\<close>)
      done
  next
    case False
    show ?thesis
      unfolding ireport_on_body_def SPEC_def less_op_def eq_op_def sub_op_def
      apply (simp only: False simp_thms if_False)
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec]
          gwp_SPEC_final[OF initial_report_edge_prog_spec])
      using W x j ptr Dx xL x1 False apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
      apply (all \<open>(clarsimp simp: nth_plus1)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
      done
  qed
qed


lemma psiB_ireport_on:
  assumes I: "inv_report_on A j st" and j: "j < m'"
  shows "psiB (initial_report_on A j st) + 50 * (edge_pointer (initial_report_on A j st) j - edge_pointer st j) \<le> psiB st + 100"
proof (cases "A (fst (es' ! j))")
  case True
  note PH = initial_report_on_Phi[OF I j[unfolded m_eq[symmetric]]]
  have eq: "initial_report_on A j st = initial_report_edge j st" using True by (simp add: initial_report_on_def)
  show ?thesis unfolding eq psiB_def psi_def using PH by linarith
next
  case False then show ?thesis by (simp add: initial_report_on_def)
qed

lemma fold_id_on: "(\<And>e st. e \<in> set l \<Longrightarrow> f e st = st) \<Longrightarrow> fold f l st = st"
  by (induction l arbitrary: st) auto

lemma inv_report_on_skip:
  assumes I: "inv_report_on A j st" and k: "j \<le> k" "k \<le> m'"
    and F: "\<And>e. j \<le> e \<Longrightarrow> e < k \<Longrightarrow> initial_report_on A e st = st"
  shows "inv_report_on A k st"
  using k F
proof (induction k)
  case 0 then show ?case using I by simp
next
  case (Suc k)
  show ?case
  proof (cases "j = Suc k")
    case True then show ?thesis using I by simp
  next
    case False
    have IH: "inv_report_on A k st" by (rule Suc.IH) (use Suc.prems False in auto)
    have "inv_report_on A (Suc k) (initial_report_on A k st)" by (rule initial_report_on_inv[OF IH]) (use Suc.prems in simp)
    then show ?thesis using Suc.prems(3)[of k] False Suc.prems(1) by simp
  qed
qed

text \<open>The Report skips the row of an inactive source.\<close>
lemma initial_report_on_row:
  assumes x: "x < n" and nA: "\<not> A x" and e: "off ! x \<le> e" "e < off ! Suc x"
  shows "initial_report_on A e st = st"
proof -
  have "fst (es' ! e) = x" using edge_in_out[OF x e] by simp
  then show ?thesis using nA by (simp add: initial_report_on_def)
qed

lemma ireport_on_loop_spec:
  assumes W: "well_formed_memory mem" and IR: "inv_report_on A 0 (alpha mem)" and L: "length finA = n" and mm: "mm = m'"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, mem). less_op j mm) (ireport_on_body n finA mu) (0, 0, mem)
    \<le> SPEC (\<lambda>(x, j, r). well_formed_memory r \<and> alpha r = fold (initial_report_on A) [0..<m'] (alpha mem)
         \<and> psiB (alpha r) \<le> psiB (alpha mem) + 640 * m' + 30 * n)
       (\<lambda>(x, j, r). each_operation (640 * m' + 30 * n + psiB (alpha mem) - psiB (alpha r) + 3))"
proof -
  have m0: "0 < m' \<Longrightarrow> 0 < n" using off_n off_0 by (cases n) auto
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(x, j, r). well_formed_memory r \<and> x \<le> n \<and> (j < m' \<longrightarrow> x < n) \<and> off ! x \<le> j \<and> j \<le> m'
                \<and> alpha r = fold (initial_report_on A) [0..<j] (alpha mem) \<and> inv_report_on A j (alpha r)"
          and E = "\<lambda>(x, j, r). 640 * (m' - j) + 30 * (n - x) + psiB (alpha r)"
          and B = "\<lambda>(x, j, r). j < m'" and cb = 1
          and cf = "\<lambda>(x, j, r) (x', j', r'). if j < off ! Suc x \<and> A x then 40 * (edge_pointer (alpha r') j - edge_pointer (alpha r) j) + 440 else if j < off ! Suc x then 40 else 15"]])
    subgoal using W IR m0 off_0 by simp
    subgoal for st by (cases st) (simp only: prod.case mm, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain x j r where st: "st = (x, j, r)" by (metis prod.collapse)
      have I: "well_formed_memory r" "x < n" "off ! x \<le> j" "j < m'" "alpha r = fold (initial_report_on A) [0..<j] (alpha mem)"
        "inv_report_on A j (alpha r)"
        using p st by auto
      have adv: "off ! Suc x \<le> j \<Longrightarrow> Suc x < n" using I(2,4) off_n by (cases "Suc x = n") auto
      have AAr: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha r) v) = mu)"
        using AA I(5) by (simp add: fold_initial_report_on_frame)
      have inv: "inv_report_on A (Suc j) (initial_report_on A j (alpha r))"
        by (rule initial_report_on_inv[OF I(6)]) (use I(4) in simp)
      note ps = psiB_ireport_on[OF I(6) I(4)]
      have upt: "fold (initial_report_on A) [0..<Suc j] (alpha mem) = initial_report_on A j (alpha r)" using I(5) by simp
      have hm: "off ! Suc x \<le> m'" using off_le_m[of "Suc x"] I(2) by simp
      have nx: "off ! Suc x < m' \<Longrightarrow> Suc x < n" using off_n I(2) by (cases "Suc x = n") auto
      have row: "\<And>e st. \<not> A x \<Longrightarrow> j \<le> e \<Longrightarrow> e < off ! Suc x \<Longrightarrow> initial_report_on A e st = st"
        by (rule initial_report_on_row[where A = A, OF I(2)]) (use I(3) in auto)
      have F: "fold (initial_report_on A) [0..<off ! Suc x] (alpha mem) = alpha r" if "j < off ! Suc x" "\<not> A x"
      proof -
        have "[0..<off ! Suc x] = [0..<j] @ [j..<off ! Suc x]" using that(1) upt_add_eq_append[of 0 j "off ! Suc x - j"] by simp
        then show ?thesis using I(5) fold_id_on[of "[j..<off ! Suc x]" "initial_report_on A"] row that(2) by simp
      qed
      have IV: "inv_report_on A (off ! Suc x) (alpha r)" if "j < off ! Suc x" "\<not> A x"
        by (rule inv_report_on_skip[OF I(6)]) (use that hm row in auto)
      have ar: "40 + 1 + 2 + (640 * (m' - off ! Suc x) + 30 * (n - Suc x) + psiB (alpha r))
          \<le> 640 * (m' - j) + 30 * (n - x) + psiB (alpha r)" if "j < off ! Suc x"
        using that hm I(2) by linarith
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF ireport_on_body_spec[OF I(1-4) L I(6) AAr]])
        using I adv inv ps upt hm nx F IV ar by (auto split: prod.splits if_splits)
    qed
    subgoal by (auto split: prod.splits intro!: each_operation_mono)
    done
qed

lemma fold_offer_frame:
  "settled_order (fold (\<lambda>s. offer s t) ss st) = settled_order st" "distance (fold (\<lambda>s. offer s t) ss st) = distance st"
  "settled (fold (\<lambda>s. offer s t) ss st) = settled st"
  "sources_via (fold (\<lambda>s. offer s t) ss st) = sources_via st" "parent (fold (\<lambda>s. offer s t) ss st) = parent st"
  by (induction ss arbitrary: st) (simp_all add: offer_def split: option.splits)

subsubsection \<open>Additional Report restricted to \<open>A\<close>\<close>

lemma scan_on_body_spec:
  assumes W: "well_formed_memory mem" and xut: "x < n" "u < n" "t < n" and C: "sources_via (alpha mem) x u = ys1 @ s # ys2"
    and c: "c = Suc s" and k: "k < n" and L: "length finA = n"
    and D: "distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
  shows "scan_on_body n finA mu x u t (k, c, mem) \<le> SPEC (\<lambda>(k', c', r). k' = Suc k \<and> c' = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)
      \<and> well_formed_memory r \<and> alpha r = (if A s then offer s t (alpha mem) else alpha mem)) (\<lambda>_. each_operation 285)"
proof -
  have s: "s < n" using C_range[OF W xut(1,2)] C by auto
  have sL: "s < length finA" using s L by simp
  have C': "sources_via (offer s t (alpha mem)) x u = ys1 @ s # ys2" using C fold_offer_frame(3)[of t "[s]"] by simp
  show ?thesis
    unfolding scan_on_body_def SPEC_def arith_defs
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF is_active_spec] gwp_SPEC_final[OF offer_prog_spec]
        gwp_SPEC_final[OF read_sources_via_next_spec[where u = u and ?ys1.0 = ys1 and ?ys2.0 = ys2]])
    using W xut s sL k n2_lt C C' D c apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp)?\<close>)
    apply (all \<open>(auto simp: AA[OF s]; fail)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
qed

lemma scan_on_loop_spec:
  assumes W: "well_formed_memory mem" and xut: "x < n" "u < n" "t < n"
    and c: "c = (case sources_via (alpha mem) x u of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" and L: "length finA = n"
    and D: "\<And>s. s < n \<Longrightarrow> distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, mem). less_op 0 c) (scan_on_body n finA mu x u t) (0, c, mem)
    \<le> SPEC (\<lambda>(k, c, r). well_formed_memory r \<and> alpha r = fold (\<lambda>s. offer s t) (filter A (sources_via (alpha mem) x u)) (alpha mem))
        (\<lambda>_. each_operation (290 * length (sources_via (alpha mem) x u) + 3))"
proof -
  define C where "C = sources_via (alpha mem) x u"
  have Cn: "length C \<le> n" using C_len_le[OF W xut(1,2)] by (simp add: C_def)
  have Cr: "set C \<subseteq> {..<n}" using C_range[OF W xut(1,2)] by (simp add: C_def)
  define enc :: "nat list \<Rightarrow> nat" where "enc xs = (case xs of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" for xs
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(k, c, r). well_formed_memory r \<and> k \<le> length C \<and> c = enc (drop k C) \<and> alpha r = fold (\<lambda>s. offer s t) (filter A (take k C)) (alpha mem)"
          and E = "\<lambda>(k, c, r). 290 * (length C - k)" and B = "\<lambda>(k, c, r). 0 < c" and cb = 1 and cf = "\<lambda>_ _. 285"]])
    subgoal using W c by (simp add: C_def enc_def)
    subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain k c r where st: "st = (k, c, r)" by (metis prod.collapse)
      have I: "well_formed_memory r" "k \<le> length C" "c = enc (drop k C)" "alpha r = fold (\<lambda>s. offer s t) (filter A (take k C)) (alpha mem)" "0 < c"
        using p st by auto
      have kC: "k < length C"
      proof (rule ccontr)
        assume "\<not> k < length C"
        then have "drop k C = []" by simp
        then show False using I(3,5) by (simp add: enc_def)
      qed
      have dr: "drop k C = C ! k # drop (Suc k) C" using kC by (simp add: Cons_nth_drop_Suc)
      have spl: "sources_via (alpha r) x u = take k C @ C ! k # drop (Suc k) C"
        using I(4) dr fold_offer_frame(3) by (simp add: C_def) (metis append_take_drop_id)
      have ck: "c = Suc (C ! k)" using I(3) dr by (simp add: enc_def)
      have sn: "C ! k < n" using Cr kC nth_mem by blast
      have kn: "k < n" using kC Cn by simp
      have Dr: "distance (alpha r) = distance (alpha mem)" using I(4) fold_offer_frame(2) by simp
      have AAr: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha r) v) = mu)"
        using AA I(4) fold_offer_frame(1) by simp
      have tk: "take (Suc k) C = take k C @ [C ! k]" using kC by (simp add: take_Suc_conv_app_nth)
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF scan_on_body_spec[OF I(1) xut spl ck kn L _ AAr]])
        using Dr D sn I kC tk by (auto simp: enc_def split: prod.splits)
    qed
    subgoal by (auto simp: enc_def C_def split: prod.splits list.splits intro!: each_operation_mono)
    done
qed


lemma additional_report_step_on_frame[simp]:
  "settled_order (additional_report_step_on A st) = settled_order st" "settled (additional_report_step_on A st) = settled st"
  by (simp_all add: additional_report_step_on_def Let_def fold_offer_frame)

lemma areport_on_step_spec:
  assumes W: "well_formed_memory mem" and IR: "inv_report_on A m' (alpha mem)" and Q: "queue (alpha mem) \<noteq> []"
    and L: "length finA = n" and AA: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
  shows "areport_on_step_prog n finA mu mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = additional_report_step_on A (alpha mem))
     (\<lambda>_. each_operation (290 * length (sources_via (alpha mem) (parent (alpha mem) (hd (queue (alpha mem))) (hd (stack (alpha mem) (hd (queue (alpha mem))))))
        (hd (queue (alpha mem)))) + 80))"
proof -
  define u where "u = hd (queue (alpha mem))"
  note D = inv_report_on_D[OF IR]
  have u: "u < n" "stack (alpha mem) u \<noteq> []" using D(8) Q by (auto simp: inv_queue_def u_def)
  have t: "hd (stack (alpha mem) u) < n" using Htop_lt[OF W u(2)] .
  have x: "parent (alpha mem) u (hd (stack (alpha mem) u)) < n" using alpha_parent_lt[OF W u(1) t] .
  have Ds: "\<And>s t. s < n \<Longrightarrow> distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
    using D_ok(2)[OF D(1) D(3)] by fastforce
  show ?thesis
    unfolding areport_on_step_prog_def SPEC_def
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF queue_pop_a] gwp_SPEC_final[OF scan_on_loop_spec[where A = A]] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using W Q u t x Ds AA apply (all \<open>(not_cost, (simp add: u_def[symmetric]; fail))?\<close>)
    apply (all \<open>(post' simps: u_def[symmetric] additional_report_step_on_def Let_def)?\<close>)
    done
qed

lemma pop_all_on_spec:
  assumes W: "well_formed_memory mem" and IR: "inv_report_on A m' (alpha mem)" and L: "length finA = n"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
  shows "pop_all_on_prog n finA mu mem \<le> SPEC (\<lambda>r. well_formed_memory r
       \<and> alpha r = while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) (alpha mem) \<and> psiB (alpha r) \<le> psiB (alpha mem))
     (\<lambda>r. each_operation (psiB (alpha mem) - psiB (alpha r) + 14))"
  unfolding pop_all_on_prog_def
  apply (rule SPEC_conseq[OF while_each_operation[where I = "\<lambda>r. well_formed_memory r \<and> inv_report_on A m' (alpha r)
        \<and> settled_order (alpha r) = settled_order (alpha mem)
        \<and> while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) (alpha r) = while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) (alpha mem)"
        and E = "\<lambda>r. psiB (alpha r)" and B = "\<lambda>r. queue (alpha r) \<noteq> []" and cb = 12
        and cf = "\<lambda>r _. 290 * length (sources_via (alpha r) (parent (alpha r) (hd (queue (alpha r))) (hd (stack (alpha r) (hd (queue (alpha r))))))
           (hd (queue (alpha r)))) + 80"]])
  subgoal using W IR by simp
  subgoal for r by (simp add: queue_nonempty_spec)
  subgoal premises p for r
  proof -
    have I: "well_formed_memory r" "inv_report_on A m' (alpha r)" "settled_order (alpha r) = settled_order (alpha mem)"
      "queue (alpha r) \<noteq> []" using p by auto
    have AAr: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha r) v) = mu)" using AA I(3) by simp
    note PH = additional_report_step_on_Phi[OF I(2)[unfolded m_eq[symmetric]] I(4)]
    have pb: "Phi_bull (additional_report_step_on A (alpha r)) = Phi_bull (alpha r)" by (rule Phi_bull_same) simp
    have ps: "psiB (additional_report_step_on A (alpha r)) + 300 * length (sources_via (alpha r) (parent (alpha r) (hd (queue (alpha r)))
        (hd (stack (alpha r) (hd (queue (alpha r)))))) (hd (queue (alpha r)))) + 400 \<le> psiB (alpha r)"
      using PH pb unfolding psiB_def psi_def by linarith
    have inv: "inv_report_on A m' (additional_report_step_on A (alpha r))"
      using additional_report_step_on_inv[OF I(2)[unfolded m_eq[symmetric]] I(4)] by simp
    have wh: "while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) (additional_report_step_on A (alpha r))
        = while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) (alpha r)"
      using I(4) by (subst (2) while_unfold) simp
    show ?thesis
      apply (rule SPEC_conseq[OF areport_on_step_spec[OF I(1,2,4) L AAr]])
      using p inv ps wh by auto
  qed
  subgoal premises p for r
  proof -
    have "while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) (alpha r) = alpha r" using p by (subst while_unfold) simp
    then show ?thesis using p by (auto intro!: each_operation_mono)
  qed
  done


subsubsection \<open>Run restricted to \<open>A\<close>\<close>

lemma run_on_body_spec:
  assumes I0: "inv_bulldoze id inv_rows (st0, fin0)" and mu: "mu = min_len id (st0, fin0)"
  defines "A \<equiv> active id (st0, fin0)"
  defines "st' \<equiv> report_on A st0"
  assumes W: "well_formed_memory mem" and i: "i < n" and L: "length fA = n"
    and J: "run_inv A st0 st' fin0 i (alpha mem, fin_of fA)"
  shows "run_on_body n mu (i, mem, fA) \<le> SPEC (\<lambda>(i', r, fA'). i' = Suc i \<and> well_formed_memory r \<and> length fA' = n
        \<and> (alpha r, fin_of fA') = run_active A i (alpha mem, fin_of fA) \<and> psiB (alpha r) \<le> psiB (alpha mem))
     (\<lambda>(i', r, fA'). each_operation (50 + psiB (alpha mem) - psiB (alpha r)))"
proof -
  note SU = report_run_setup[OF I0, folded A_def, folded st'_def]
  have J1: "inv_rows (alpha mem)" "same_row st' (alpha mem) i" "fin_of fA i = fin0 i"
    using J by (auto simp: run_inv_def)
  have so: "settled_order (alpha mem) i = settled_order st0 i" "settled (alpha mem) i = settled st' i" "stack (alpha mem) i = stack st' i"
    using J1(2) SU(4) by (auto simp: same_row_def)
  have Ai: "(fA ! i = 0 \<and> length (settled_order (alpha mem) i) = mu) = A i"
    using J1(3) so(1) i by (auto simp: A_def active_def mu fin_of_def)
  have iL: "i < length fA" "i + 1 < word_bound" using i L n2_lt by simp_all
  have tg: "next_target (alpha mem) i = next_target st' i" "unsettled (alpha mem) i = unsettled st' i"
    using so(2) by (simp_all add: next_target'_def unsettled'_def)
  have QA: "queue (alpha mem) = []" using J1(1) by (simp add: inv_rows_def)
  show ?thesis
  proof (cases "A i")
    case False
    have PA: "run_active A i (alpha mem, fin_of fA) = (alpha mem, fin_of fA)" using False by (simp add: run_active_def)
    show ?thesis
      unfolding run_on_body_def SPEC_def
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec] set_flag_rule
          gwp_SPEC_final[OF settle_prog_spec] gwp_case_prod)
      using W i iL L False Ai PA apply (all \<open>(not_cost, (simp; fail))?\<close>)
      apply (all \<open>(clarsimp)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
      done
  next
    case True
    show ?thesis
    proof (cases "stack (alpha mem) i = []")
      case True': True
      have PE: "run_active A i (alpha mem, fin_of fA) = (alpha mem, fin_of (fA[i := Suc 0]))"
        using True True' fin_of_set_flag[OF iL(1)] by (simp add: run_active_def)
      show ?thesis
        unfolding run_on_body_def SPEC_def
        apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec] set_flag_rule
            gwp_SPEC_final[OF settle_prog_spec] gwp_case_prod)
        using W i iL L True True' Ai PE apply (all \<open>(not_cost, (simp; fail))?\<close>)
        apply (all \<open>(clarsimp)?\<close>)
        apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
        done
    next
      case False
      define x where "x = hd (stack (alpha mem) i)"
      have ne: "unsettled (alpha mem) i \<noteq> {}" using SU(8)[OF True] False so(3) tg(2) by auto
      have xt: "x = next_target (alpha mem) i" using SU(7)[OF True] ne tg so(3) by (simp add: x_def)
      note SP = settle_pre_rows[OF J1(1) i ne, folded xt]
      have PS: "run_active A i (alpha mem, fin_of fA) = (settle i x (alpha mem), fin_of fA)"
        using True False by (simp add: run_active_def x_def)
      have "psi (settle i x (alpha mem)) + 300 * out_degree x + 100 * (length (stack (alpha mem) i) - length (stack (settle i x (alpha mem)) i)) + 700
          \<le> psi (alpha mem)" by (rule psi_settle[OF i SP(1,2) QA])
      moreover have "Phi_bull (settle i x (alpha mem)) + out_degree i = Phi_bull (alpha mem)" by (rule Phi_bull_settle[OF i SP(3)])
      ultimately have cost: "psiB (settle i x (alpha mem)) + 180 * out_degree x + 100 * (length (stack (alpha mem) i)
          - length (stack (settle i x (alpha mem)) i)) + 200 \<le> psiB (alpha mem)"
        unfolding psiB_def by linarith
      show ?thesis
        unfolding run_on_body_def SPEC_def
        apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF is_active_spec] set_flag_rule
            gwp_SPEC_final[OF settle_prog_spec] gwp_case_prod)
        using W i iL L True False Ai PS SP x_def apply (all \<open>(not_cost, (simp add: x_def[symmetric]; fail))?\<close>)
        apply (all \<open>(clarsimp simp: x_def[symmetric])?\<close>)
        apply (all \<open>(insert cost, simp add: PS; fail)?\<close>)
        apply (all \<open>(rule each_operation_leI, uc_le, insert cost, simp, linarith?)?\<close>)
        done
    qed
  qed
qed


lemma run_on_loop_spec:
  assumes I0: "inv_bulldoze id inv_rows (st0, fin0)" and mu: "mu = min_len id (st0, fin0)"
  defines "A \<equiv> active id (st0, fin0)"
  defines "st' \<equiv> report_on A st0"
  assumes W: "well_formed_memory mem" and S: "alpha mem = st'" and L: "length fA = n" and F: "fin_of fA = fin0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem, finA). less_op i n) (run_on_body n mu) (0, mem, fA)
    \<le> SPEC (\<lambda>(i, r, fA'). well_formed_memory r \<and> length fA' = n \<and> (alpha r, fin_of fA') = fold (run_active A) [0..<n] (st', fin0)
        \<and> psiB (alpha r) \<le> psiB st') (\<lambda>(i, r, fA'). each_operation (53 * n + psiB st' - psiB (alpha r) + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(i, r, fA'). well_formed_memory r \<and> length fA' = n \<and> i \<le> n \<and> (alpha r, fin_of fA') = fold (run_active A) [0..<i] (st', fin0)
          \<and> run_inv A st0 st' fin0 i (alpha r, fin_of fA') \<and> psiB (alpha r) \<le> psiB st'"
        and E = "\<lambda>(i, r, fA'). 53 * (n - i) + psiB (alpha r)" and B = "\<lambda>(i, r, fA'). i < n" and cb = 1
        and cf = "\<lambda>(i, r, fA') (i', r', fA''). 50 + psiB (alpha r) - psiB (alpha r')"]])
  subgoal using W S L F run_inv_0[OF I0] by (simp add: A_def st'_def)
  subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
  subgoal premises p for st
  proof -
    obtain i r fA' where st: "st = (i, r, fA')" by (metis prod.collapse)
    have J: "well_formed_memory r" "length fA' = n" "i < n" "(alpha r, fin_of fA') = fold (run_active A) [0..<i] (st', fin0)"
      "run_inv A st0 st' fin0 i (alpha r, fin_of fA')" "psiB (alpha r) \<le> psiB st'"
      using p st by auto
    have J': "run_inv A st0 st' fin0 (Suc i) (run_active A i (alpha r, fin_of fA'))"
      using run_inv_step[OF I0, of i "(alpha r, fin_of fA')"] J(3,5) by (simp add: A_def st'_def)
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF run_on_body_spec[OF I0 mu J(1) J(3) J(2), folded A_def, folded st'_def, OF J(5)]])
      using J J' mult_diff_Suc[OF J(3), of 53] by (auto split: prod.splits)
  qed
  subgoal using S by (auto split: prod.splits intro!: each_operation_mono)
  done

lemma run_on_prog_spec:
  assumes I0: "inv_bulldoze id inv_rows (st0, fin0)" and mu: "mu = min_len id (st0, fin0)"
    and W: "well_formed_memory mem" and S: "alpha mem = report_on (active id (st0, fin0)) st0" and L: "length fA = n" and F: "fin_of fA = fin0"
  shows "run_on_prog n mu mem fA \<le> SPEC (\<lambda>(r, fA'). well_formed_memory r \<and> length fA' = n
        \<and> (alpha r, fin_of fA') = report_run_phase (st0, fin0) \<and> psiB (alpha r) \<le> psiB (alpha mem))
     (\<lambda>(r, fA'). each_operation (53 * n + psiB (alpha mem) - psiB (alpha r) + 5))"
  unfolding run_on_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF run_on_loop_spec[OF I0 mu W S L F]] gwp_case_prod)
  apply (all \<open>(clarsimp simp: report_run_phase_def S)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  done

lemma ireport_on_prog_spec:
  assumes W: "well_formed_memory mem" and IR: "inv_report_on A 0 (alpha mem)" and L: "length finA = n" and mm: "mm = m'"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
  shows "ireport_on_prog n mm finA mu mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = fold (initial_report_on A) [0..<m'] (alpha mem)
         \<and> psiB (alpha r) \<le> psiB (alpha mem) + 640 * m' + 30 * n)
       (\<lambda>r. each_operation (640 * m' + 30 * n + psiB (alpha mem) - psiB (alpha r) + 5))"
  unfolding ireport_on_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF ireport_on_loop_spec[OF W IR L mm AA]] gwp_case_prod)
  apply (all \<open>(clarsimp)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  done


subsubsection \<open>The Report-and-Run Phase\<close>

lemma bull_rr_prog_spec:
  assumes W: "well_formed_memory mem" and I: "inv_bulldoze id inv_rows (alpha mem, fin_of finA)"
    and U: "\<exists>s<n. \<not> fin_of finA s" and L: "length finA = n"
  shows "bull_rr_prog n mem finA \<le> SPEC (\<lambda>(r, fA). well_formed_memory r \<and> length fA = n
        \<and> (alpha r, fin_of fA) = report_run_phase (alpha mem, fin_of finA) \<and> psiB (alpha r) \<le> psiB (alpha mem) + 640 * m' + 110 * n + 50)
     (\<lambda>(r, fA). each_operation (640 * m' + 110 * n + 50 + psiB (alpha mem) - psiB (alpha r)))"
proof -
  define A where "A = active id (alpha mem, fin_of finA)"
  define mu where "mu = min_len_upto (alpha mem) finA n"
  have mu': "mu = min_len id (alpha mem, fin_of finA)" using min_len_upto_eq[OF U] by (simp add: mu_def)
  note SU = report_run_setup[OF I, folded A_def]
  have AA0: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu)"
    by (auto simp: A_def active_def mu' fin_of_def)
  define st1 where "st1 = fold (initial_report_on A) [0..<m'] (alpha mem)"
  have IR1: "inv_report_on A m' st1" using fold_initial_report_on_inv[OF SU(1)] by (simp add: st1_def)
  have AA1: "\<And>v. v < n \<Longrightarrow> A v = (finA ! v = 0 \<and> length (settled_order st1 v) = mu)"
    using AA0 by (simp add: st1_def fold_initial_report_on_frame)
  have RO: "while (\<lambda>st. queue st \<noteq> []) (additional_report_step_on A) st1 = report_on A (alpha mem)"
    by (simp add: report_on_def st1_def)
  have mm: "off ! n = m'" by (rule off_n)
  show ?thesis
    unfolding bull_rr_prog_def SPEC_def
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF min_len_prog_spec]
        gwp_SPEC_final[OF ireport_on_prog_spec[where A = A]] gwp_SPEC_final[OF pop_all_on_spec[where A = A]]
        gwp_SPEC_final[OF run_on_prog_spec[OF I]] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using W SU(1) AA0 mm mu' apply (all \<open>(not_cost, (simp add: mu_def[symmetric]; fail))?\<close>)
    apply (all \<open>(not_cost, (simp add: st1_def[symmetric] IR1 AA1 RO A_def[symmetric] mu_def[symmetric]; fail))?\<close>)
    apply (all \<open>(clarsimp simp: st1_def[symmetric] RO A_def[symmetric] mu_def[symmetric])?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp, linarith?)?\<close>)
    apply (all \<open>(linarith)?\<close>)
    done
qed


subsection \<open>The rounds\<close>

lemma bull_rounds_body_spec:
  assumes W: "well_formed_memory mem" and I: "inv_bulldoze id inv_rows (alpha mem, fin_of fA)"
    and U: "\<exists>s<n. \<not> fin_of fA s" and L: "length fA = n"
  shows "bull_rounds_body n (go, mem, fA) \<le> SPEC (\<lambda>(go', r, fA'). well_formed_memory r \<and> length fA' = n
        \<and> (alpha r, fin_of fA') = bulldoze_round bulldoze_step report_run_phase (alpha mem, fin_of fA)
        \<and> go' = (\<exists>s<n. \<not> fin_of fA' s) \<and> psiB (alpha r) \<le> psiB (alpha mem) + 803 * m' + 236 * n + 75)
     (\<lambda>(go', r, fA'). each_operation (803 * m' + 236 * n + 75 + psiB (alpha mem) - psiB (alpha r)))"
proof -
  define Y where "Y = bulldoze_phase bulldoze_step (alpha mem, fin_of fA)"
  have IY: "inv_bulldoze id inv_rows Y" using bulldoze_phase_correct(1)[OF bulldoze_step_spec I] by (simp add: Y_def)
  have R1: "\<forall>s<n. snd Y s \<Longrightarrow> bulldoze_round bulldoze_step report_run_phase (alpha mem, fin_of fA) = Y"
    by (simp add: bulldoze_round_def Y_def)
  have R2: "\<not> (\<forall>s<n. snd Y s) \<Longrightarrow> bulldoze_round bulldoze_step report_run_phase (alpha mem, fin_of fA) = report_run_phase Y"
    by (auto simp: bulldoze_round_def Y_def Let_def)
  show ?thesis
    unfolding bull_rounds_body_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF bull_phase_prog_spec] gwp_SPEC_final[OF unfinished_prog_spec]
        gwp_SPEC_final[OF bull_rr_prog_spec] gwp_case_prod)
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


lemma round_measure:
  fixes C :: nat
  assumes "mu \<le> n" "g' \<Longrightarrow> mu < mu'"
  shows "(if g' then (n + 1 - mu') * C else 0) + C \<le> (n + 1 - mu) * C"
proof (cases g')
  case True
  then have "n + 1 - mu' + 1 \<le> n + 1 - mu" using assms by linarith
  then have "(n + 1 - mu' + 1) * C \<le> (n + 1 - mu) * C" by (rule mult_le_mono1)
  then show ?thesis using True by (simp add: algebra_simps)
next
  case False
  have "1 * C \<le> (n + 1 - mu) * C" using assms(1) by (intro mult_le_mono1) linarith
  then show ?thesis using False by simp
qed

lemma return_spec: "RETURNT g \<le> SPEC (\<lambda>b. b = g) (\<lambda>_. each_operation 0)"
  unfolding SPEC_def
  apply (spec_vcg rules: )
  apply (all \<open>(post simps: )?\<close>)
  done

lemma min_len_pos:
  assumes I: "inv_bulldoze id inv_rows X" and U: "\<exists>s<n. \<not> snd X s"
  shows "1 \<le> min_len id X"
proof -
  obtain v where v: "v < n" "\<not> snd X v" "min_len id X = length (settled_order (fst X) v)"
    using min_len_in[OF U, where proj = id] by (metis id_apply)
  have "inv_row (fst X) v" using I v(1) by (simp add: inv_bulldoze_def inv_rows_def)
  then show ?thesis using inv_row_D(4) v(3) by simp
qed

lemma bull_rounds_loop_spec:
  assumes W: "well_formed_memory mem" and I: "inv_bulldoze id inv_rows (alpha mem, fin_of fA)" and L: "length fA = n"
    and go: "go = (\<exists>s<n. \<not> fin_of fA s)"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(go, mem, finA). RETURNT go) (bull_rounds_body n) (go, mem, fA)
    \<le> SPEC (\<lambda>(go', r, fA'). well_formed_memory r \<and> inv_bulldoze id inv_rows (alpha r, fin_of fA') \<and> (\<forall>s<n. fin_of fA' s)
         \<and> psiB (alpha r) \<le> n * (803 * m' + 236 * n + 85) + psiB (alpha mem))
      (\<lambda>(go', r, fA'). each_operation (n * (803 * m' + 236 * n + 85) + psiB (alpha mem) - psiB (alpha r) + 2))"
proof -
  have E0: "(if go then (n + 1 - min_len id (alpha mem, fin_of fA)) * (803 * m' + 236 * n + 85) else 0) \<le> n * (803 * m' + 236 * n + 85)"
  proof (cases go)
    case True
    then have "1 \<le> min_len id (alpha mem, fin_of fA)" using min_len_pos[OF I] go by simp
    then show ?thesis using True by (simp add: mult_le_mono1)
  qed simp
  show ?thesis
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(go, r, fA'). well_formed_memory r \<and> length fA' = n \<and> inv_bulldoze id inv_rows (alpha r, fin_of fA') \<and> go = (\<exists>s<n. \<not> fin_of fA' s)"
        and E = "\<lambda>(go, r, fA'). (if go then (n + 1 - min_len id (alpha r, fin_of fA')) * (803 * m' + 236 * n + 85) else 0) + psiB (alpha r)"
        and B = "\<lambda>(go, r, fA'). go" and cb = 0
        and cf = "\<lambda>(go, r, fA') (go', r', fA''). 803 * m' + 236 * n + 75 + psiB (alpha r) - psiB (alpha r')"]])
  subgoal using W I L go by simp
  subgoal for st by (cases st) (simp only: prod.case, rule return_spec)
  subgoal premises p for st
  proof -
    obtain g r fA' where st: "st = (g, r, fA')" by (metis prod.collapse)
    have J: "well_formed_memory r" "length fA' = n" "inv_bulldoze id inv_rows (alpha r, fin_of fA')" "g" "\<exists>s<n. \<not> fin_of fA' s"
      using p st by auto
    have U': "\<exists>s<n. \<not> snd (alpha r, fin_of fA') s" using J(5) by simp
    have mu: "min_len id (alpha r, fin_of fA') \<le> n" using min_len_le_n[OF bulldoze_step_spec J(3) U'] .
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF bull_rounds_body_spec[OF J(1) J(3) J(5) J(2)]])
      subgoal premises q for x
      proof -
        obtain g' r' fA'' where x: "x = (g', r', fA'')" by (metis prod.collapse)
        have Q: "well_formed_memory r'" "length fA'' = n"
          "(alpha r', fin_of fA'') = bulldoze_round bulldoze_step report_run_phase (alpha r, fin_of fA')"
          "g' = (\<exists>s<n. \<not> fin_of fA'' s)" "psiB (alpha r') \<le> psiB (alpha r) + 803 * m' + 236 * n + 75"
          using q by (simp_all add: x)
        have inv': "inv_bulldoze id inv_rows (alpha r', fin_of fA'')"
          using bulldoze_round_correct[OF bulldoze_step_spec report_run_spec J(3) U'] Q(3) by simp
        have prog: "min_len id (alpha r, fin_of fA') < min_len id (alpha r', fin_of fA'')" if g': g'
        proof -
          have "\<exists>s<n. \<not> snd (bulldoze_round bulldoze_step report_run_phase (alpha r, fin_of fA')) s"
            using Q(4) g' by (simp add: Q(3)[symmetric])
          from bulldoze_round_progress[OF bulldoze_step_spec report_run_progress J(3) U' this] show ?thesis by (simp add: Q(3)[symmetric])
        qed
        have M: "(if g' then (n + 1 - min_len id (alpha r', fin_of fA'')) * (803 * m' + 236 * n + 85) else 0) + (803 * m' + 236 * n + 85)
            \<le> (n + 1 - min_len id (alpha r, fin_of fA')) * (803 * m' + 236 * n + 85)"
          by (rule round_measure[OF mu prog])
        show ?thesis using Q inv' M J(4) by (simp add: x)
      qed
      done
  qed
  subgoal premises p for st
  proof -
    obtain a b c where st: "st = (a, b, c)" by (metis prod.collapse)
    have na: "a = False" using p st by auto
    have P: "well_formed_memory b" "inv_bulldoze id inv_rows (alpha b, fin_of c)" "\<forall>s<n. fin_of c s"
      "psiB (alpha b) \<le> (if go then (n + 1 - min_len id (alpha mem, fin_of fA)) * (803 * m' + 236 * n + 85) else 0) + psiB (alpha mem)"
      using p st by auto
    define K where "K = (if go then (n + 1 - min_len id (alpha mem, fin_of fA)) * (803 * m' + 236 * n + 85) else 0)"
    have K1: "K \<le> n * (803 * m' + 236 * n + 85)" using E0 by (simp only: K_def)
    have K2: "psiB (alpha b) \<le> K + psiB (alpha mem)" using P(4) by (simp only: K_def)
    show ?thesis unfolding st
      apply (simp only: prod.case na if_False K_def[symmetric] add_0_left add_0_right)
      apply (intro conjI each_operation_mono)
      apply (all \<open>insert P(1-3) K1 K2\<close>)
      apply (all \<open>assumption | linarith\<close>)
      done
  qed
  done
qed


lemma bull_rounds_prog_spec:
  assumes W: "well_formed_memory mem" and I: "inv_bulldoze id inv_rows (alpha mem, fin_of fA)" and L: "length fA = n"
  shows "bull_rounds_prog n mem fA \<le> SPEC (\<lambda>(r, fA'). well_formed_memory r \<and> inv_bulldoze id inv_rows (alpha r, fin_of fA')
        \<and> (\<forall>s<n. fin_of fA' s) \<and> psiB (alpha r) \<le> n * (803 * m' + 236 * n + 85) + psiB (alpha mem))
     (\<lambda>(r, fA'). each_operation (8 * n + 10 + n * (803 * m' + 236 * n + 85) + psiB (alpha mem) - psiB (alpha r)))"
  unfolding bull_rounds_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF unfinished_prog_spec] gwp_SPEC_final[OF bull_rounds_loop_spec] gwp_case_prod)
  apply (all \<open>(not_cost, rule L)?\<close>)
  using W I apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(clarsimp)?\<close>)
  apply (all \<open>(simp only: each_operation_add, rule each_operation_mono, linarith)?\<close>)
  done

text \<open>The arithmetic of the final bound.\<close>
lemma bull_final_arith:
  fixes N M x y z b S :: nat
  assumes "S = 24 + 13 * (N * N) + 5 * N + 3 * M" "x \<le> 700 * (N * N) + 1150 * (M * N)" "y \<le> x + 200 * N" "b \<le> N * M"
  shows "S + (20 * N + (25 * M + 600)) + (200 * N + x - y + 5) + (N + 5)
      + (8 * N + 10 + N * (803 * M + 236 * N + 85) + (y + 170 * b) - z) \<le> 3000 * ((N + 1) * (N + M + 1))"
proof -
  have e: "3000 * ((N + 1) * (N + M + 1)) = 3000 * (N * N) + 3000 * (M * N) + 6000 * N + 3000 * M + 3000"
    by (simp add: algebra_simps)
  have f: "N * (803 * M + 236 * N + 85) = 803 * (M * N) + 236 * (N * N) + 85 * N" by (simp add: algebra_simps)
  have g: "170 * b \<le> 170 * (M * N)" using assms(4) by (simp add: mult.commute)
  show ?thesis using assms(1-3) e f g by linarith
qed

lemma bull_prog_spec:
  "bull_prog n m' off dst wt \<le> SPEC (\<lambda>r. (\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t) \<and> length r = memory_size n m')
     (\<lambda>_. each_operation (3000 * ((n + 1) * (n + m' + 1))))"
proof -
  have final: "\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t"
    if "inv_bulldoze id inv_rows (alpha r, fin_of fA)" "\<forall>s<n. fin_of fA s" for r fA
  proof (intro allI impI)
    fix s t assume st: "s < n" "t < n"
    have "unsettled (alpha r) s = {}" using that st by (auto simp: inv_bulldoze_def fin_sound_def)
    then have "distance (alpha r) s t = \<delta> s t" using rows_final(2)[of "alpha r" s t] that st by (simp add: inv_bulldoze_def)
    then show "apsp_out n r s t = \<delta> s t" using distance_apsp_out[OF st] by simp
  qed
  have init_inv: "inv_bulldoze id inv_rows (alpha r, fin_of (replicate n 0))" if "inv_round 1 (alpha r)" for r
    using inv_round_rows[OF that] by (simp add: inv_bulldoze_def fin_sound_def fin_of_def)
  have pb: "Phi_bull st \<le> n * m'" for st using Phi_bull_le[of st] by simp
  show ?thesis
    unfolding bull_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF setup_prog_spec] gwp_SPEC_final[OF init_prog_spec] new_rule
        gwp_SPEC_final[OF bull_rounds_prog_spec] gwp_case_prod)
    using init_mem apply (all \<open>(not_cost, (simp add: init_inv; fail))?\<close>)
    apply (all \<open>(clarsimp simp: final well_formed_memory_len)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le)?\<close>)
    subgoal premises p for ra mem finA
    proof -
      have P6: "psi (alpha ra) \<le> psi initial_state + 200 * n" using p by simp
      note A = bull_final_arith[where y = "psi (alpha ra)" and b = "Phi_bull (alpha ra)" and z = "psiB (alpha mem)",
          OF memory_size_eq psi_init' P6 pb]
      have B: "psiB (alpha ra) = psi (alpha ra) + 170 * Phi_bull (alpha ra)" by (simp add: psiB_def)
      have C: "3000 * ((n + 1) * (n + m' + 1)) = 3000 + (6000 * n + (3000 * m' + 3000 * (n * (n + m'))))"
        by (simp add: algebra_simps)
      have D: "n * (803 * m' + (236 * n + 85)) = n * (803 * m' + 236 * n + 85)" by (simp add: add.assoc)
      show ?thesis using A B C D P6 by linarith
    qed
    done
qed

text \<open>The end-to-end result for Bulldoze: same output and the same \<open>O(n (n + m))\<close> bound as
  the base algorithm.\<close>
theorem bull_impl_correct:
  "llvm_htriple
     ($each_operation (3000 * ((n + 1) * (n + m' + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)
     (bull_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS mem. \<up>((\<forall>s<n. \<forall>t<n. apsp_out n mem s t = \<delta> s t) \<and> length mem = memory_size n m') ** nat64_array_assn mem r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)"
  apply (rule ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule bull_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using bull_prog_spec unfolding SPEC_REST_emb'_conv .

end

end
