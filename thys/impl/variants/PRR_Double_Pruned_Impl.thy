section \<open>The Double-Pruned variation in LLVM\<close>
theory PRR_Double_Pruned_Impl
  imports PRR_Bulldoze_Impl "PRR_Variants.PRR_Double_Pruned"
begin

text \<open>
  The state of PR\&R is the memory array of theory \<open>PRR_Memory\<close>, unchanged. The extra
  state of the Double-Pruned variation is two more arrays: \<open>spA\<close> (\<open>n\<times>n\<close> words) holds the
  predecessor \<open>P\<close> stored with each stack entry, and \<open>cA\<close> (\<open>m\<close> words) the cache of each
  edge, \<open>x\<cdot>n + t + 1\<close> for \<open>Some (x,t)\<close> and 0 for \<open>None\<close>.

  Report is written for a set of sources given by a flag \<open>all\<close> (every source) or by the
  finished flags and the length \<open>mu\<close> (the active sources of Bulldoze), so that the
  combination with Bulldoze reuses it.
\<close>

subsection \<open>Programs\<close>

definition sp_read :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "sp_read n spA s t = doN { i \<leftarrow> matrix_index n s t; mop_array_nth spA i }"

definition sp_write :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "sp_write n spA s t p = doN { i \<leftarrow> matrix_index n s t; mop_array_upd spA i p }"

definition cache_code :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "cache_code n x t = doN { a \<leftarrow> mul_op x n; b \<leftarrow> add_op a t; add_op b 1 }"

definition lex_less4 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "lex_less4 a1 a2 a3 a4 b1 b2 b3 b4 = doN {
     c \<leftarrow> lex_less3 a1 a2 a3 b1 b2 b3;
     MIf c (RETURNT True) (doN {
       e1 \<leftarrow> eq_op a1 b1;
       e2 \<leftarrow> eq_op a2 b2;
       e3 \<leftarrow> eq_op a3 b3;
       MIf e1 (MIf e2 (MIf e3 (less_op a4 b4) (RETURNT False)) (RETURNT False)) (RETURNT False) }) }"

text \<open>\<open>Offer\<close> with the key \<open>(D[s,t], t, P[s,t])\<close>.\<close>
type_synonym dp_arrays = "nat list \<times> nat list \<times> nat list"

definition offer_dp_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dp_arrays, ecost) nrest" where
  "offer_dp_prog n X s t = (case X of (mem, spA, cA) \<Rightarrow> doN {
     ns \<leftarrow> read_unsettled n mem s t;
     MIf ns (doN {
       none \<leftarrow> read_distance_none n mem s t;
       MIf none (RETURNT (mem, spA, cA)) (doN {
         d \<leftarrow> read_distance_value n mem s t;
         h \<leftarrow> read_distance_edges n mem s t;
         p \<leftarrow> read_parent n mem s t;
         he \<leftarrow> read_stack_empty mem s;
         lt \<leftarrow> MIf he (RETURNT True) (doN {
           v \<leftarrow> read_stack_top mem s;
           kd \<leftarrow> read_key_value n mem s v;
           kh \<leftarrow> read_key_edges n mem s v;
           q \<leftarrow> sp_read n spA s v;
           lex_less4 d h t p kd kh v q });
         MIf lt (doN {
           nin \<leftarrow> read_not_in_stack n mem s t;
           mem \<leftarrow> MIf nin (RETURNT mem) (stack_remove_prog n mem s t);
           mem \<leftarrow> stack_push_prog n mem s t;
           mem \<leftarrow> write_stack_key n mem s t d h;
           spA \<leftarrow> sp_write n spA s t p;
           nq \<leftarrow> read_not_in_queue mem s;
           mem \<leftarrow> MIf nq (queue_push_prog mem s) (RETURNT mem);
           RETURNT (mem, spA, cA) }) (RETURNT (mem, spA, cA)) }) })
     (RETURNT (mem, spA, cA)) })"

text \<open>\<open>Try[Q](s, x, t, e)\<close>: the flag \<open>ce\<close> tells whether the edge \<open>e\<close> is given, and \<open>w\<close> is the
  weight of \<open>(x,t)\<close>.\<close>
definition try_dp_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dp_arrays, ecost) nrest" where
  "try_dp_prog n X s x t ce e w = (case X of (mem, spA, cA) \<Rightarrow> doN {
     nx \<leftarrow> read_unsettled n mem s x;
     MIf nx (RETURNT (mem, spA, cA)) (doN {
       nt \<leftarrow> read_unsettled n mem s t;
       MIf nt (doN {
         k \<leftarrow> cache_code n x t;
         hit \<leftarrow> MIf ce (doN { c \<leftarrow> mop_array_nth cA e; eq_op c k }) (RETURNT False);
         (mem, cA) \<leftarrow> MIf hit (RETURNT (mem, cA)) (doN {
           mem \<leftarrow> relax_prog n mem s x t w;
           cA \<leftarrow> MIf ce (mop_array_upd cA e k) (RETURNT cA);
           RETURNT (mem, cA) });
         offer_dp_prog n (mem, spA, cA) s t }) (RETURNT (mem, spA, cA)) }) })"

text \<open>The weight of the edge \<open>(x,t)\<close>, where \<open>x\<close> is the predecessor of \<open>t\<close> from \<open>u\<close>.\<close>
definition dist_weight :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "dist_weight n mem u x t = doN {
     a \<leftarrow> read_distance_value n mem u t;
     b \<leftarrow> read_distance_value n mem u x;
     sub_op a b }"

definition deliver_dp_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dp_arrays, ecost) nrest" where
  "deliver_dp_prog n X j s u t = (case X of (mem, spA, cA) \<Rightarrow> doN {
     e \<leftarrow> eq_op t u;
     MIf e (doN { w \<leftarrow> read_weight mem j; try_dp_prog n (mem, spA, cA) s s u True j w })
       (doN { x \<leftarrow> read_parent n mem u t; w \<leftarrow> dist_weight n mem u x t; try_dp_prog n (mem, spA, cA) s x t True j w }) })"

definition dp_act :: "bool \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "dp_act all mem finA mu s = MIf all (RETURNT True) (is_active mem finA mu s)"

text \<open>Initial Report on the out-edge \<open>j\<close> of an active source \<open>s\<close>.\<close>
definition ireport_dp_edge_prog :: "nat \<Rightarrow> dp_arrays \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dp_arrays, ecost) nrest" where
  "ireport_dp_edge_prog n X s j = (case X of (mem, spA, cA) \<Rightarrow> doN {
     u \<leftarrow> read_target mem j;
     p0 \<leftarrow> read_edge_pointer mem j;
     p \<leftarrow> skip_settled_prog n mem s u p0;
     mem \<leftarrow> write_edge_pointer mem j p;
     len \<leftarrow> read_settled_order_length mem u;
     b \<leftarrow> less_op p len;
     MIf b (doN { t \<leftarrow> read_settled_order n mem u p; deliver_dp_prog n (mem, spA, cA) j s u t })
       (doN {
         he \<leftarrow> read_stack_empty mem u;
         MIf he (RETURNT (mem, spA, cA)) (doN { t \<leftarrow> read_stack_top mem u; deliver_dp_prog n (mem, spA, cA) j s u t }) }) })"

definition ireport_dp_body :: "nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> dp_arrays
    \<Rightarrow> (nat \<times> nat \<times> dp_arrays, ecost) nrest" where
  "ireport_dp_body n all finA mu st = (case st of (x, j, mem, spA, cA) \<Rightarrow> doN {
     x1 \<leftarrow> add_op x 1;
     hi \<leftarrow> read_offset mem x1;
     b \<leftarrow> less_op j hi;
     MIf b (doN {
       a \<leftarrow> dp_act all mem finA mu x;
       MIf a (doN {
         X \<leftarrow> ireport_dp_edge_prog n (mem, spA, cA) x j;
         j \<leftarrow> add_op j 1;
         RETURNT (x, j, X) })
       (RETURNT (x1, hi, mem, spA, cA)) })
     (RETURNT (x1, j, mem, spA, cA)) })"

definition ireport_dp_prog :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "ireport_dp_prog n m all finA mu X = doN {
     (x, j, X) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, X). less_op j m) (ireport_dp_body n all finA mu) (0, 0, X);
     RETURNT X }"

definition scan_dp_body :: "nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<times> nat \<times> dp_arrays \<Rightarrow> (nat \<times> nat \<times> dp_arrays, ecost) nrest" where
  "scan_dp_body n all finA mu x u t w st = (case st of (k, c, mem, spA, cA) \<Rightarrow> doN {
     s \<leftarrow> sub_op c 1;
     a \<leftarrow> dp_act all mem finA mu s;
     (mem, spA, cA) \<leftarrow> MIf a (try_dp_prog n (mem, spA, cA) s x t False 0 w) (RETURNT (mem, spA, cA));
     c \<leftarrow> read_sources_via_next n mem x s;
     k \<leftarrow> add_op k 1;
     RETURNT (k, c, mem, spA, cA) })"

definition areport_dp_step_prog :: "nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "areport_dp_step_prog n all finA mu X = (case X of (mem, spA, cA) \<Rightarrow> doN {
     (mem, u) \<leftarrow> queue_pop_prog mem;
     t \<leftarrow> read_stack_top mem u;
     x \<leftarrow> read_parent n mem u t;
     w \<leftarrow> dist_weight n mem u x t;
     c \<leftarrow> read_sources_via_head n mem x u;
     (k, c, X) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, X). less_op 0 c)
       (scan_dp_body n all finA mu x u t w) (0, c, (mem, spA, cA));
     RETURNT X })"

definition queue_nonempty_dp :: "dp_arrays \<Rightarrow> (bool, ecost) nrest" where
  "queue_nonempty_dp X = (case X of (mem, spA, cA) \<Rightarrow> queue_nonempty mem)"

definition pop_all_dp_prog :: "nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "pop_all_dp_prog n all finA mu X = monadic_WHILEIT (\<lambda>_. True) queue_nonempty_dp (areport_dp_step_prog n all finA mu) X"

definition report_dp_prog :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "report_dp_prog n m all finA mu X = doN {
     X \<leftarrow> ireport_dp_prog n m all finA mu X;
     pop_all_dp_prog n all finA mu X }"

definition settle_dp_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "settle_dp_prog n mem s x = doN {
     mem \<leftarrow> settle_mark_prog n mem s x;
     pop_settled_prog n mem s }"

definition run_dp_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "run_dp_body n st = (case st of (i, mem) \<Rightarrow> doN {
     he \<leftarrow> read_stack_empty mem i;
     mem \<leftarrow> MIf he (RETURNT mem) (doN { x \<leftarrow> read_stack_top mem i; settle_dp_prog n mem i x });
     i \<leftarrow> add_op i 1;
     RETURNT (i, mem) })"

definition run_dp_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "run_dp_prog n mem = doN {
     (i, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem). less_op i n) (run_dp_body n) (0, mem);
     RETURNT mem }"

definition run_dp_arrays :: "nat \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "run_dp_arrays n X = (case X of (mem, spA, cA) \<Rightarrow> doN { mem \<leftarrow> run_dp_prog n mem; RETURNT (mem, spA, cA) })"

text \<open>\<open>noA\<close> is a zero array, passed as the finished flags, which Report does not read when
  \<open>all\<close> holds.\<close>
definition round_dp_prog :: "nat \<Rightarrow> nat list \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "round_dp_prog n noA X = (case X of (mem, spA, cA) \<Rightarrow> doN {
     m \<leftarrow> read_offset mem n;
     X \<leftarrow> report_dp_prog n m True noA 0 (mem, spA, cA);
     run_dp_arrays n X })"

definition rounds_dp_body :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<times> dp_arrays \<Rightarrow> (nat \<times> dp_arrays, ecost) nrest" where
  "rounds_dp_body n noA st = (case st of (k, X) \<Rightarrow> doN {
     X \<leftarrow> round_dp_prog n noA X;
     k \<leftarrow> add_op k 1;
     RETURNT (k, X) })"

definition rounds_dp_prog :: "nat \<Rightarrow> nat list \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "rounds_dp_prog n noA X = doN {
     (k, X) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, X). less_op k n) (rounds_dp_body n noA) (1, X);
     RETURNT X }"

definition init_dp_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "init_dp_body n st = (case st of (s, mem) \<Rightarrow> doN {
     mem \<leftarrow> write_distance n mem s s 0 0;
     mem \<leftarrow> settle_dp_prog n mem s s;
     s \<leftarrow> add_op s 1;
     RETURNT (s, mem) })"

definition init_dp_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "init_dp_prog n mem = doN {
     (s, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem). less_op s n) (init_dp_body n) (0, mem);
     RETURNT mem }"

definition dp_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "dp_prog n m offA dstA wtA = doN {
     mem \<leftarrow> setup_prog n m offA dstA wtA;
     mem \<leftarrow> init_dp_prog n mem;
     nn \<leftarrow> mul_op n n;
     spA \<leftarrow> mop_array_new nat64_assn 0 nn;
     cA \<leftarrow> mop_array_new nat64_assn 0 m;
     noA \<leftarrow> mop_array_new nat64_assn 0 n;
     (mem, spA, cA) \<leftarrow> rounds_dp_prog n noA (mem, spA, cA);
     RETURNT mem }"

sepref_register sp_read sp_write cache_code lex_less4 offer_dp_prog try_dp_prog dist_weight deliver_dp_prog dp_act
  ireport_dp_edge_prog ireport_dp_body ireport_dp_prog scan_dp_body areport_dp_step_prog queue_nonempty_dp pop_all_dp_prog
  report_dp_prog settle_dp_prog run_dp_body run_dp_prog run_dp_arrays round_dp_prog rounds_dp_body rounds_dp_prog init_dp_body init_dp_prog dp_prog

abbreviation "dp_arrays_assn \<equiv> nat64_array_assn \<times>\<^sub>a nat64_array_assn \<times>\<^sub>a nat64_array_assn"

sepref_def sp_read_impl is "uncurry3 sp_read" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding sp_read_def arith_defs nres_acost_bind_assoc by sepref

sepref_def sp_write_impl is "uncurry4 sp_write"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding sp_write_def arith_defs nres_acost_bind_assoc by sepref

sepref_def cache_code_impl is "uncurry2 cache_code" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding cache_code_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def lex_less4_impl is "uncurry7 lex_less4"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding lex_less4_def arith_defs nres_acost_bind_assoc by sepref

sepref_def offer_dp_impl is "uncurry3 offer_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding offer_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def try_dp_impl is "uncurry7 try_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k
      *\<^sub>a nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding try_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def dist_weight_impl is "uncurry4 dist_weight"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding dist_weight_def arith_defs nres_acost_bind_assoc by sepref

sepref_def deliver_dp_impl is "uncurry5 deliver_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k
      *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding deliver_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def dp_act_impl is "uncurry4 dp_act"
  :: "bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding dp_act_def by sepref

sepref_def ireport_dp_edge_impl is "uncurry3 ireport_dp_edge_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding ireport_dp_edge_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def ireport_dp_body_impl is "uncurry4 ireport_dp_body"
  :: "nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a dp_arrays_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a dp_arrays_assn"
  unfolding ireport_dp_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def ireport_dp_impl is "uncurry5 ireport_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d
      \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding ireport_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def scan_dp_body_impl is "uncurry8 scan_dp_body"
  :: "nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k
      *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a dp_arrays_assn)\<^sup>d
      \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a dp_arrays_assn"
  unfolding scan_dp_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def areport_dp_step_impl is "uncurry4 areport_dp_step_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding areport_dp_step_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def queue_nonempty_dp_impl is "queue_nonempty_dp" :: "dp_arrays_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding queue_nonempty_dp_def by sepref

sepref_def pop_all_dp_impl is "uncurry4 pop_all_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding pop_all_dp_prog_def arith_defs nres_acost_bind_assoc by sepref

sepref_def report_dp_impl is "uncurry5 report_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d
      \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding report_dp_prog_def nres_acost_bind_assoc by sepref

sepref_def settle_dp_impl is "uncurry3 settle_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding settle_dp_prog_def nres_acost_bind_assoc by sepref

sepref_def run_dp_body_impl is "uncurry run_dp_body"
  :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding run_dp_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_dp_impl is "uncurry run_dp_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding run_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_dp_arrays_impl is "uncurry run_dp_arrays" :: "nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding run_dp_arrays_def by sepref

sepref_def round_dp_impl is "uncurry2 round_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding round_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rounds_dp_body_impl is "uncurry2 rounds_dp_body"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a dp_arrays_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a dp_arrays_assn"
  unfolding rounds_dp_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rounds_dp_impl is "uncurry2 rounds_dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dp_arrays_assn"
  unfolding rounds_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def init_dp_body_impl is "uncurry init_dp_body"
  :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding init_dp_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def init_dp_impl is "uncurry init_dp_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding init_dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def dp_impl is "uncurry4 dp_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding dp_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

subsection \<open>The abstraction of the extra arrays\<close>

lemma lex_less4_spec:
  "lex_less4 a1 a2 a3 a4 b1 b2 b3 b4 \<le> SPEC (\<lambda>r. r = (((a1, a2), a3, a4) < ((b1, b2), b3, b4))) (\<lambda>_. each_operation 20)"
  unfolding lex_less4_def SPEC_def arith_defs
  apply (spec_vcg rules: lex_less3_rule)
  apply (all \<open>(post simps: less_prod_simp less_eq_prod_simp)?\<close>)
  apply (all \<open>(auto simp: less_prod_simp less_eq_prod_simp)?\<close>)
  done

lemmas lex_less4_rule = gwp_SPEC_final[OF lex_less4_spec]

context prr_csr
begin

definition sp_of :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sp_of spA s t = (if s < n \<and> t < n then spA ! (s * n + t) else 0)"

definition cache_of :: "nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option" where
  "cache_of cA e = (if e < m' \<and> cA ! e \<noteq> 0 then Some ((cA ! e - 1) div n, (cA ! e - 1) mod n) else None)"

definition beta :: "dp_arrays \<Rightarrow> nat dp_state" where
  "beta X = (case X of (mem, spA, cA) \<Rightarrow> (alpha mem, \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>))"

definition wf_dp :: "dp_arrays \<Rightarrow> bool" where
  "wf_dp X \<longleftrightarrow> (case X of (mem, spA, cA) \<Rightarrow> well_formed_memory mem \<and> length spA = n * n \<and> length cA = m')"

lemma beta_simps[simp]:
  "fst (beta (mem, spA, cA)) = alpha mem" "stack_pred (snd (beta (mem, spA, cA))) = sp_of spA"
  "cache (snd (beta (mem, spA, cA))) = cache_of cA"
  by (simp_all add: beta_def)

lemma wf_dp_simps[simp]: "wf_dp (mem, spA, cA) \<longleftrightarrow> well_formed_memory mem \<and> length spA = n * n \<and> length cA = m'"
  by (simp add: wf_dp_def)

lemma idx_div_mod: "t < n \<Longrightarrow> (s * n + t) div n = s" "t < n \<Longrightarrow> (s * n + t) mod n = t"
  by simp_all

lemma idx_inj: "t < n \<Longrightarrow> t' < n \<Longrightarrow> s' * n + t' = s * n + t \<longleftrightarrow> s' = s \<and> t' = t"
  by (metis idx_div_mod)

lemma sp_of_upd:
  assumes "s < n" "t < n" "length spA = n * n"
  shows "sp_of (spA[s * n + t := p]) = update2 (sp_of spA) s t p"
  using assms by (auto simp: sp_of_def update2_def fun_eq_iff nth_list_update idx_inj)

lemma cache_of_upd:
  assumes "e < m'" "x < n" "t < n" "length cA = m'"
  shows "cache_of (cA[e := x * n + t + 1]) = (cache_of cA)(e := Some (x, t))"
  using assms by (auto simp: cache_of_def fun_eq_iff nth_list_update)

lemma cache_of_hit:
  assumes "e < m'" "x < n" "t < n"
  shows "(cA ! e = x * n + t + 1) \<longleftrightarrow> cache_of cA e = Some (x, t)"
proof
  assume "cA ! e = x * n + t + 1" then show "cache_of cA e = Some (x, t)" using assms by (simp add: cache_of_def)
next
  assume C: "cache_of cA e = Some (x, t)"
  then have nz: "cA ! e \<noteq> 0" and q: "(cA ! e - 1) div n = x" "(cA ! e - 1) mod n = t" using assms by (auto simp: cache_of_def split: if_splits)
  have "cA ! e - 1 = x * n + t" by (metis div_mult_mod_eq q(1) q(2))
  then show "cA ! e = x * n + t + 1" using nz by simp
qed

lemma cache_of_Suc:
  "e < m' \<Longrightarrow> x < n \<Longrightarrow> t < n \<Longrightarrow> length cA = m' \<Longrightarrow> cache_of (cA[e := Suc (x * n + t)]) = (cache_of cA)(e := Some (x, t))"
  "e < m' \<Longrightarrow> x < n \<Longrightarrow> t < n \<Longrightarrow> (cA ! e = Suc (x * n + t)) \<longleftrightarrow> cache_of cA e = Some (x, t)"
  using cache_of_upd[of e x t cA] cache_of_hit[of e x t cA] by simp_all

lemma beta_init: "beta (mem, replicate (n * n) 0, replicate m' 0) = (alpha mem, initial_aux)"
  by (simp add: beta_def initial_aux_def sp_of_def cache_of_def fun_eq_iff)

lemma sp_read_spec:
  assumes "s < n" "t < n" "length spA = n * n"
  shows "sp_read n spA s t \<le> SPEC (\<lambda>r. r = sp_of spA s t) (\<lambda>_. each_operation 4)"
  unfolding sp_read_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF matrix_index_spec] nth_rule)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: assms sp_of_def)?\<close>)
  done

lemma sp_write_spec:
  assumes "s < n" "t < n" "length spA = n * n"
  shows "sp_write n spA s t p \<le> SPEC (\<lambda>r. length r = n * n \<and> sp_of r = update2 (sp_of spA) s t p) (\<lambda>_. each_operation 4)"
  unfolding sp_write_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF matrix_index_spec] upd_rule)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: assms sp_of_upd)?\<close>)
  done

lemma cache_code_spec:
  assumes "x < n" "t < n"
  shows "cache_code n x t \<le> SPEC (\<lambda>r. r = x * n + t + 1) (\<lambda>_. each_operation 3)"
proof -
  have a: "x * n + t < n * n" using assms by simp
  have b: "x * n + t + 1 < word_bound" using a nn_lt memory_size_lt memory_size_eq by linarith
  have c: "x * n < word_bound" "x * n + t < word_bound" using b by linarith+
  show ?thesis
    unfolding cache_code_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF mul_op_spec] gwp_SPEC_final[OF add_op_spec])
    using a b c apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: )?\<close>)
    done
qed

lemmas sp_read_rule = gwp_SPEC_final[OF sp_read_spec]
lemmas sp_write_rule = gwp_SPEC_final[OF sp_write_spec]
lemmas cache_code_rule = gwp_SPEC_final[OF cache_code_spec]

subsection \<open>Offer and Try\<close>

lemma offer_dp_set: "settled st s t \<Longrightarrow> offer_dp s t (st, a) = (st, a)"
  by (simp add: offer_dp_def)

lemma offer_dp_none: "distance st s t = None \<Longrightarrow> offer_dp s t (st, a) = (st, a)"
  by (simp add: offer_dp_def)

lemma offer_dp_push:
  assumes "\<not> settled st s t" "distance st s t \<noteq> None"
    "stack st s = [] \<or> (the (distance st s t), t, parent st s t)
       < (stack_key st s (hd (stack st s)), hd (stack st s), stack_pred a s (hd (stack st s)))"
  shows "offer_dp s t (st, a) = (st\<lparr>stack := (stack st)(s := t # removeAll t (stack st s)),
      stack_key := update2 (stack_key st) s t (the (distance st s t)),
      queue := (if s \<in> set (queue st) then queue st else s # queue st)\<rparr>,
    a\<lparr>stack_pred := update2 (stack_pred a) s t (parent st s t)\<rparr>)"
  using assms by (cases "stack st s") (auto simp: offer_dp_def top_key_dp_def)

lemma offer_dp_keep:
  assumes "\<not> settled st s t" "distance st s t \<noteq> None" "stack st s \<noteq> []"
    "\<not> (the (distance st s t), t, parent st s t)
       < (stack_key st s (hd (stack st s)), hd (stack st s), stack_pred a s (hd (stack st s)))"
  shows "offer_dp s t (st, a) = (st, a)"
  using assms by (cases "stack st s") (auto simp: offer_dp_def top_key_dp_def)

lemmas offer_dp_branches = offer_dp_set offer_dp_none offer_dp_push offer_dp_keep

lemma offer_dp_prog_spec:
  assumes W: "wf_dp (mem, spA, cA)" and st: "s < n" "t < n"
    and D: "distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
  shows "offer_dp_prog n (mem, spA, cA) s t \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = offer_dp s t (beta (mem, spA, cA)))
    (\<lambda>_. each_operation 300)"
  unfolding offer_dp_prog_def SPEC_def prod.case
  apply (spec_vcg rules: read_write_rules sp_read_rule sp_write_rule lex_less4_rule)
  using assms apply (all \<open>(not_cost, (simp add: Htop_lt; fail))?\<close>)
  apply (all \<open>(post simps: assms beta_def offer_dp_branches removeAll_id)?\<close>)
  done

lemma D_bound_dp:
  assumes L: "inv_settled_order k st v" and DS: "inv_distance_dp st v" and v: "v < n" and D: "distance st v z = Some (a, b)"
  shows "a \<le> n * max_weight wt \<and> b \<le> n"
proof (cases "z \<in> set (settled_order st v)")
  case True
  then have "\<delta> v z = Some (a, b)" using DS D by (simp add: inv_distance_dp_def)
  then have "a \<le> (n - 1) * max_weight wt" "b \<le> n - 1" using delta_bound[OF v] by auto
  moreover have "(n - 1) * max_weight wt \<le> n * max_weight wt" by simp
  ultimately show ?thesis by linarith
next
  case False
  define y where "y = parent st v z"
  have yL: "y \<in> set (settled_order st v)" and e: "(y, z) \<in> set es'" and dd: "(a, b) = the (\<delta> v y) \<oplus> edge_dist_pair y z"
    using DS False D by (auto simp: inv_distance_dp_def y_def)
  have "reachable v y" using yL L by (auto simp: inv_settled_order_def)
  then obtain a' b' where dy: "\<delta> v y = Some (a', b')" by (cases "\<delta> v y") (auto simp: reachable_iff)
  have a': "a' \<le> (n - 1) * max_weight wt" and b': "b' \<le> n - 1" using delta_bound[OF v dy] by auto
  have we: "w' y z \<le> max_weight wt" using w'_le_max_weight[OF e] .
  have ab: "a = a' + w' y z" "b = b' + 1" using dd dy by (simp_all add: edge_dist_pair_def dist_pair_add_def)
  have nn: "(n - 1) * max_weight wt + max_weight wt = n * max_weight wt" using v by (cases n) auto
  show ?thesis using a' b' we ab v nn by linarith
qed

lemma D_ok_dp:
  assumes "inv_settled_order k st v" "inv_distance_dp st v" "v < n" "distance st v z \<noteq> None"
  shows "fst (the (distance st v z)) + max_weight wt < word_bound" "snd (the (distance st v z)) + 2 < word_bound"
proof -
  obtain a b where D: "distance st v z = Some (a, b)" using assms(4) by auto
  have ab: "a \<le> n * max_weight wt" "b \<le> n" using D_bound_dp[OF assms(1-3) D] by auto
  have "Suc n * max_weight wt < word_bound" using weight_ok by (simp add: max_snat_def)
  then show "fst (the (distance st v z)) + max_weight wt < word_bound" using D ab by simp
  show "snd (the (distance st v z)) + 2 < word_bound" using D ab n2_lt by simp
qed

text \<open>The bounds a row needs for Try.\<close>
definition row_ok :: "nat prr_state \<Rightarrow> nat \<Rightarrow> bool" where
  "row_ok st s \<longleftrightarrow> (\<forall>z. distance st s z \<noteq> None \<longrightarrow>
     fst (the (distance st s z)) + max_weight wt < word_bound \<and> snd (the (distance st s z)) + 2 < word_bound)"

lemma row_okI: "inv_settled_order k st v \<Longrightarrow> inv_distance_dp st v \<Longrightarrow> v < n \<Longrightarrow> row_ok st v"
  using D_ok_dp by (auto simp: row_ok_def)

lemma relax_D_bound:
  assumes R: "row_ok st s" and Dx: "distance st s x \<noteq> None" and xt: "(x, t) \<in> set es'"
  shows "distance (relax s x t st) s t \<noteq> None \<Longrightarrow> snd (the (distance (relax s x t st) s t)) + 1 < word_bound"
proof -
  have Rx: "snd (the (distance st s x)) + 2 < word_bound" using R Dx by (simp add: row_ok_def)
  have Rt: "distance st s t \<noteq> None \<Longrightarrow> snd (the (distance st s t)) + 2 < word_bound" using R by (simp add: row_ok_def)
  show "distance (relax s x t st) s t \<noteq> None \<Longrightarrow> snd (the (distance (relax s x t st) s t)) + 1 < word_bound"
    using Rx Rt by (auto simp: relax_def Let_def dist_pair_add_def edge_dist_pair_def split: if_splits)
qed

lemma try_dp_prog_spec:
  assumes W: "wf_dp (mem, spA, cA)" and sxt: "s < n" "x < n" "t < n" and e: "ce \<Longrightarrow> e < m'"
    and xt: "(x, t) \<in> set es'" and w: "w = w' x t" and R: "row_ok (alpha mem) s"
    and Dx: "settled (alpha mem) s x \<Longrightarrow> distance (alpha mem) s x \<noteq> None"
  shows "try_dp_prog n (mem, spA, cA) s x t ce e w \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = try_dp s x t (if ce then Some e else None) (beta (mem, spA, cA)))
    (\<lambda>_. each_operation 500)"
proof -
  have wle: "w \<le> max_weight wt" using w w'_le_max_weight[OF xt] by simp
  have RX: "settled (alpha mem) s x \<Longrightarrow> fst (the (distance (alpha mem) s x)) + w < word_bound \<and> snd (the (distance (alpha mem) s x)) + 2 < word_bound"
    using R Dx wle by (fastforce simp: row_ok_def)
  have RT: "distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
    using R by (fastforce simp: row_ok_def)
  have RR: "settled (alpha mem) s x \<Longrightarrow> distance (relax s x t (alpha mem)) s t \<noteq> None \<Longrightarrow>
      snd (the (distance (relax s x t (alpha mem)) s t)) + 1 < word_bound"
    using relax_D_bound[OF R Dx xt] by blast
  show ?thesis
    unfolding try_dp_prog_def SPEC_def prod.case
    apply (spec_vcg rules: read_write_rules cache_code_rule nth_rule upd_rule gwp_SPEC_final[OF eq_op_spec] gwp_SPEC_final[OF relax_prog_spec]
        gwp_SPEC_final[OF offer_dp_prog_spec])
    using assms RX RT RR apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: assms beta_def try_dp_def cache_of_Suc)?\<close>)
    done
qed

subsection \<open>Initial Report\<close>

lemma sub_op_spec:
  assumes "b \<le> a"
  shows "sub_op a b \<le> SPEC (\<lambda>r. r = a - b) (\<lambda>_. each_operation 1)"
  unfolding SPEC_def arith_defs
  apply (spec_vcg rules: )
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: )?\<close>)
  done

lemma dist_weight_spec:
  assumes "well_formed_memory mem" "u < n" "x < n" "t < n" "distance (alpha mem) u t \<noteq> None" "distance (alpha mem) u x \<noteq> None"
    "fst (the (distance (alpha mem) u x)) \<le> fst (the (distance (alpha mem) u t))"
  shows "dist_weight n mem u x t \<le> SPEC (\<lambda>r. r = fst (the (distance (alpha mem) u t)) - fst (the (distance (alpha mem) u x)))
    (\<lambda>_. each_operation 21)"
  unfolding dist_weight_def SPEC_def
  apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF sub_op_spec])
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: )?\<close>)
  done

lemma settled_distance:
  assumes "inv_row_dp X s" "settled (fst X) s x"
  shows "distance (fst X) s x = \<delta> s x" "distance (fst X) s x \<noteq> None"
proof -
  note RD = inv_row_dp_D[OF assms(1)]
  have xL: "x \<in> set (settled_order (fst X) s)" using assms(2) inv_settled_order_settled[OF RD(1)] by simp
  show D: "distance (fst X) s x = \<delta> s x" using RD(2) xL by (simp add: inv_distance_dp_def)
  have "reachable s x" using xL RD(1) by (auto simp: inv_settled_order_def)
  then show "distance (fst X) s x \<noteq> None" using D by (simp add: delta_None_iff)
qed

text \<open>The weight of the edge that delivers a candidate is the difference of two distances.\<close>
lemma deliver_weight:
  assumes RU: "inv_row_dp X u" and C: "t \<in> set (settled_order (fst X) u) \<or> (stack (fst X) u \<noteq> [] \<and> t = hd (stack (fst X) u))"
    and tu: "t \<noteq> u" and un: "u < n"
  defines "x \<equiv> parent (fst X) u t"
  shows "x \<in> set (settled_order (fst X) u)" "distance (fst X) u t \<noteq> None" "distance (fst X) u x \<noteq> None"
    "fst (the (distance (fst X) u t)) = fst (the (distance (fst X) u x)) + w' x t"
proof -
  note RD = inv_row_dp_D[OF RU]
  have DX: "distance (fst X) u x = \<delta> u x" "\<delta> u x \<noteq> None" if "x \<in> set (settled_order (fst X) u)"
  proof -
    show "distance (fst X) u x = \<delta> u x" using RD(2) that by (simp add: inv_distance_dp_def)
    have "reachable u x" using that RD(1) by (auto simp: inv_settled_order_def)
    then show "\<delta> u x \<noteq> None" by (simp add: delta_None_iff)
  qed
  have "x \<in> set (settled_order (fst X) u) \<and> distance (fst X) u t \<noteq> None
    \<and> fst (the (distance (fst X) u t)) = fst (the (distance (fst X) u x)) + w' x t"
    using C
  proof
    assume tL: "t \<in> set (settled_order (fst X) u)"
    have rt: "reachable u t" using tL RD(1) by (auto simp: inv_settled_order_def)
    have xp: "x = tree_parent u t" "distance (fst X) u t = \<delta> u t" using RD(2) tL tu by (auto simp: inv_distance_dp_def x_def)
    note TP = tree_parent_props[OF rt tu]
    have Cd: "parent_candidate u t (tree_parent u t)" using tree_parent_candidate[OF rt tu] .
    have "the (\<delta> u (tree_parent u t)) < the (\<delta> u t)" using parent_candidate_less[OF Cd] .
    then have kl: "\<kappa> u (tree_parent u t) < \<kappa> u t" by (simp add: kappa_def key_less_iff)
    have xL: "x \<in> set (settled_order (fst X) u)"
      using RD(1) tL TP(2) kl xp(1) by (auto simp: inv_settled_order_def)
    have "fst (the (\<delta> u t)) = fst (the (\<delta> u x)) + w' x t"
      using TP(3) xp(1) by (simp add: dist_pair_add_def edge_dist_pair_def)
    then show ?thesis using xL xp(2) DX[OF xL] rt by (simp add: delta_None_iff)
  next
    assume h: "stack (fst X) u \<noteq> [] \<and> t = hd (stack (fst X) u)"
    have ns: "\<not> settled (fst X) u t" using RD(3) h by (simp add: inv_stack_dp_def Let_def)
    have tL: "t \<notin> set (settled_order (fst X) u)" using ns inv_settled_order_settled[OF RD(1)] by simp
    have Dt: "distance (fst X) u t \<noteq> None" using RD(3) h ns by (cases "stack (fst X) u") (auto simp: inv_stack_dp_def Let_def)
    have P: "x \<in> set (settled_order (fst X) u)" "distance (fst X) u t = Some (the (\<delta> u x) \<oplus> edge_dist_pair x t)"
      using RD(2) tL Dt by (auto simp: inv_distance_dp_def x_def)
    show ?thesis using P Dt DX[OF P(1)] by (auto simp: dist_pair_add_def edge_dist_pair_def)
  qed
  then show "x \<in> set (settled_order (fst X) u)" "distance (fst X) u t \<noteq> None"
    "fst (the (distance (fst X) u t)) = fst (the (distance (fst X) u x)) + w' x t" by auto
  show "distance (fst X) u x \<noteq> None" using DX \<open>x \<in> set (settled_order (fst X) u)\<close> by simp
qed

lemma deliver_dp_prog_spec:
  assumes W: "wf_dp (mem, spA, cA)" and j: "j < m'" and su: "es' ! j = (s, u)"
    and RS: "inv_row_dp (beta (mem, spA, cA)) s" and RU: "inv_row_dp (beta (mem, spA, cA)) u"
    and C: "t \<in> set (settled_order (alpha mem) u) \<or> (stack (alpha mem) u \<noteq> [] \<and> t = hd (stack (alpha mem) u))"
  shows "deliver_dp_prog n (mem, spA, cA) j s u t \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = deliver_dp j s u t (beta (mem, spA, cA)))
    (\<lambda>_. each_operation 540)"
proof -
  have sun: "s < n" "u < n" using es'_V[of s u] nth_mem[of j es'] j su by auto
  have tn: "t < n"
  proof -
    note RD = inv_row_dp_D[OF RU]
    show ?thesis using C
    proof
      assume "t \<in> set (settled_order (alpha mem) u)"
      then have "reachable u t" using RD(1) by (auto simp: inv_settled_order_def)
      then show ?thesis using reachable_V sun(2) by blast
    next
      assume "stack (alpha mem) u \<noteq> [] \<and> t = hd (stack (alpha mem) u)"
      then show ?thesis using Htop_lt[OF conjunct1[OF W[unfolded wf_dp_simps]]] by auto
    qed
  qed
  have su_e: "(s, u) \<in> set es'" using nth_mem[of j es'] j su by simp
  have wsu: "wt ! j = w' s u" using csr_weight_nth[OF j] es'_nth[OF j] su by simp
  note RDS = inv_row_dp_D[OF RS]
  have RS': "row_ok (alpha mem) s" using row_okI[OF RDS(1) RDS(2) sun(1)] by simp
  have Dx: "\<And>x. settled (alpha mem) s x \<Longrightarrow> distance (alpha mem) s x \<noteq> None"
    using settled_distance(2)[OF RS] by simp
  have C': "t \<in> set (settled_order (fst (beta (mem, spA, cA))) u) \<or> (stack (fst (beta (mem, spA, cA))) u \<noteq> [] \<and> t = hd (stack (fst (beta (mem, spA, cA))) u))"
    using C by simp
  have DE: "t \<noteq> u \<Longrightarrow> (parent (alpha mem) u t, t) \<in> set es'" using deliver_edge[OF RU C'] sun by simp
  have DW: "t \<noteq> u \<Longrightarrow> distance (alpha mem) u t \<noteq> None \<and> distance (alpha mem) u (parent (alpha mem) u t) \<noteq> None
      \<and> fst (the (distance (alpha mem) u t)) = fst (the (distance (alpha mem) u (parent (alpha mem) u t))) + w' (parent (alpha mem) u t) t"
    using deliver_weight[OF RU C'] sun by simp
  have pn: "t \<noteq> u \<Longrightarrow> parent (alpha mem) u t < n" using DE es'_V by blast
  show ?thesis
    unfolding deliver_dp_prog_def SPEC_def prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF eq_op_spec] gwp_SPEC_final[OF dist_weight_spec]
        gwp_SPEC_final[OF try_dp_prog_spec])
    using W j sun tn su_e wsu RS' Dx DE DW pn apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: deliver_dp_def)?\<close>)
    done
qed

lemma inv_row_dp_pointer[simp]: "inv_row_dp (st\<lparr>edge_pointer := P\<rparr>, a) v = inv_row_dp (st, a) v"
  by (simp add: inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def)

lemma deliver_dp_pointer[simp]: "edge_pointer (fst (deliver_dp j s u t Z)) = edge_pointer (fst Z)"
  using deliver_dp_eq[of j s u t Z] try_dp_frame(4) by metis

lemma dp_act_spec:
  assumes "well_formed_memory mem" "s < n" "s < length finA"
  shows "dp_act all mem finA mu s \<le> SPEC (\<lambda>r. r = (all \<or> (finA ! s = 0 \<and> length (settled_order (alpha mem) s) = mu)))
    (\<lambda>_. each_operation 16)"
  unfolding dp_act_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF is_active_spec])
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: )?\<close>)
  done

lemma ireport_dp_edge_prog_spec:
  assumes W: "wf_dp (mem, spA, cA)" and j: "j < m'" and src: "fst (es' ! j) = s"
    and IR: "inv_report_dp_on A j (beta (mem, spA, cA))" and As: "A s"
  shows "ireport_dp_edge_prog n (mem, spA, cA) s j \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = initial_report_dp_on A j (beta (mem, spA, cA)))
     (\<lambda>Y. each_operation (40 * (edge_pointer (fst (beta Y)) j - edge_pointer (alpha mem) j) + 664))"
proof -
  note D = inv_report_dp_on_D[OF IR]
  have ej: "es' ! j = (s, dst ! j)" using es'_nth[OF j] src by simp
  have sun: "s < n" "dst ! j < n" using es'_V[of s "dst ! j"] nth_mem[of j es'] j ej by auto
  have ptr: "edge_pointer (alpha mem) j \<le> length (settled_order (alpha mem) (dst ! j))"
    using D(6) j ej by (auto simp: inv_edge_pointer_def)
  have lenu: "length (settled_order (alpha mem) (dst ! j)) \<le> n"
    using length_settled_order_n[OF D(2)[OF sun(2)] sun(2)] by simp
  have RS: "inv_row_dp (alpha mem, \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>) s"
    "inv_row_dp (alpha mem, \<lparr>stack_pred = sp_of spA, cache = cache_of cA\<rparr>) (dst ! j)"
    using D(1) sun by (auto simp: beta_def)
  note SK = skip_settled_props[OF ptr, of s]
  have pn: "skip_settled (alpha mem) s (dst ! j) (edge_pointer (alpha mem) j) \<le> n" using SK(2) lenu by linarith
  show ?thesis
    unfolding ireport_dp_edge_prog_def SPEC_def prod.case less_op_def
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF skip_settled_prog_spec] gwp_SPEC_final[OF deliver_dp_prog_spec])
    using W j sun ptr pn ej RS apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(not_cost, (simp add: beta_def; fail))?\<close>)
    apply (all \<open>(post' simps: initial_report_dp_on_def Let_def ej As beta_def)?\<close>)
    done
qed

definition psiD :: "nat dp_state \<Rightarrow> nat" where
  "psiD X = 800 * Phi_settle (fst X) + 650 * Phi_scan_dp X + 100 * Phi_stack (fst X) + 40 * Phi_pointer (fst X)"

lemma psiD_ireport:
  assumes I: "inv_report_dp_on A j X" and j: "j < m'"
  shows "psiD (initial_report_dp_on A j X) + 40 * (edge_pointer (fst (initial_report_dp_on A j X)) j - edge_pointer (fst X) j)
    \<le> psiD X + 100"
proof -
  note D = inv_report_dp_on_D[OF I]
  have u: "snd (es' ! j) < n" "fst (es' ! j) < n" using es_nth_V[of j] j by auto
  have H: "stack_sorted_dp X (fst (es' ! j))" using inv_stack_dp_sorted D(4) u(2) by blast
  have len: "length (settled_order (fst X) (snd (es' ! j))) \<le> n" using length_settled_order_n[OF D(2)[OF u(1)] u(1)] .
  have j': "j < m" using j by simp
  note PH = initial_report_dp_on_Phi[where A = A, OF H D(6) len j']
  show ?thesis unfolding psiD_def using PH by linarith
qed

lemma ireport_dp_body_spec:
  assumes W: "wf_dp (mem, spA, cA)" and x: "x < n" and j: "off ! x \<le> j" "j < m'" and L: "length finA = n"
    and IR: "inv_report_dp_on A j (beta (mem, spA, cA))"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu))"
  shows "ireport_dp_body n all finA mu (x, j, mem, spA, cA) \<le> SPEC (\<lambda>(x', j', Y). wf_dp Y \<and>
        (if j < off ! Suc x \<and> A x then x' = x \<and> j' = Suc j \<and> beta Y = initial_report_dp_on A j (beta (mem, spA, cA))
         else if j < off ! Suc x then x' = Suc x \<and> j' = off ! Suc x \<and> Y = (mem, spA, cA)
         else x' = Suc x \<and> j' = j \<and> Y = (mem, spA, cA)))
     (\<lambda>(x', j', Y). each_operation (if j < off ! Suc x \<and> A x then 40 * (edge_pointer (fst (beta Y)) j - edge_pointer (alpha mem) j) + 700 else if j < off ! Suc x then 40 else 15))"
proof -
  have src: "j < off ! Suc x \<Longrightarrow> fst (es' ! j) = x" using edge_in_out[OF x j(1)] by simp
  have x1: "x + 1 < word_bound" "j + 1 < word_bound" using x n2_lt j(2) m_lt by simp_all
  have xL: "x < length finA" using x L by simp
  have W0: "well_formed_memory mem" using W by simp
  have Ax: "A x = (all \<or> (finA ! x = 0 \<and> length (settled_order (alpha mem) x) = mu))" using AA[OF x] .
  show ?thesis
  proof (cases "j < off ! Suc x")
    case True
    show ?thesis
      unfolding ireport_dp_body_def SPEC_def less_op_def prod.case
      apply (simp only: True simp_thms if_True)
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF dp_act_spec]
          gwp_SPEC_final[OF ireport_dp_edge_prog_spec[where A = A]])
      apply (all \<open>(not_cost, rule IR)?\<close>)
      using W W0 x j src x1 xL Ax True apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
      apply (all \<open>(clarsimp simp: nth_plus1)?\<close>)
      apply (all \<open>(auto simp: Ax; fail)?\<close>)
      apply (all \<open>(intro conjI impI)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
      apply (all \<open>(simp add: Ax; fail)?\<close>)
      done
  next
    case False
    show ?thesis
      unfolding ireport_dp_body_def SPEC_def less_op_def prod.case
      apply (simp only: False simp_thms if_False)
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF dp_act_spec]
          gwp_SPEC_final[OF ireport_dp_edge_prog_spec[where A = A]])
      using W W0 x j x1 xL False apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
      apply (all \<open>(clarsimp simp: nth_plus1)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
      done
  qed
qed

lemma fold_id_on: "(\<And>e st. e \<in> set l \<Longrightarrow> f e st = st) \<Longrightarrow> fold f l st = st"
  by (induction l arbitrary: st) auto

lemma inv_report_dp_on_skip:
  assumes I: "inv_report_dp_on A j X" and k: "j \<le> k" "k \<le> m'"
    and F: "\<And>e. j \<le> e \<Longrightarrow> e < k \<Longrightarrow> initial_report_dp_on A e X = X"
  shows "inv_report_dp_on A k X"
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
    have IH: "inv_report_dp_on A k X" by (rule Suc.IH) (use Suc.prems False in auto)
    have "inv_report_dp_on A (Suc k) (initial_report_dp_on A k X)" by (rule initial_report_dp_on_inv[OF IH]) (use Suc.prems in simp)
    then show ?thesis using Suc.prems(3)[of k] False Suc.prems(1) by simp
  qed
qed

text \<open>The Report skips the row of an inactive source.\<close>
lemma initial_report_dp_on_row:
  assumes x: "x < n" and nA: "\<not> A x" and e: "off ! x \<le> e" "e < off ! Suc x"
  shows "initial_report_dp_on A e X = X"
proof -
  have "fst (es' ! e) = x" using edge_in_out[OF x e] by simp
  then show ?thesis using nA by (simp add: initial_report_dp_on_def)
qed

lemma ireport_dp_loop_spec:
  assumes W: "wf_dp X0" and IR: "inv_report_dp_on A 0 (beta X0)" and L: "length finA = n" and mm: "mm = m'"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta X0)) v) = mu))"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, X). less_op j mm) (ireport_dp_body n all finA mu) (0, 0, X0)
    \<le> SPEC (\<lambda>(x, j, Y). wf_dp Y \<and> beta Y = fold (initial_report_dp_on A) [0..<m'] (beta X0)
         \<and> psiD (beta Y) \<le> psiD (beta X0) + 810 * m' + 30 * n)
       (\<lambda>(x, j, Y). each_operation (810 * m' + 30 * n + psiD (beta X0) - psiD (beta Y) + 3))"
proof -
  have m0: "0 < m' \<Longrightarrow> 0 < n" using off_n off_0 by (cases n) auto
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(x, j, Y). wf_dp Y \<and> x \<le> n \<and> (j < m' \<longrightarrow> x < n) \<and> off ! x \<le> j \<and> j \<le> m'
                \<and> beta Y = fold (initial_report_dp_on A) [0..<j] (beta X0) \<and> inv_report_dp_on A j (beta Y)"
          and E = "\<lambda>(x, j, Y). 810 * (m' - j) + 30 * (n - x) + psiD (beta Y)"
          and B = "\<lambda>(x, j, Y). j < m'" and cb = 1
          and cf = "\<lambda>(x, j, Y) (x', j', Y'). if j < off ! Suc x \<and> A x then 40 * (edge_pointer (fst (beta Y')) j - edge_pointer (fst (beta Y)) j) + 700 else if j < off ! Suc x then 40 else 15"]])
    subgoal using W IR m0 off_0 by simp
    subgoal for st by (cases st) (simp only: prod.case mm, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain x j mem spA cA where st: "st = (x, j, mem, spA, cA)" by (metis prod.collapse)
      have I: "wf_dp (mem, spA, cA)" "x < n" "off ! x \<le> j" "j < m'"
        "beta (mem, spA, cA) = fold (initial_report_dp_on A) [0..<j] (beta X0)" "inv_report_dp_on A j (beta (mem, spA, cA))"
        using p st by auto
      have adv: "off ! Suc x \<le> j \<Longrightarrow> Suc x < n" using I(2,4) off_n by (cases "Suc x = n") auto
      have so: "settled_order (alpha mem) = settled_order (fst (beta X0))"
        using arg_cong[OF I(5), of "\<lambda>Z. settled_order (fst Z)"] by (simp add: fold_initial_report_dp_on_frame)
      have AAr: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu))"
        using AA so by simp
      have inv: "inv_report_dp_on A (Suc j) (initial_report_dp_on A j (beta (mem, spA, cA)))"
        by (rule initial_report_dp_on_inv[OF I(6)]) (use I(4) in simp)
      note ps = psiD_ireport[OF I(6) I(4)]
      have upt: "fold (initial_report_dp_on A) [0..<Suc j] (beta X0) = initial_report_dp_on A j (beta (mem, spA, cA))" using I(5) by simp
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF ireport_dp_body_spec[OF I(1-4) L I(6)]])
         apply (rule AAr, assumption)
        subgoal premises q for z
        proof -
          obtain x' j' Y where z: "z = (x', j', Y)" by (metis prod.collapse)
          show ?thesis
          proof (cases "j < off ! Suc x \<and> A x")
            case True
            have Q: "wf_dp Y" "x' = x" "j' = Suc j" "beta Y = initial_report_dp_on A j (beta (mem, spA, cA))" using q z True by auto
            have ar: "m' - j = Suc (m' - Suc j)" using I(4) by simp
            have ar2: "40 * (edge_pointer (fst (beta Y)) j - edge_pointer (alpha mem) j) + 700 + 1 + 2
                + (810 * (m' - Suc j) + 30 * (n - x) + psiD (beta Y)) \<le> 810 * (m' - j) + 30 * (n - x) + psiD (beta (mem, spA, cA))"
              using ps[unfolded beta_simps(1)] ar unfolding Q(4) by linarith
            have fold': "beta Y = fold (initial_report_dp_on A) [0..<Suc j] (beta X0)" using Q(4) upt by simp
            show ?thesis using Q True ar2 fold' inv I(1-4) by (auto simp: z)
          next
            case nA: False
            show ?thesis
            proof (cases "j < off ! Suc x")
              case True
              have nAx: "\<not> A x" using nA True by simp
              have Q: "wf_dp Y" "x' = Suc x" "j' = off ! Suc x" "Y = (mem, spA, cA)" using q z nA True by auto
              have hm: "off ! Suc x \<le> m'" using off_le_m[of "Suc x"] I(2) by simp
              have row: "\<And>e Z. j \<le> e \<Longrightarrow> e < off ! Suc x \<Longrightarrow> initial_report_dp_on A e Z = Z"
                by (rule initial_report_dp_on_row[where A = A, OF I(2) nAx]) (use I(3) in auto)
              have F: "fold (initial_report_dp_on A) [0..<off ! Suc x] (beta X0) = beta (mem, spA, cA)"
              proof -
                have "[0..<off ! Suc x] = [0..<j] @ [j..<off ! Suc x]" using True upt_add_eq_append[of 0 j "off ! Suc x - j"] by simp
                then show ?thesis using I(5) fold_id_on[of "[j..<off ! Suc x]" "initial_report_dp_on A"] row by simp
              qed
              have IV: "inv_report_dp_on A (off ! Suc x) (beta (mem, spA, cA))"
                by (rule inv_report_dp_on_skip[OF I(6)]) (use True hm row in auto)
              have nx: "off ! Suc x < m' \<Longrightarrow> Suc x < n" using off_n I(2) by (cases "Suc x = n") auto
              have ar: "40 + 1 + 2 + (810 * (m' - off ! Suc x) + 30 * (n - Suc x) + psiD (beta (mem, spA, cA)))
                  \<le> 810 * (m' - j) + 30 * (n - x) + psiD (beta (mem, spA, cA))"
                using True hm I(2) by linarith
              show ?thesis using Q nA True F IV nx hm ar I(1,2) by (auto simp: z)
            next
              case False
              have Q: "x' = Suc x" "j' = j" "Y = (mem, spA, cA)" using q z False by auto
              show ?thesis using Q False adv I by (auto simp: z)
            qed
          qed
        qed
        done
    qed
    subgoal by (auto split: prod.splits intro!: each_operation_mono)
    done
qed

lemma ireport_dp_prog_spec:
  assumes W: "wf_dp X0" and IR: "inv_report_dp_on A 0 (beta X0)" and L: "length finA = n" and mm: "mm = m'"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta X0)) v) = mu))"
  shows "ireport_dp_prog n mm all finA mu X0 \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = fold (initial_report_dp_on A) [0..<m'] (beta X0)
         \<and> psiD (beta Y) \<le> psiD (beta X0) + 810 * m' + 30 * n)
       (\<lambda>Y. each_operation (810 * m' + 30 * n + psiD (beta X0) - psiD (beta Y) + 5))"
  unfolding ireport_dp_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF ireport_dp_loop_spec[OF W IR L mm AA]] gwp_case_prod)
  apply (all \<open>(clarsimp)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  done

subsection \<open>Additional Report\<close>

lemma fold_try_dp_frame:
  "settled (fst (fold (\<lambda>s. try_dp s x t e) ss X)) = settled (fst X)"
  "settled_order (fst (fold (\<lambda>s. try_dp s x t e) ss X)) = settled_order (fst X)"
  "sources_via (fst (fold (\<lambda>s. try_dp s x t e) ss X)) = sources_via (fst X)"
  by (induction ss arbitrary: X) (simp_all add: try_dp_frame)

lemma fold_try_dp_inv:
  assumes "\<And>v. v < n \<Longrightarrow> inv_row_dp X v" "inv_cache X" "inv_queue_dp X" "(x, t) \<in> set es'" "set ss \<subseteq> {..<n}"
  shows "(\<forall>v<n. inv_row_dp (fold (\<lambda>s. try_dp s x t None) ss X) v) \<and> inv_cache (fold (\<lambda>s. try_dp s x t None) ss X)
    \<and> inv_queue_dp (fold (\<lambda>s. try_dp s x t None) ss X)"
  using assms
proof (induction ss arbitrary: X)
  case Nil then show ?case by simp
next
  case (Cons a ss)
  have an: "a < n" using Cons.prems(5) by simp
  note TI = try_dp_inv[OF Cons.prems(1-3) an Cons.prems(4), of None]
  show ?case using Cons.IH[of "try_dp a x t None X"] TI Cons.prems(4,5) by (simp add: try_edge_ok_def)
qed

lemma try_dp_prog_spec':
  assumes W: "wf_dp (mem, spA, cA)" and sxt: "s < n" "x < n" "t < n" and e: "ce \<Longrightarrow> e < m'"
    and xt: "(x, t) \<in> set es'" and w: "w = w' x t" and R: "row_ok (alpha mem) s"
    and Dx: "settled (alpha mem) s x \<Longrightarrow> distance (alpha mem) s x \<noteq> None"
  shows "try_dp_prog n (mem, spA, cA) s x t ce e w \<le> SPEC (\<lambda>Y. wf_dp Y
      \<and> beta Y = try_dp s x t (if ce then Some e else None) (beta (mem, spA, cA))
      \<and> sources_via (fst (beta Y)) = sources_via (alpha mem) \<and> settled_order (fst (beta Y)) = settled_order (alpha mem))
    (\<lambda>_. each_operation 500)"
proof -
  note F = try_dp_frame(2,3)[of s x t "if ce then Some e else None" "beta (mem, spA, cA)"]
  show ?thesis
    apply (rule SPEC_conseq[OF try_dp_prog_spec[OF assms]])
    using F by auto
qed

lemma scan_dp_body_spec:
  assumes W: "wf_dp (mem, spA, cA)" and xut: "x < n" "u < n" "t < n" and C: "sources_via (alpha mem) x u = ys1 @ s # ys2"
    and c: "c = Suc s" and k: "k < n" and L: "length finA = n"
    and xt: "(x, t) \<in> set es'" and w: "w = w' x t" and R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (beta (mem, spA, cA)) v"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu))"
  shows "scan_dp_body n all finA mu x u t w (k, c, mem, spA, cA) \<le> SPEC (\<lambda>(k', c', Y). k' = Suc k
      \<and> c' = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)
      \<and> wf_dp Y \<and> beta Y = (if A s then try_dp s x t None (beta (mem, spA, cA)) else beta (mem, spA, cA))) (\<lambda>_. each_operation 540)"
proof -
  have s: "s < n" using C_range[OF conjunct1[OF W[unfolded wf_dp_simps]] xut(1,2)] C by auto
  have sL: "s < length finA" using s L by simp
  note RD = inv_row_dp_D[OF R[OF s]]
  have RS: "row_ok (alpha mem) s" using row_okI[OF RD(1) RD(2) s] by simp
  have Dx: "settled (alpha mem) s x \<Longrightarrow> distance (alpha mem) s x \<noteq> None" using settled_distance(2)[OF R[OF s]] by simp
  show ?thesis
    unfolding scan_dp_body_def SPEC_def arith_defs prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF dp_act_spec] gwp_SPEC_final[OF try_dp_prog_spec']
        gwp_SPEC_final[OF read_sources_via_next_spec[where u = u and ?ys1.0 = ys1 and ?ys2.0 = ys2]] gwp_case_prod)
    using W xut s sL k n2_lt C c xt w RS Dx apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp)?\<close>)
    apply (all \<open>(auto simp: AA[OF s]; fail)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
qed

lemma scan_dp_loop_spec:
  assumes W: "wf_dp X0" and xut: "x < n" "u < n" "t < n"
    and c: "c = (case sources_via (fst (beta X0)) x u of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" and L: "length finA = n"
    and xt: "(x, t) \<in> set es'" and w: "w = w' x t"
    and R: "\<And>v. v < n \<Longrightarrow> inv_row_dp (beta X0) v" and IC: "inv_cache (beta X0)" and IQ: "inv_queue_dp (beta X0)"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta X0)) v) = mu))"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, X). less_op 0 c) (scan_dp_body n all finA mu x u t w) (0, c, X0)
    \<le> SPEC (\<lambda>(k, c, Y). wf_dp Y \<and> beta Y = fold (\<lambda>s. try_dp s x t None) (filter A (sources_via (fst (beta X0)) x u)) (beta X0))
        (\<lambda>_. each_operation (550 * length (sources_via (fst (beta X0)) x u) + 3))"
proof -
  obtain mem0 spA0 cA0 where X0: "X0 = (mem0, spA0, cA0)" by (metis prod.collapse)
  define C where "C = sources_via (alpha mem0) x u"
  have W0: "well_formed_memory mem0" using W by (simp add: X0)
  have Cn: "length C \<le> n" using C_len_le[OF W0 xut(1,2)] by (simp add: C_def)
  have Cr: "set C \<subseteq> {..<n}" using C_range[OF W0 xut(1,2)] by (simp add: C_def)
  define enc :: "nat list \<Rightarrow> nat" where "enc xs = (case xs of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" for xs
  define F where "F l = fold (\<lambda>s. try_dp s x t None) (filter A l) (beta X0)" for l
  have FI: "(\<forall>v<n. inv_row_dp (F l) v) \<and> inv_cache (F l) \<and> inv_queue_dp (F l)" if "set l \<subseteq> {..<n}" for l
    unfolding F_def by (rule fold_try_dp_inv[OF R IC IQ xt]) (use that in auto)
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(k, c, Y). wf_dp Y \<and> k \<le> length C \<and> c = enc (drop k C) \<and> beta Y = F (take k C)"
          and E = "\<lambda>(k, c, Y). 550 * (length C - k)" and B = "\<lambda>(k, c, Y). 0 < c" and cb = 1 and cf = "\<lambda>_ _. 540"]])
    subgoal using W c by (simp add: C_def enc_def F_def X0)
    subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain k c r spA cA where st: "st = (k, c, r, spA, cA)" by (metis prod.collapse)
      have I: "wf_dp (r, spA, cA)" "k \<le> length C" "c = enc (drop k C)" "beta (r, spA, cA) = F (take k C)" "0 < c"
        using p st by auto
      have kC: "k < length C"
      proof (rule ccontr)
        assume "\<not> k < length C"
        then have "drop k C = []" by simp
        then show False using I(3,5) by (simp add: enc_def)
      qed
      have dr: "drop k C = C ! k # drop (Suc k) C" using kC by (simp add: Cons_nth_drop_Suc)
      have tkr: "set (take k C) \<subseteq> {..<n}" using order_trans[OF set_take_subset Cr] .
      have svr: "sources_via (alpha r) x u = C"
        using arg_cong[OF I(4), of "\<lambda>Z. sources_via (fst Z)"] fold_try_dp_frame(3) by (simp add: F_def C_def X0)
      have spl: "sources_via (alpha r) x u = take k C @ C ! k # drop (Suc k) C"
        using svr dr by (metis append_take_drop_id)
      have ck: "c = Suc (C ! k)" using I(3) dr by (simp add: enc_def)
      have kn: "k < n" using kC Cn by simp
      have sor: "settled_order (alpha r) = settled_order (fst (beta X0))"
        using arg_cong[OF I(4), of "\<lambda>Z. settled_order (fst Z)"] fold_try_dp_frame(2) by (simp add: F_def)
      have AAr: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (alpha r) v) = mu))"
        using AA sor by simp
      have Rr: "\<And>v. v < n \<Longrightarrow> inv_row_dp (beta (r, spA, cA)) v" using FI[OF tkr] I(4) by simp
      have tk: "take (Suc k) C = take k C @ [C ! k]" using kC by (simp add: take_Suc_conv_app_nth)
      have Fs: "F (take (Suc k) C) = (if A (C ! k) then try_dp (C ! k) x t None (F (take k C)) else F (take k C))"
        unfolding tk F_def by simp
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF scan_dp_body_spec[OF I(1) xut spl ck kn L xt w Rr AAr]])
        using I kC Fs by (auto simp: enc_def split: prod.splits)
    qed
    subgoal by (auto simp: enc_def C_def F_def X0 split: prod.splits list.splits intro!: each_operation_mono)
    done
qed

lemma areport_dp_step_spec:
  assumes W: "wf_dp (mem, spA, cA)" and IR: "inv_report_dp_on A m' (beta (mem, spA, cA))" and Q: "queue (alpha mem) \<noteq> []"
    and L: "length finA = n" and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu))"
  shows "areport_dp_step_prog n all finA mu (mem, spA, cA) \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = additional_report_step_dp_on A (beta (mem, spA, cA)))
     (\<lambda>_. each_operation (550 * length (sources_via (alpha mem) (parent (alpha mem) (hd (queue (alpha mem))) (hd (stack (alpha mem) (hd (queue (alpha mem))))))
        (hd (queue (alpha mem)))) + 100))"
proof -
  define u where "u = hd (queue (alpha mem))"
  define t where "t = hd (stack (alpha mem) u)"
  define x where "x = parent (alpha mem) u t"
  note D = inv_report_dp_on_D[OF IR]
  have W0: "well_formed_memory mem" using W by simp
  have u: "u < n" "stack (alpha mem) u \<noteq> []" using D(9) Q by (auto simp: inv_queue_dp_def u_def Let_def)
  have tn: "t < n" using Htop_lt[OF W0 u(2)] by (simp add: t_def)
  note RU = D(1)[OF u(1)]
  note RUD = inv_row_dp_D[OF RU]
  have ns: "\<not> settled (alpha mem) u t" using RUD(3) u(2) by (simp add: inv_stack_dp_def Let_def t_def)
  have tu: "t \<noteq> u" using ns RUD(5) inv_settled_order_settled[OF RUD(1)] by auto
  have Cd: "t \<in> set (settled_order (fst (beta (mem, spA, cA))) u) \<or> (stack (fst (beta (mem, spA, cA))) u \<noteq> [] \<and> t = hd (stack (fst (beta (mem, spA, cA))) u))"
    using u(2) by (simp add: t_def)
  have xt: "(x, t) \<in> set es'" using deliver_edge[OF RU Cd tu u(1)] by (simp add: x_def)
  have xn: "x < n" using es'_V xt by blast
  note DW = deliver_weight[OF RU Cd tu u(1)]
  have DW': "distance (alpha mem) u t \<noteq> None" "distance (alpha mem) u x \<noteq> None"
    "fst (the (distance (alpha mem) u t)) = fst (the (distance (alpha mem) u x)) + w' x t"
    using DW by (simp_all add: x_def)
  define Z1 where "Z1 = ((alpha mem)\<lparr>queue := tl (queue (alpha mem))\<rparr>, snd (beta (mem, spA, cA)))"
  have RZ: "\<And>v. v < n \<Longrightarrow> inv_row_dp Z1 v" "inv_cache Z1" "inv_queue_dp Z1"
  proof -
    fix v assume v: "v < n"
    have "inv_row_dp Z1 v \<longleftrightarrow> inv_row_dp (beta (mem, spA, cA)) v"
      unfolding inv_row_dp_def inv_settled_order_def inv_distance_dp_def inv_stack_dp_def Let_def by (simp add: Z1_def beta_def)
    then show "inv_row_dp Z1 v" using D(1)[OF v] by simp
  next
    show "inv_cache Z1" using D(8) unfolding inv_cache_def Let_def by (simp add: Z1_def beta_def)
    have tlsub: "set (tl (queue (alpha mem))) \<subseteq> set (queue (alpha mem))" by (cases "queue (alpha mem)") auto
    show "inv_queue_dp Z1" using D(9) tlsub by (auto simp: inv_queue_dp_def Z1_def beta_def Let_def distinct_tl)
  qed
  have res: "additional_report_step_dp_on A (beta (mem, spA, cA)) = fold (\<lambda>s. try_dp s x t None) (filter A (sources_via (alpha mem) x u)) Z1"
    by (simp add: additional_report_step_dp_on_def beta_def Let_def u_def t_def x_def Z1_def)
  have bZ: "alpha r = (alpha mem)\<lparr>queue := tl (queue (alpha mem))\<rparr> \<Longrightarrow> beta (r, spA, cA) = Z1" for r
    by (simp add: Z1_def beta_def)
  have RZ': "\<And>v. v < n \<Longrightarrow> inv_row_dp (beta (r, spA, cA)) v" "inv_cache (beta (r, spA, cA))" "inv_queue_dp (beta (r, spA, cA))"
    if "alpha r = (alpha mem)\<lparr>queue := tl (queue (alpha mem))\<rparr>" for r
    using RZ that by (simp_all add: Z1_def beta_def)
  show ?thesis
    unfolding areport_dp_step_prog_def SPEC_def prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF queue_pop_a] gwp_SPEC_final[OF dist_weight_spec]
        gwp_SPEC_final[OF scan_dp_loop_spec[where A = A]] gwp_case_prod)
    apply (all \<open>(not_cost, rule L)?\<close>)
    using W Q u tn xn xt DW' RZ' AA apply (all \<open>(not_cost, (simp add: u_def[symmetric] t_def[symmetric] x_def[symmetric]; fail))?\<close>)
    apply (all \<open>(post' simps: u_def[symmetric] t_def[symmetric] x_def[symmetric] res bZ)?\<close>)
    apply (all \<open>(post' simps: u_def[symmetric] t_def[symmetric] x_def[symmetric] res bZ Z1_def)?\<close>)
    done
qed

lemma queue_nonempty_dp_spec: "wf_dp X \<Longrightarrow> queue_nonempty_dp X \<le> SPEC (\<lambda>b. b = (queue (fst (beta X)) \<noteq> [])) (\<lambda>_. each_operation 12)"
  by (cases X) (simp add: queue_nonempty_dp_def queue_nonempty_spec)

lemma psiD_pop:
  assumes I: "inv_report_dp_on A m' X" and Q: "queue (fst X) \<noteq> []"
  shows "psiD (additional_report_step_dp_on A X) + 550 * length (sources_via (fst X) (parent (fst X) (hd (queue (fst X)))
      (hd (stack (fst X) (hd (queue (fst X)))))) (hd (queue (fst X)))) + 650 \<le> psiD X"
  using additional_report_step_dp_on_Phi'[OF I[unfolded m_eq[symmetric]] Q] unfolding psiD_def by linarith

lemma pop_all_dp_spec:
  assumes W: "wf_dp X0" and IR: "inv_report_dp_on A m' (beta X0)" and L: "length finA = n"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta X0)) v) = mu))"
  shows "pop_all_dp_prog n all finA mu X0 \<le> SPEC (\<lambda>Y. wf_dp Y
       \<and> beta Y = while (\<lambda>X. queue (fst X) \<noteq> []) (additional_report_step_dp_on A) (beta X0) \<and> psiD (beta Y) \<le> psiD (beta X0))
     (\<lambda>Y. each_operation (psiD (beta X0) - psiD (beta Y) + 14))"
  unfolding pop_all_dp_prog_def
  apply (rule SPEC_conseq[OF while_each_operation[where I = "\<lambda>Y. wf_dp Y \<and> inv_report_dp_on A m' (beta Y)
        \<and> settled_order (fst (beta Y)) = settled_order (fst (beta X0))
        \<and> while (\<lambda>X. queue (fst X) \<noteq> []) (additional_report_step_dp_on A) (beta Y) = while (\<lambda>X. queue (fst X) \<noteq> []) (additional_report_step_dp_on A) (beta X0)"
        and E = "\<lambda>Y. psiD (beta Y)" and B = "\<lambda>Y. queue (fst (beta Y)) \<noteq> []" and cb = 12
        and cf = "\<lambda>Y _. 550 * length (sources_via (fst (beta Y)) (parent (fst (beta Y)) (hd (queue (fst (beta Y)))) (hd (stack (fst (beta Y)) (hd (queue (fst (beta Y)))))))
           (hd (queue (fst (beta Y))))) + 100"]])
  subgoal using W IR by simp
  subgoal for Y by (simp add: queue_nonempty_dp_spec)
  subgoal premises p for Y
  proof -
    obtain mem spA cA where Y: "Y = (mem, spA, cA)" by (metis prod.collapse)
    have I: "wf_dp (mem, spA, cA)" "inv_report_dp_on A m' (beta (mem, spA, cA))" "settled_order (alpha mem) = settled_order (fst (beta X0))"
      "queue (alpha mem) \<noteq> []" using p Y by auto
    have AAr: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu))" using AA I(3) by simp
    have Q': "queue (fst (beta (mem, spA, cA))) \<noteq> []" using I(4) by simp
    note ps = psiD_pop[OF I(2) Q']
    have inv: "inv_report_dp_on A m' (additional_report_step_dp_on A (beta (mem, spA, cA)))"
      using additional_report_step_dp_on_inv[OF I(2)[unfolded m_eq[symmetric]] Q'] by simp
    have fr: "settled_order (fst (additional_report_step_dp_on A (beta (mem, spA, cA)))) = settled_order (alpha mem)"
      by (simp add: additional_report_step_dp_on_def beta_def Let_def fold_try_dp_frame)
    have wh: "while (\<lambda>X. queue (fst X) \<noteq> []) (additional_report_step_dp_on A) (additional_report_step_dp_on A (beta (mem, spA, cA)))
        = while (\<lambda>X. queue (fst X) \<noteq> []) (additional_report_step_dp_on A) (beta (mem, spA, cA))"
      using Q' by (subst (2) while_unfold) simp
    show ?thesis unfolding Y
      apply (rule SPEC_conseq[OF areport_dp_step_spec[OF I(1,2,4) L AAr]])
      using p Y inv ps wh fr I(3) by auto
  qed
  subgoal premises p for Y
  proof -
    have "while (\<lambda>X. queue (fst X) \<noteq> []) (additional_report_step_dp_on A) (beta Y) = beta Y" using p by (subst while_unfold) simp
    then show ?thesis using p by (auto intro!: each_operation_mono)
  qed
  done

subsection \<open>Run, the rounds, and initialization\<close>

lemma settle_dp_prog_spec:
  assumes "well_formed_memory mem" "s < n" "x < n" "length (settled_order (alpha mem) s) < n"
    "\<And>u'. s \<noteq> x \<Longrightarrow> u' < n \<Longrightarrow> s \<notin> set (sources_via (alpha mem) x u')"
  shows "settle_dp_prog n mem s x \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = settle_dp s x (alpha mem))
     (\<lambda>r. each_operation (100 * (length (stack (alpha mem) s) - length (stack (alpha r) s)) + 110))"
  unfolding settle_dp_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF settle_mark_prog_spec] gwp_SPEC_final[OF pop_settled_prog_spec])
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: settle_dp_def settle_mark_def)?\<close>)
  done

lemma run_dp_pre:
  assumes R: "inv_row_dp (st, a) i" and SV: "inv_sources_via st" and i: "i < n" and H: "stack st i \<noteq> []"
  defines "x \<equiv> hd (stack st i)"
  shows "\<not> settled st i x" "length (settled_order st i) < n" "\<And>u. i \<noteq> x \<Longrightarrow> i \<notin> set (sources_via st x u)"
proof -
  note RD = inv_row_dp_D[OF R]
  show ns: "\<not> settled st i x" using RD(3) H by (simp add: inv_stack_dp_def Let_def x_def)
  have xL: "x \<notin> set (settled_order st i)" using ns inv_settled_order_settled[OF RD(1)] by simp
  have D: "distance st i x \<noteq> None" using RD(3) H ns by (cases "stack st i") (auto simp: inv_stack_dp_def Let_def x_def)
  have rx: "reachable i x" using distance_dp_lower(1)[OF RD(1) RD(2)] xL D by simp
  have sub: "set (settled_order st i) \<subset> reachable_set i" using RD(1) xL rx by (auto simp: inv_settled_order_def)
  have "length (settled_order st i) = card (set (settled_order st i))" using inv_settled_order_card[OF RD(1)] by simp
  also have "\<dots> < card (reachable_set i)" by (rule psubset_card_mono[OF finite_reachable_set sub])
  also have "\<dots> \<le> n" by (rule card_reachable_set_le[OF i])
  finally show "length (settled_order st i) < n" .
  show "\<And>u. i \<noteq> x \<Longrightarrow> i \<notin> set (sources_via st x u)"
    using SV xL by (auto simp: inv_sources_via_def)
qed

lemma run_dp_body_spec:
  assumes W: "well_formed_memory mem" and i: "i < n" and R: "inv_row_dp (alpha mem, a) i" and SV: "inv_sources_via (alpha mem)"
  shows "run_dp_body n (i, mem) \<le> SPEC (\<lambda>(i', r). i' = Suc i \<and> well_formed_memory r \<and> (alpha r, a) = run_source_dp i (alpha mem, a))
     (\<lambda>(i', r). each_operation (if stack (alpha mem) i = [] then 15 else 100 * (length (stack (alpha mem) i) - length (stack (alpha r) i)) + 140))"
proof -
  have P: "stack (alpha mem) i \<noteq> [] \<Longrightarrow> \<not> settled (alpha mem) i (hd (stack (alpha mem) i)) \<and> length (settled_order (alpha mem) i) < n
      \<and> (\<forall>u. i \<noteq> hd (stack (alpha mem) i) \<longrightarrow> i \<notin> set (sources_via (alpha mem) (hd (stack (alpha mem) i)) u))"
    using run_dp_pre[OF R SV i] by blast
  have i1: "i + 1 < word_bound" using i n2_lt by simp
  show ?thesis
    unfolding run_dp_body_def SPEC_def prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF settle_dp_prog_spec] gwp_SPEC_final[OF add_op_spec])
    using W i i1 P Htop_lt[OF W] apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: run_source_dp_def)?\<close>)
    done
qed

lemma psiD_settle:
  assumes "i < n" "x < n" "\<not> settled st i x" "queue st = []"
  shows "psiD (settle_dp i x st, a) + 100 * (length (stack st i) - length (stack (settle_dp i x st) i)) + 800 \<le> psiD (st, a)"
  using Phi_settle_settle_dp[OF assms(1-3)] Phi_stack_settle_dp[OF assms(1), of x st] Phi_scan_dp_settle_dp[OF assms(4), of i x a]
    Phi_pointer_settle_dp[of i x st]
  unfolding psiD_def by simp

lemma run_dp_loop_spec:
  assumes W: "well_formed_memory mem" and RC: "inv_report_dp_on (\<lambda>v. v < n) m' (alpha mem, a)" "queue (alpha mem) = []"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem). less_op i n) (run_dp_body n) (0, mem)
    \<le> SPEC (\<lambda>(i, r). well_formed_memory r \<and> (alpha r, a) = fold run_source_dp [0..<n] (alpha mem, a) \<and> psiD (alpha r, a) \<le> psiD (alpha mem, a) + 30 * n)
       (\<lambda>(i, r). each_operation (30 * n + psiD (alpha mem, a) - psiD (alpha r, a) + 3))"
proof -
  have RC': "inv_report_dp_on (\<lambda>v. v < n) m (alpha mem, a)" "queue (fst (alpha mem, a)) = []" using RC by simp_all
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(i, r). well_formed_memory r \<and> i \<le> n \<and> (alpha r, a) = fold run_source_dp [0..<i] (alpha mem, a)
             \<and> run_inv_dp (alpha mem, a) i (alpha r, a)"
          and E = "\<lambda>(i, r). 30 * (n - i) + psiD (alpha r, a)" and B = "\<lambda>(i, r). i < n" and cb = 1
          and cf = "\<lambda>(i, r) (i', r'). if stack (alpha r) i = [] then 15 else 100 * (length (stack (alpha r) i) - length (stack (alpha r') i)) + 140"]])
    subgoal using W run_inv_dp_0[OF RC'] by simp
    subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain i r where st: "st = (i, r)" by (cases st)
      have I: "well_formed_memory r" "i < n" "(alpha r, a) = fold run_source_dp [0..<i] (alpha mem, a)"
        "run_inv_dp (alpha mem, a) i (alpha r, a)" using p st by auto
      have J: "\<forall>v<n. inv_row_dp (alpha r, a) v" "inv_sources_via (alpha r)" "queue (alpha r) = []"
        using I(4) by (simp_all add: run_inv_dp_def)
      have nx: "run_inv_dp (alpha mem, a) (Suc i) (run_source_dp i (alpha r, a))" by (rule run_inv_dp_step[OF RC' I(4) I(2)])
      have ps: "stack (alpha r) i \<noteq> [] \<Longrightarrow> psiD (settle_dp i (hd (stack (alpha r) i)) (alpha r), a)
          + 100 * (length (stack (alpha r) i) - length (stack (settle_dp i (hd (stack (alpha r) i)) (alpha r)) i)) + 800 \<le> psiD (alpha r, a)"
        using psiD_settle[OF I(2) Htop_lt[OF I(1)] run_dp_pre(1)[OF J(1)[rule_format, OF I(2)] J(2) I(2)] J(3)] by simp
      have ni: "n - i = Suc (n - Suc i)" using I(2) by simp
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF run_dp_body_spec[OF I(1) I(2) J(1)[rule_format, OF I(2)] J(2)]])
        subgoal premises q for z
        proof -
          obtain i' b where z: "z = (i', b)" by (cases z)
          have Q: "i' = Suc i" "well_formed_memory b" "(alpha b, a) = run_source_dp i (alpha r, a)" using q z by auto
          have inv': "(alpha b, a) = fold run_source_dp [0..<Suc i] (alpha mem, a)" using Q(3) I(3) by simp
          have rinv: "run_inv_dp (alpha mem, a) (Suc i) (alpha b, a)" using nx Q(3) by simp
          show ?thesis
          proof (cases "stack (alpha r) i = []")
            case True
            have ab: "alpha b = alpha r" using Q(3) True by (simp add: run_source_dp_def)
            have c: "15 + 1 + 2 + (30 * (n - Suc i) + psiD (alpha b, a)) \<le> 30 * (n - i) + psiD (alpha r, a)"
              using ni unfolding ab by linarith
            show ?thesis unfolding z prod.case Q(1) using Q(2) inv' rinv c I(2) True
              by (intro conjI; (assumption | simp))
          next
            case False
            have ab: "alpha b = settle_dp i (hd (stack (alpha r) i)) (alpha r)" using Q(3) False by (simp add: run_source_dp_def)
            have c: "100 * (length (stack (alpha r) i) - length (stack (alpha b) i)) + 140 + 1 + 2 + (30 * (n - Suc i) + psiD (alpha b, a))
                \<le> 30 * (n - i) + psiD (alpha r, a)" using ps[OF False] ni unfolding ab by linarith
            show ?thesis unfolding z prod.case Q(1) using Q(2) inv' rinv c I(2) False
              by (intro conjI; (assumption | simp))
          qed
        qed
        done
    qed
    subgoal by (auto intro!: each_operation_mono)
    done
qed

lemma run_dp_prog_spec:
  assumes W: "well_formed_memory mem" and RC: "inv_report_dp_on (\<lambda>v. v < n) m' (alpha mem, a)" "queue (alpha mem) = []"
  shows "run_dp_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> (alpha r, a) = fold run_source_dp [0..<n] (alpha mem, a)
       \<and> psiD (alpha r, a) \<le> psiD (alpha mem, a) + 30 * n) (\<lambda>r. each_operation (30 * n + psiD (alpha mem, a) - psiD (alpha r, a) + 5))"
  unfolding run_dp_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF run_dp_loop_spec[OF W RC]] gwp_case_prod)
  apply (all \<open>(clarsimp)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  done

lemma report_dp_prog_spec:
  assumes W: "wf_dp X" and IR: "inv_report_dp_on A 0 (beta X)" and L: "length finA = n" and mm: "mm = m'"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (fst (beta X)) v) = mu))"
  shows "report_dp_prog n mm all finA mu X \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = report_dp_on A (beta X)
       \<and> psiD (beta Y) \<le> psiD (beta X) + 810 * m' + 30 * n)
     (\<lambda>Y. each_operation (810 * m' + 30 * n + psiD (beta X) - psiD (beta Y) + 20))"
proof -
  have IRm: "inv_report_dp_on A m' (fold (initial_report_dp_on A) [0..<m'] (beta X))"
    using fold_initial_report_dp_on_inv[OF IR] by simp
  have so: "settled_order (fst (fold (initial_report_dp_on A) [0..<m'] (beta X))) = settled_order (fst (beta X))"
    by (rule fold_initial_report_dp_on_frame)
  show ?thesis
    unfolding report_dp_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF ireport_dp_prog_spec[OF W IR L mm AA]] gwp_SPEC_final[OF pop_all_dp_spec[where A = A]])
    using IRm L AA so apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp simp: report_dp_on_def)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
qed

lemma run_dp_arrays_spec:
  assumes W: "wf_dp X" and RC: "inv_report_dp_on (\<lambda>v. v < n) m' (beta X)" "queue (fst (beta X)) = []"
  shows "run_dp_arrays n X \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = fold run_source_dp [0..<n] (beta X) \<and> psiD (beta Y) \<le> psiD (beta X) + 30 * n)
     (\<lambda>Y. each_operation (30 * n + psiD (beta X) - psiD (beta Y) + 5))"
proof -
  obtain mem spA cA where X: "X = (mem, spA, cA)" by (metis prod.collapse)
  have bX: "beta X = (alpha mem, snd (beta X))" by (simp add: X beta_def)
  have W': "well_formed_memory mem" using W by (simp add: X)
  have RC': "inv_report_dp_on (\<lambda>v. v < n) m' (alpha mem, snd (beta X))" "queue (alpha mem) = []"
    using RC bX by (simp_all add: X)
  have bR: "beta (r, spA, cA) = (alpha r, snd (beta X))" for r by (simp add: X beta_def)
  show ?thesis
    unfolding run_dp_arrays_def X SPEC_def prod.case
    apply (spec_vcg rules: gwp_SPEC_final[OF run_dp_prog_spec[OF W' RC']])
    apply (all \<open>(clarsimp simp: bR)?\<close>)
    using W apply (all \<open>(simp add: X bX[symmetric]; fail)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp add: X bX[symmetric]; fail)?\<close>)
    done
qed

lemma round_dp_prog_spec:
  assumes W: "wf_dp X" and I: "inv_round_dp k (beta X)" and L: "length noA = n"
  shows "round_dp_prog n noA X \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = round_dp (beta X) \<and> psiD (beta Y) \<le> psiD (beta X) + (810 * m' + 60 * n + 50))
     (\<lambda>Y. each_operation (810 * m' + 60 * n + 50 + psiD (beta X) - psiD (beta Y)))"
proof -
  obtain mem spA cA where X: "X = (mem, spA, cA)" by (metis prod.collapse)
  have I0: "inv_report_dp_on (\<lambda>v. v < n) 0 (beta X)"
    using inv_rows_report_dp_on[of "beta X"] I report_set_round_dp[OF I] by (simp add: inv_round_dp_def)
  note RC = report_dp_on_correct[OF I0]
  have AA: "\<And>v. v < n \<Longrightarrow> (v < n) = (True \<or> (noA ! v = 0 \<and> length (settled_order (fst (beta X)) v) = mu))" for mu by simp
  have W': "well_formed_memory mem" using W by (simp add: X)
  show ?thesis
    unfolding round_dp_prog_def X SPEC_def prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF report_dp_prog_spec[where A = "\<lambda>v. v < n"]]
        gwp_SPEC_final[OF run_dp_arrays_spec])
    using W' off_n apply (all \<open>(not_cost, (simp; fail))?\<close>)
    using W X apply (all \<open>(not_cost, (simp; fail))?\<close>)
    using I0 X apply (all \<open>(not_cost, (simp; fail))?\<close>)
    using L apply (all \<open>(not_cost, (simp; fail))?\<close>)
    using RC X apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp simp: X round_dp_def)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
qed

lemma rounds_dp_body_spec:
  assumes W: "wf_dp X" and I: "inv_round_dp k (beta X)" and L: "length noA = n" and k: "k < n"
  shows "rounds_dp_body n noA (k, X) \<le> SPEC (\<lambda>(k', Y). k' = Suc k \<and> wf_dp Y \<and> beta Y = round_dp (beta X)
       \<and> psiD (beta Y) \<le> psiD (beta X) + (810 * m' + 60 * n + 50))
     (\<lambda>(k', Y). each_operation (810 * m' + 60 * n + 51 + psiD (beta X) - psiD (beta Y)))"
proof -
  have k1: "k + 1 < word_bound" using k n2_lt by simp
  show ?thesis
    unfolding rounds_dp_body_def SPEC_def prod.case
    apply (spec_vcg rules: gwp_SPEC_final[OF round_dp_prog_spec[OF W I L]] gwp_SPEC_final[OF add_op_spec])
    using k1 apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(clarsimp)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
qed

lemma rounds_dp_loop_spec:
  assumes W: "wf_dp X0" and I: "inv_round_dp 1 (beta X0)" and L: "length noA = n"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, X). less_op k n) (rounds_dp_body n noA) (1, X0)
    \<le> SPEC (\<lambda>(k, Y). wf_dp Y \<and> beta Y = (round_dp ^^ (n - 1)) (beta X0))
       (\<lambda>(k, Y). each_operation ((n - 1) * (810 * m' + 60 * n + 54) + psiD (beta X0) - psiD (beta Y) + 3))"
proof -
  define R where "R = 810 * m' + 60 * n + 54"
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(k, Y). wf_dp Y \<and> 1 \<le> k \<and> (k \<le> n \<or> k = 1) \<and> inv_round_dp k (beta Y) \<and> beta Y = (round_dp ^^ (k - 1)) (beta X0)
             \<and> psiD (beta Y) \<le> psiD (beta X0) + (k - 1) * R"
          and E = "\<lambda>(k, Y). (n - k) * R + psiD (beta Y)" and B = "\<lambda>(k, Y). k < n" and cb = 1
          and cf = "\<lambda>(k, Y) (k', Y'). 810 * m' + 60 * n + 51 + psiD (beta Y) - psiD (beta Y')"]])
    subgoal using W I by simp
    subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
    subgoal premises p for st
    proof -
      obtain k Y where st: "st = (k, Y)" by (cases st)
      have J: "wf_dp Y" "1 \<le> k" "k < n" "inv_round_dp k (beta Y)" "beta Y = (round_dp ^^ (k - 1)) (beta X0)"
        "psiD (beta Y) \<le> psiD (beta X0) + (k - 1) * R" using p st by auto
      have nk: "n - k = Suc (n - Suc k)" using J(3) by simp
      have pw: "(round_dp ^^ (Suc k - 1)) (beta X0) = round_dp ((round_dp ^^ (k - 1)) (beta X0))" using J(2) by (cases k) simp_all
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF rounds_dp_body_spec[OF J(1) J(4) L J(3)]])
        subgoal premises q for z
        proof -
          obtain k' Y' where z: "z = (k', Y')" by (cases z)
          have Q: "k' = Suc k" "wf_dp Y'" "beta Y' = round_dp (beta Y)" "psiD (beta Y') \<le> psiD (beta Y) + (810 * m' + 60 * n + 50)"
            using q z by auto
          have inv: "inv_round_dp (Suc k) (beta Y')" using round_dp_correct[OF J(4)] Q(3) by simp
          have ps: "psiD (beta Y') \<le> psiD (beta X0) + (Suc k - 1) * R" using Q(4) J(6) J(2) by (cases k) (simp_all add: R_def)
          have ar: "810 * m' + 60 * n + 51 + psiD (beta Y) - psiD (beta Y') + 1 + 2 + ((n - Suc k) * R + psiD (beta Y'))
              \<le> (n - k) * R + psiD (beta Y)"
          proof -
            have nkR: "(n - k) * R = (n - Suc k) * R + R" unfolding nk by simp
            show ?thesis using Q(4) nkR R_def by linarith
          qed
          show ?thesis using Q inv ps ar pw J(3,5) by (auto simp: z)
        qed
        done
    qed
    subgoal premises p for st
    proof -
      obtain k Y where st: "st = (k, Y)" by (cases st)
      have J: "wf_dp Y" "1 \<le> k" "k \<le> n \<or> k = 1" "\<not> k < n" "beta Y = (round_dp ^^ (k - 1)) (beta X0)" "psiD (beta Y) \<le> psiD (beta X0) + (k - 1) * R"
        using p st by auto
      have kn: "k - 1 = n - 1" using J(2-4) by auto
      show ?thesis using J kn by (auto simp: st R_def intro!: each_operation_mono)
    qed
    done
qed

lemma rounds_dp_prog_spec:
  assumes W: "wf_dp X0" and I: "inv_round_dp 1 (beta X0)" and L: "length noA = n"
  shows "rounds_dp_prog n noA X0 \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = (round_dp ^^ (n - 1)) (beta X0))
       (\<lambda>Y. each_operation ((n - 1) * (810 * m' + 60 * n + 54) + psiD (beta X0) - psiD (beta Y) + 5))"
  unfolding rounds_dp_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF rounds_dp_loop_spec[OF W I L]] gwp_case_prod)
  apply (all \<open>(clarsimp)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  apply (all \<open>(rule each_operation_mono, simp; fail)?\<close>)
  done

lemma init_dp_body_spec:
  assumes W: "well_formed_memory mem" and s: "s < n" and A: "alpha mem = fold init_source_dp [0..<s] initial_state"
  shows "init_dp_body n (s, mem) \<le> SPEC (\<lambda>(s', r). s' = Suc s \<and> well_formed_memory r \<and> alpha r = fold init_source_dp [0..<Suc s] initial_state)
     (\<lambda>_. each_operation 130)"
proof -
  have F: "settled_order (alpha mem) s = []" "stack (alpha mem) s = []" using A init_dp_fields(1,4)[of s] by simp_all
  have s1: "s + 1 < word_bound" using s n2_lt by simp
  show ?thesis
    unfolding init_dp_body_def SPEC_def prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF settle_dp_prog_spec] gwp_SPEC_final[OF add_op_spec])
    using W s s1 F n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: A init_source_dp_def F)?\<close>)
    done
qed

lemma init_dp_loop_spec:
  assumes W: "well_formed_memory mem" and A: "alpha mem = initial_state"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem). less_op s n) (init_dp_body n) (0, mem)
    \<le> SPEC (\<lambda>(s, r). well_formed_memory r \<and> alpha r = fold init_source_dp [0..<n] initial_state)
       (\<lambda>_. each_operation (135 * n + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(s, r). well_formed_memory r \<and> s \<le> n \<and> alpha r = fold init_source_dp [0..<s] initial_state"
        and E = "\<lambda>(s, r). 135 * (n - s)" and B = "\<lambda>(s, r). s < n" and cb = 1 and cf = "\<lambda>_ _. 130"]])
  subgoal using W A by simp
  subgoal for st by (cases st) (simp only: prod.case, rule less_op_spec)
  subgoal premises p for st
  proof -
    obtain s r where st: "st = (s, r)" by (cases st)
    have I: "well_formed_memory r" "s < n" "alpha r = fold init_source_dp [0..<s] initial_state" using p st by auto
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF init_dp_body_spec[OF I]])
      using I(2) by (auto simp: mult_diff_Suc)
  qed
  subgoal by (auto intro!: each_operation_mono)
  done

lemma init_dp_prog_spec:
  assumes "well_formed_memory mem" "alpha mem = initial_state"
  shows "init_dp_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = fold init_source_dp [0..<n] initial_state)
     (\<lambda>_. each_operation (135 * n + 5))"
  unfolding init_dp_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF init_dp_loop_spec[OF assms]] gwp_case_prod)
  apply (all \<open>(clarsimp)?\<close>)
  apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
  done

lemma psiD_init: "psiD (fold init_source_dp [0..<n] initial_state, initial_aux) \<le> 800 * (n * (n + m')) + 690 * (n * m')"
proof -
  let ?st = "fold init_source_dp [0..<n] initial_state"
  have "Phi_scan_dp (?st, initial_aux) \<le> n * m" by (rule Phi_scan_dp_le_empty) (simp add: init_dp_fields(5))
  moreover have "Phi_stack ?st = 0" by (simp add: Phi_stack_def init_dp_fields(4))
  moreover have "Phi_pointer ?st \<le> n * m'" using Phi_pointer_le[of ?st] by (simp add: mult.commute)
  ultimately show ?thesis using Phi_settle_le[of ?st] unfolding psiD_def by simp
qed

text \<open>The arithmetic of the final bound.\<close>
lemma dp_final_arith:
  fixes N M p0 p2 S :: nat
  assumes "S = 24 + 13 * (N * N) + 5 * N + 3 * M" "p0 \<le> 800 * (N * (N + M)) + 690 * (N * M)"
  shows "S + (20 * N + (25 * M + 600)) + (135 * N + 5) + 1 + (N * N + 5) + (M + 5) + (N + 5)
      + ((N - 1) * (810 * M + 60 * N + 54) + p0 - p2 + 5) \<le> 3000 * ((N + 1) * (N + M + 1))"
proof -
  have e: "3000 * ((N + 1) * (N + M + 1)) = 3000 * (N * N) + 3000 * (M * N) + 6000 * N + 3000 * M + 3000"
    by (simp add: algebra_simps)
  have r: "(N - 1) * (810 * M + 60 * N + 54) \<le> N * (810 * M + 60 * N + 54)" by simp
  have f: "N * (810 * M + 60 * N + 54) = 810 * (M * N) + 60 * (N * N) + 54 * N" by (simp add: algebra_simps)
  have g: "800 * (N * (N + M)) + 690 * (N * M) = 800 * (N * N) + 1490 * (M * N)" by (simp add: algebra_simps)
  have h: "(N - 1) * (810 * M + 60 * N + 54) + p0 - p2 \<le> (N - 1) * (810 * M + 60 * N + 54) + p0" by simp
  show ?thesis using assms e r f g h by linarith
qed

lemma dp_final_arith':
  assumes "x \<le> 800 * (n * (n + m')) + 690 * (n * m')"
  shows "memory_size n m' + (20 * n + (25 * m' + 600)) + (135 * n + 5 + (Suc 0 + (n * n + 5 + (m' + 5 + (n + 5
      + ((n - Suc 0) * (810 * m' + (60 * n + 54)) + x - y + 5)))))) \<le> 3000 + (6000 * n + (3000 * m' + 3000 * (n * (n + m'))))"
proof -
  have "memory_size n m' + (20 * n + (25 * m' + 600)) + (135 * n + 5) + 1 + (n * n + 5) + (m' + 5) + (n + 5)
      + ((n - 1) * (810 * m' + 60 * n + 54) + x - y + 5) \<le> 3000 * ((n + 1) * (n + m' + 1))"
    by (rule dp_final_arith[OF memory_size_eq assms])
  moreover have "3000 * ((n + 1) * (n + m' + 1)) = 3000 + (6000 * n + (3000 * m' + 3000 * (n * (n + m'))))"
    by (simp add: algebra_simps)
  ultimately show ?thesis by (simp add: add.assoc)
qed

lemma dp_prog_spec:
  "dp_prog n m' off dst wt \<le> SPEC (\<lambda>r. (\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t) \<and> length r = memory_size n m')
     (\<lambda>_. each_operation (3000 * ((n + 1) * (n + m' + 1))))"
proof -
  have final: "\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t" if "alpha r = prr_double_pruned" for r
  proof (intro allI impI)
    fix s t assume st: "s < n" "t < n"
    have "distance (alpha r) s t = \<delta> s t" using prr_double_pruned_correct(2)[OF st(1)] that by simp
    then show "apsp_out n r s t = \<delta> s t" using distance_apsp_out[OF st] by simp
  qed
  have run: "(round_dp ^^ (n - 1)) (fold init_source_dp [0..<n] initial_state, initial_aux) = prr_double_pruned_run"
    by (simp add: prr_double_pruned_run_def)
  have nn: "n * n < word_bound" using nn_lt .
  have fin: "\<forall>s<n. \<forall>t<n. apsp_out n r s t = \<delta> s t"
    if "beta (r, spA, cA) = (round_dp ^^ (n - Suc 0)) (fold init_source_dp [0..<n] initial_state, initial_aux)" for r spA cA
  proof -
    have "beta (r, spA, cA) = prr_double_pruned_run" using that run by simp
    then have "alpha r = prr_double_pruned" unfolding prr_double_pruned_def by (metis beta_simps(1))
    then show ?thesis using final by blast
  qed
  show ?thesis
    unfolding dp_prog_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF setup_prog_spec] gwp_SPEC_final[OF init_dp_prog_spec] new_rule
        gwp_SPEC_final[OF mul_op_spec] gwp_SPEC_final[OF rounds_dp_prog_spec] gwp_case_prod)
    using init_mem nn apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(not_cost, (simp add: beta_init init_round_dp; fail))?\<close>)
    apply (all \<open>(rule init_round_dp[unfolded One_nat_def])?\<close>)
    apply (all \<open>(clarsimp simp: well_formed_memory_len beta_init fin init_round_dp[unfolded One_nat_def])?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le)?\<close>)
    apply (all \<open>(rule dp_final_arith'[OF psiD_init])?\<close>)
    done
qed

text \<open>The end-to-end result for Double-Pruned: same output and bound as the base algorithm.\<close>
theorem dp_impl_correct:
  "llvm_htriple
     ($each_operation (3000 * ((n + 1) * (n + m' + 1)))
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)
     (dp_impl ni mi offi dsti wti)
     (\<lambda>r. (EXS mem. \<up>((\<forall>s<n. \<forall>t<n. apsp_out n mem s t = \<delta> s t) \<and> length mem = memory_size n m') ** nat64_array_assn mem r)
      ** hn_ctxt nat64_assn n ni ** hn_ctxt nat64_assn m' mi ** hn_ctxt nat64_array_assn off offi ** hn_ctxt nat64_array_assn dst dsti ** hn_ctxt nat64_array_assn wt wti)"
  apply (rule ht_from_hnr_simple)
  apply (rule hn_refine_ref)
   apply (rule dp_impl.refine[to_hnr, unfolded APP_def PR_CONST_def])
  using dp_prog_spec unfolding SPEC_REST_emb'_conv .

end

end
