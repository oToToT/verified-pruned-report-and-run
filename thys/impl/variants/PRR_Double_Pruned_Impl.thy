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

definition ireport_dp_edge_prog :: "nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dp_arrays \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dp_arrays, ecost) nrest" where
  "ireport_dp_edge_prog n all finA mu X s j = (case X of (mem, spA, cA) \<Rightarrow> doN {
     a \<leftarrow> dp_act all mem finA mu s;
     MIf a (doN {
       u \<leftarrow> read_target mem j;
       p0 \<leftarrow> read_edge_pointer mem j;
       p \<leftarrow> skip_settled_prog n mem s u p0;
       mem \<leftarrow> write_edge_pointer mem j p;
       len \<leftarrow> read_settled_order_length mem u;
       b \<leftarrow> less_op p len;
       MIf b (doN { t \<leftarrow> read_settled_order n mem u p; deliver_dp_prog n (mem, spA, cA) j s u t })
         (doN {
           he \<leftarrow> read_stack_empty mem u;
           MIf he (RETURNT (mem, spA, cA)) (doN { t \<leftarrow> read_stack_top mem u; deliver_dp_prog n (mem, spA, cA) j s u t }) }) })
     (RETURNT (mem, spA, cA)) })"

definition ireport_dp_body :: "nat \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> dp_arrays
    \<Rightarrow> (nat \<times> nat \<times> dp_arrays, ecost) nrest" where
  "ireport_dp_body n all finA mu st = (case st of (x, j, mem, spA, cA) \<Rightarrow> doN {
     x1 \<leftarrow> add_op x 1;
     hi \<leftarrow> read_offset mem x1;
     b \<leftarrow> less_op j hi;
     MIf b (doN {
       X \<leftarrow> ireport_dp_edge_prog n all finA mu (mem, spA, cA) x j;
       j \<leftarrow> add_op j 1;
       RETURNT (x, j, X) })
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

text \<open>\<open>noA\<close> is a zero array, passed as the finished flags, which Report does not read when
  \<open>all\<close> holds.\<close>
definition round_dp_prog :: "nat \<Rightarrow> nat list \<Rightarrow> dp_arrays \<Rightarrow> (dp_arrays, ecost) nrest" where
  "round_dp_prog n noA X = (case X of (mem, spA, cA) \<Rightarrow> doN {
     m \<leftarrow> read_offset mem n;
     (mem, spA, cA) \<leftarrow> report_dp_prog n m True noA 0 (mem, spA, cA);
     mem \<leftarrow> run_dp_prog n mem;
     RETURNT (mem, spA, cA) })"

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
  report_dp_prog settle_dp_prog run_dp_body run_dp_prog round_dp_prog rounds_dp_body rounds_dp_prog init_dp_body init_dp_prog dp_prog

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

sepref_def ireport_dp_edge_impl is "uncurry6 ireport_dp_edge_prog"
  :: "nat64_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a dp_arrays_assn\<^sup>d
      *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a dp_arrays_assn"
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
  assumes W: "wf_dp (mem, spA, cA)" and j: "j < m'" and src: "fst (es' ! j) = s" and L: "length finA = n"
    and IR: "inv_report_dp_on A j (beta (mem, spA, cA))"
    and AA: "\<And>v. v < n \<Longrightarrow> A v = (all \<or> (finA ! v = 0 \<and> length (settled_order (alpha mem) v) = mu))"
  shows "ireport_dp_edge_prog n all finA mu (mem, spA, cA) s j \<le> SPEC (\<lambda>Y. wf_dp Y \<and> beta Y = initial_report_dp_on A j (beta (mem, spA, cA)))
     (\<lambda>Y. each_operation (40 * (edge_pointer (fst (beta Y)) j - edge_pointer (alpha mem) j) + 680))"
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
  have sL: "s < length finA" using sun L by simp
  show ?thesis
  proof (cases "all \<or> (finA ! s = 0 \<and> length (settled_order (alpha mem) s) = mu)")
    case False
    have skip: "beta (mem, spA, cA) = initial_report_dp_on A j (beta (mem, spA, cA))"
      using AA[OF sun(1)] False by (auto simp: initial_report_dp_on_def beta_def ej Let_def)
    show ?thesis
      unfolding ireport_dp_edge_prog_def SPEC_def prod.case
      apply (spec_vcg rules: gwp_SPEC_final[OF dp_act_spec])
      using W sun sL False apply (all \<open>(not_cost, (simp; fail))?\<close>)
      apply (all \<open>(simp add: skip[symmetric] split: if_splits)?\<close>)
      apply (all \<open>(rule Some_le_SomeI, rule each_operation_leI, uc_le, simp)?\<close>)
      apply (all \<open>(rule each_operation_leI, uc_le, simp)?\<close>)
      done
  next
    case True
    have As: "A s" using AA[OF sun(1)] True by simp
    show ?thesis
      unfolding ireport_dp_edge_prog_def SPEC_def prod.case less_op_def
      apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF dp_act_spec] gwp_SPEC_final[OF skip_settled_prog_spec]
          gwp_SPEC_final[OF deliver_dp_prog_spec])
      using W j sun ptr pn sL ej RS True apply (all \<open>(not_cost, (simp; fail))?\<close>)
      apply (all \<open>(not_cost, (simp add: beta_def; fail))?\<close>)
      apply (all \<open>(post' simps: initial_report_dp_on_def Let_def ej As beta_def)?\<close>)
      done
  qed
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
        (if j < off ! Suc x then x' = x \<and> j' = Suc j \<and> beta Y = initial_report_dp_on A j (beta (mem, spA, cA))
         else x' = Suc x \<and> j' = j \<and> Y = (mem, spA, cA)))
     (\<lambda>(x', j', Y). each_operation (if j < off ! Suc x then 40 * (edge_pointer (fst (beta Y)) j - edge_pointer (alpha mem) j) + 700 else 15))"
proof -
  have src: "j < off ! Suc x \<Longrightarrow> fst (es' ! j) = x" using edge_in_out[OF x j(1)] by simp
  have x1: "x + 1 < word_bound" "j + 1 < word_bound" using x n2_lt j(2) m_lt by simp_all
  show ?thesis
    unfolding ireport_dp_body_def SPEC_def less_op_def prod.case
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF add_op_spec] gwp_SPEC_final[OF ireport_dp_edge_prog_spec[where A = A]])
    apply (all \<open>(not_cost, rule L)?\<close>)
    apply (all \<open>(not_cost, rule IR)?\<close>)
    apply (all \<open>(not_cost, rule AA, assumption)?\<close>)
    using W x j src x1 apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
    apply (all \<open>(clarsimp simp: nth_plus1)?\<close>)
    apply (all \<open>(rule each_operation_leI, uc_le, simp; fail)?\<close>)
    done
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
          and cf = "\<lambda>(x, j, Y) (x', j', Y'). if j < off ! Suc x then 40 * (edge_pointer (fst (beta Y')) j - edge_pointer (fst (beta Y)) j) + 700 else 15"]])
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
          proof (cases "j < off ! Suc x")
            case True
            have Q: "wf_dp Y" "x' = x" "j' = Suc j" "beta Y = initial_report_dp_on A j (beta (mem, spA, cA))" using q z True by auto
            have ar: "m' - j = Suc (m' - Suc j)" using I(4) by simp
            have ar2: "40 * (edge_pointer (fst (beta Y)) j - edge_pointer (alpha mem) j) + 700 + 1 + 2
                + (810 * (m' - Suc j) + 30 * (n - x) + psiD (beta Y)) \<le> 810 * (m' - j) + 30 * (n - x) + psiD (beta (mem, spA, cA))"
              using ps[unfolded beta_simps(1)] ar unfolding Q(4) by linarith
            have fold': "beta Y = fold (initial_report_dp_on A) [0..<Suc j] (beta X0)" using Q(4) upt by simp
            show ?thesis using Q True ar2 fold' inv I(1-4) by (auto simp: z)
          next
            case False
            have Q: "x' = Suc x" "j' = j" "Y = (mem, spA, cA)" using q z False by auto
            show ?thesis using Q False adv I by (auto simp: z)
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

end

end
