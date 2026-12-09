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

end

end
