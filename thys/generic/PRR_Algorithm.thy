section \<open>The Whole Algorithm, Generic in the Weight Type\<close>
theory PRR_Algorithm
  imports PRR_Abstract "HOL-Library.While_Combinator"
begin

text \<open>
  This theory assembles the elementary steps of theory \<open>PRR_Abstract\<close> into
  the complete algorithm (initialization, then \<open>n - 1\<close> rounds of Report
  and Run) as one function, for an \<^emph>\<open>arbitrary\<close> weight type of class
  \<open>weight\<close> (e.g.\ \<^typ>\<open>nat\<close>, \<^typ>\<open>int\<close>, \<^typ>\<open>rat\<close>, \<^typ>\<open>real\<close>).

  The function is instrumented with two counters that count the operations
  on weights the algorithm performs, in the comparison-addition model:
  \<^item> \<open>adds\<close>: additions of weights (one per \<open>Relax\<close> of an unsettled target,
    computing \<open>D[s,x] \<oplus> w(x,t)\<close>);
  \<^item> \<open>cmps\<close>: comparisons of keys (one per \<open>Relax\<close> of an unsettled target and
    one per \<open>Offer\<close> of a reached, unsettled vertex). A key comparison
    compares \<open>((dist, hops), vertex)\<close> lexicographically and so uses at most
    two weight comparisons.
  No other operation touches a weight: in the definitions below weights
  have type \<open>'w\<close>, on which only \<open>0\<close>, \<open>+\<close>, \<open>\<le>\<close>, \<open><\<close> and \<open>=\<close> exist.

  The two theorems at the end are
  \<^item> \<open>prr_correct\<close>: the computed distance pairs and predecessors are the
    true ones, and
  \<^item> \<open>prr_weight_ops\<close>: at most \<open>n(n+m)\<close> additions and \<open>2n(n+m) + 2nm\<close> key
    comparisons are performed,
  for every weight type. The bound on weight operations is independent of
  the magnitude of the weights: it holds verbatim for real-valued weights in
  a real-RAM model. The verified LLVM code is the \<^typ>\<open>nat\<close> instance
  (with 64-bit words), see theory \<open>PRR_Main\<close>.
\<close>

type_synonym 'w counted_state = "'w prr_state \<times> nat \<times> nat"

context prr_algo
begin

subsection \<open>Instrumented steps\<close>

definition relax_counted :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w counted_state \<Rightarrow> 'w counted_state" where
  "relax_counted s x t X = (case X of (st, a, c) \<Rightarrow>
     (relax s x t st, if settled st s t then (a, c) else (Suc a, Suc c)))"

definition offer_counted :: "nat \<Rightarrow> nat \<Rightarrow> 'w counted_state \<Rightarrow> 'w counted_state" where
  "offer_counted s t X = (case X of (st, a, c) \<Rightarrow>
     (offer s t st, a, if settled st s t \<or> distance st s t = None then c else Suc c))"

definition settle_counted :: "nat \<Rightarrow> nat \<Rightarrow> 'w counted_state \<Rightarrow> 'w counted_state" where
  "settle_counted s x X = (case X of (st, a, c) \<Rightarrow>
     (case fold (relax_counted s x) (out_neighbors x) (settle_mark s x st, a, c) of
        (st', a', c') \<Rightarrow> (pop_settled s st', a', c')))"

definition initial_report_edge_counted :: "nat \<Rightarrow> 'w counted_state \<Rightarrow> 'w counted_state" where
  "initial_report_edge_counted e X = (case X of (st, a, c) \<Rightarrow> (let s = fst (es!e); u = snd (es!e);
     p = skip_settled st s u (edge_pointer st e);
     st1 = st\<lparr>edge_pointer := (edge_pointer st)(e := p)\<rparr> in
     if p < length (settled_order st u) then offer_counted s (settled_order st u ! p) (st1, a, c)
     else if stack st u \<noteq> [] then offer_counted s (hd (stack st u)) (st1, a, c) else (st1, a, c)))"

definition additional_report_step_counted :: "'w counted_state \<Rightarrow> 'w counted_state" where
  "additional_report_step_counted X = (case X of (st, a, c) \<Rightarrow> (let u = hd (queue st); st1 = st\<lparr>queue := tl (queue st)\<rparr>;
     t = hd (stack st u); x = parent st u t in
     fold (\<lambda>s. offer_counted s t) (sources_via st x u) (st1, a, c)))"

definition run_source_counted :: "nat \<Rightarrow> 'w counted_state \<Rightarrow> 'w counted_state" where
  "run_source_counted s X = (if stack (fst X) s \<noteq> [] then settle_counted s (hd (stack (fst X) s)) X else X)"

definition init_source_counted :: "nat \<Rightarrow> 'w counted_state \<Rightarrow> 'w counted_state" where
  "init_source_counted s X = (case X of (st, a, c) \<Rightarrow>
     settle_counted s s (st\<lparr>distance := update2 (distance st) s s (Some (0,0))\<rparr>, a, c))"

text \<open>Report: Initial Report over all edges, then Additional Report until
  \<open>Q\<close> is empty. Termination of the loop is proved below (\<open>Phi_scan\<close>
  decreases).\<close>
definition report_phase_counted :: "'w counted_state \<Rightarrow> 'w counted_state" where
  "report_phase_counted X = while (\<lambda>X. queue (fst X) \<noteq> []) additional_report_step_counted (fold initial_report_edge_counted [0..<m] X)"

definition round_counted :: "'w counted_state \<Rightarrow> 'w counted_state" where
  "round_counted X = fold run_source_counted [0..<n] (report_phase_counted X)"

text \<open>The algorithm: state, number of weight additions, number of key comparisons.\<close>
definition prr :: "'w counted_state" where
  "prr = (round_counted ^^ (n - 1)) (fold init_source_counted [0..<n] (initial_state, 0, 0))"

subsection \<open>The instrumented steps compute the elementary steps\<close>

lemma relax_counted_eq: "\<exists>j\<le>1. relax_counted s x t (st,a,c) = (relax s x t st, a + j, c + j)"
proof (cases "settled st s t")
  case True then show ?thesis by (intro exI[of _ 0]) (simp add: relax_counted_def)
next
  case False then show ?thesis by (intro exI[of _ 1]) (simp add: relax_counted_def)
qed

lemma fold_relax_counted:
  "\<exists>j\<le>length ts. fold (relax_counted s x) ts (st,a,c) = (fold (relax s x) ts st, a + j, c + j)"
proof (induction ts arbitrary: st a c)
  case Nil then show ?case by simp
next
  case (Cons t ts)
  obtain j where j: "j \<le> 1" "relax_counted s x t (st,a,c) = (relax s x t st, a + j, c + j)"
    using relax_counted_eq by blast
  obtain j' where j': "j' \<le> length ts"
    "fold (relax_counted s x) ts (relax s x t st, a + j, c + j)
      = (fold (relax s x) ts (relax s x t st), a + j + j', c + j + j')"
    using Cons.IH by blast
  show ?case using j j' by (intro exI[of _ "j + j'"]) (simp add: add.assoc)
qed

lemma settle_counted_eq: "\<exists>j\<le>out_degree x. settle_counted s x (st,a,c) = (settle s x st, a + j, c + j)"
proof -
  obtain j where "j \<le> out_degree x" "fold (relax_counted s x) (out_neighbors x) (settle_mark s x st, a, c)
      = (fold (relax s x) (out_neighbors x) (settle_mark s x st), a + j, c + j)"
    using fold_relax_counted by blast
  then show ?thesis by (intro exI[of _ j]) (simp add: settle_counted_def settle_def relax_all_def)
qed

lemma offer_counted_eq: "\<exists>j\<le>1. offer_counted s t (st,a,c) = (offer s t st, a, c + j)"
proof (cases "settled st s t \<or> distance st s t = None")
  case True then show ?thesis by (intro exI[of _ 0]) (simp add: offer_counted_def)
next
  case False then show ?thesis by (intro exI[of _ 1]) (simp add: offer_counted_def)
qed

lemma fold_offer_counted:
  "\<exists>j\<le>length ss. fold (\<lambda>s. offer_counted s t) ss (st,a,c) = (fold (\<lambda>s. offer s t) ss st, a, c + j)"
proof (induction ss arbitrary: st c)
  case Nil then show ?case by simp
next
  case (Cons s ss)
  obtain j where j: "j \<le> 1" "offer_counted s t (st,a,c) = (offer s t st, a, c + j)"
    using offer_counted_eq by blast
  obtain j' where j': "j' \<le> length ss"
    "fold (\<lambda>s. offer_counted s t) ss (offer s t st, a, c + j)
      = (fold (\<lambda>s. offer s t) ss (offer s t st), a, c + j + j')"
    using Cons.IH by blast
  show ?case using j j' by (intro exI[of _ "j + j'"]) (simp add: add.assoc)
qed

lemma initial_report_edge_counted_eq: "\<exists>j\<le>1. initial_report_edge_counted e (st,a,c) = (initial_report_edge e st, a, c + j)"
proof -
  define s where "s = fst (es!e)"
  define u where "u = snd (es!e)"
  define p where "p = skip_settled st s u (edge_pointer st e)"
  define st1 where "st1 = st\<lparr>edge_pointer := (edge_pointer st)(e := p)\<rparr>"
  have N: "initial_report_edge_counted e (st,a,c) = (if p < length (settled_order st u) then offer_counted s (settled_order st u ! p) (st1, a, c)
     else if stack st u \<noteq> [] then offer_counted s (hd (stack st u)) (st1, a, c) else (st1, a, c))"
    by (simp add: initial_report_edge_counted_def s_def u_def p_def st1_def Let_def)
  have P: "initial_report_edge e st = (if p < length (settled_order st u) then offer s (settled_order st u ! p) st1
     else if stack st u \<noteq> [] then offer s (hd (stack st u)) st1 else st1)"
    by (simp add: initial_report_edge_def s_def u_def p_def st1_def Let_def)
  show ?thesis
  proof (cases "p < length (settled_order st u)")
    case True then show ?thesis unfolding N P using offer_counted_eq by simp
  next
    case False
    then show ?thesis
    proof (cases "stack st u \<noteq> []")
      case True then show ?thesis unfolding N P using offer_counted_eq \<open>\<not> p < _\<close> by simp
    next
      case False then show ?thesis unfolding N P using \<open>\<not> p < _\<close> by (intro exI[of _ 0]) simp
    qed
  qed
qed

lemma fold_initial_report_edge_counted:
  "\<exists>j\<le>length es'. fold initial_report_edge_counted es' (st,a,c) = (fold initial_report_edge es' st, a, c + j)"
proof (induction es' arbitrary: st c)
  case Nil then show ?case by simp
next
  case (Cons e es')
  obtain j where j: "j \<le> 1" "initial_report_edge_counted e (st,a,c) = (initial_report_edge e st, a, c + j)"
    using initial_report_edge_counted_eq by blast
  obtain j' where j': "j' \<le> length es'"
    "fold initial_report_edge_counted es' (initial_report_edge e st, a, c + j)
      = (fold initial_report_edge es' (initial_report_edge e st), a, c + j + j')"
    using Cons.IH by blast
  show ?case using j j' by (intro exI[of _ "j + j'"]) (simp add: add.assoc)
qed

lemma additional_report_step_counted_eq:
  "\<exists>j\<le>length (sources_via st (parent st (hd (queue st)) (hd (stack st (hd (queue st))))) (hd (queue st))).
     additional_report_step_counted (st,a,c) = (additional_report_step st, a, c + j)"
proof -
  let ?u = "hd (queue st)"
  let ?t = "hd (stack st ?u)"
  let ?x = "parent st ?u ?t"
  obtain j where "j \<le> length (sources_via st ?x ?u)"
    "fold (\<lambda>s. offer_counted s ?t) (sources_via st ?x ?u) (st\<lparr>queue := tl (queue st)\<rparr>, a, c)
      = (fold (\<lambda>s. offer s ?t) (sources_via st ?x ?u) (st\<lparr>queue := tl (queue st)\<rparr>), a, c + j)"
    using fold_offer_counted by blast
  then show ?thesis by (intro exI[of _ j]) (simp add: additional_report_step_counted_def additional_report_step_def Let_def)
qed

subsection \<open>Potentials paying for the weight operations\<close>

lemma Phi_upd_D:
  "Phi_settle (st\<lparr>distance := D\<rparr>) = Phi_settle st" "Phi_scan (st\<lparr>distance := D\<rparr>) = Phi_scan st"
  by (simp_all add: Phi_settle_def Phi_scan_def available_def cong: if_cong)

text \<open>A \<open>Settle\<close> of an unsettled vertex pays for its additions and comparisons
  from \<open>Phi_settle\<close>.\<close>
lemma settle_counted_pay:
  assumes "v < n" "x < n" "\<not> settled st v x" "queue st = []"
  obtains a' c' where "settle_counted v x (st,a,c) = (settle v x st, a', c')"
    "a' + Phi_settle (settle v x st) \<le> a + Phi_settle st"
    "c' + Phi_scan (settle v x st) + 2 * Phi_settle (settle v x st)
      \<le> c + Phi_scan st + 2 * Phi_settle st"
proof -
  obtain j where j: "j \<le> out_degree x" "settle_counted v x (st,a,c) = (settle v x st, a + j, c + j)"
    using settle_counted_eq by blast
  have 1: "Phi_settle (settle v x st) + Suc (out_degree x) = Phi_settle st"
    using Phi_settle_settle[OF assms(1-3)] .
  have 2: "Phi_scan (settle v x st) \<le> Phi_scan st + out_degree x"
    using Phi_scan_settle[OF assms(4)] .
  show ?thesis using that[OF j(2)] j(1) 1 2 by linarith
qed

subsection \<open>Phases\<close>

lemma init_phase:
  assumes "i \<le> n"
  obtains a c where "fold init_source_counted [0..<i] (initial_state,0,0) = (fold init_source [0..<i] initial_state, a, c)"
    "inv_init i (fold init_source [0..<i] initial_state)"
    "a + Phi_settle (fold init_source [0..<i] initial_state) \<le> Phi_settle initial_state"
    "c + Phi_scan (fold init_source [0..<i] initial_state) + 2 * Phi_settle (fold init_source [0..<i] initial_state)
      \<le> Phi_scan initial_state + 2 * Phi_settle initial_state"
proof -
  have "\<exists>a c. fold init_source_counted [0..<i] (initial_state,0,0) = (fold init_source [0..<i] initial_state, a, c) \<and>
    inv_init i (fold init_source [0..<i] initial_state) \<and>
    a + Phi_settle (fold init_source [0..<i] initial_state) \<le> Phi_settle initial_state \<and>
    c + Phi_scan (fold init_source [0..<i] initial_state) + 2 * Phi_settle (fold init_source [0..<i] initial_state)
      \<le> Phi_scan initial_state + 2 * Phi_settle initial_state"
    using assms
  proof (induction i)
    case 0 then show ?case using inv_init_0 by simp
  next
    case (Suc i)
    let ?st = "fold init_source [0..<i] initial_state"
    obtain a c where IH: "fold init_source_counted [0..<i] (initial_state,0,0) = (?st, a, c)" "inv_init i ?st"
      "a + Phi_settle ?st \<le> Phi_settle initial_state"
      "c + Phi_scan ?st + 2 * Phi_settle ?st \<le> Phi_scan initial_state + 2 * Phi_settle initial_state"
      using Suc by auto
    have i: "i < n" using Suc.prems by simp
    define st0 where "st0 = ?st\<lparr>distance := update2 (distance ?st) i i (Some (0,0))\<rparr>"
    have ns: "\<not> settled st0 i i" "queue st0 = []" using IH(2) i by (auto simp: inv_init_def st0_def)
    obtain a' c' where S: "settle_counted i i (st0,a,c) = (settle i i st0, a', c')"
      "a' + Phi_settle (settle i i st0) \<le> a + Phi_settle st0"
      "c' + Phi_scan (settle i i st0) + 2 * Phi_settle (settle i i st0)
        \<le> c + Phi_scan st0 + 2 * Phi_settle st0"
      using settle_counted_pay[OF i i ns] .
    have eqN: "init_source_counted i (?st, a, c) = (init_source i ?st, a', c')"
      using S(1) by (simp add: init_source_counted_def init_source_def st0_def)
    have P0: "Phi_settle st0 = Phi_settle ?st" "Phi_scan st0 = Phi_scan ?st"
      unfolding st0_def by (rule Phi_upd_D)+
    have st': "settle i i st0 = init_source i ?st" by (simp add: init_source_def st0_def)
    show ?case
      using IH eqN S(2,3) P0 st' init_source_inv[OF IH(2) i] by (intro exI[of _ a'] exI[of _ c']) auto
  qed
  then show ?thesis using that by blast
qed

lemma initial_report_phase:
  assumes I: "inv_round k st" and k: "k \<ge> 1" and j: "j \<le> m"
  obtains c' where "fold initial_report_edge_counted [0..<j] (st,a,c) = (fold initial_report_edge [0..<j] st, a, c')"
    "inv_report k j (fold initial_report_edge [0..<j] st)"
    "c' + Phi_scan (fold initial_report_edge [0..<j] st) \<le> c + Phi_scan st + j"
    "Phi_settle (fold initial_report_edge [0..<j] st) = Phi_settle st"
proof -
  have "\<exists>c'. fold initial_report_edge_counted [0..<j] (st,a,c) = (fold initial_report_edge [0..<j] st, a, c') \<and>
    inv_report k j (fold initial_report_edge [0..<j] st) \<and>
    c' + Phi_scan (fold initial_report_edge [0..<j] st) \<le> c + Phi_scan st + j \<and>
    Phi_settle (fold initial_report_edge [0..<j] st) = Phi_settle st"
    using j
  proof (induction j)
    case 0 then show ?case using inv_round_rep[OF I] by simp
  next
    case (Suc j)
    let ?st = "fold initial_report_edge [0..<j] st"
    obtain c' where IH: "fold initial_report_edge_counted [0..<j] (st,a,c) = (?st, a, c')" "inv_report k j ?st"
      "c' + Phi_scan ?st \<le> c + Phi_scan st + j" "Phi_settle ?st = Phi_settle st"
      using Suc by auto
    have jm: "j < m" using Suc.prems by simp
    obtain i where i: "i \<le> 1" "initial_report_edge_counted j (?st,a,c') = (initial_report_edge j ?st, a, c' + i)"
      using initial_report_edge_counted_eq by blast
    note PH = initial_report_edge_Phi[OF IH(2) jm]
    show ?case
      using IH i PH(2,4) initial_report_edge_inv[OF IH(2) jm k]
      by (intro exI[of _ "c' + i"]) auto
  qed
  then show ?thesis using that by blast
qed

lemma report_phase:
  assumes I: "inv_round k st" and k: "k \<ge> 1"
  obtains st' a' c' where "report_phase_counted (st,a,c) = (st', a', c')"
    "inv_report k m st'" "queue st' = []"
    "a' + Phi_settle st' \<le> a + Phi_settle st"
    "c' + Phi_scan st' + 2 * Phi_settle st' \<le> c + Phi_scan st + 2 * Phi_settle st + m"
proof -
  obtain c1 where R: "fold initial_report_edge_counted [0..<m] (st,a,c) = (fold initial_report_edge [0..<m] st, a, c1)"
    "inv_report k m (fold initial_report_edge [0..<m] st)"
    "c1 + Phi_scan (fold initial_report_edge [0..<m] st) \<le> c + Phi_scan st + m"
    "Phi_settle (fold initial_report_edge [0..<m] st) = Phi_settle st"
    using initial_report_phase[OF I k order_refl] .
  define A where "A = a + Phi_settle st"
  define C where "C = c + Phi_scan st + 2 * Phi_settle st + m"
  define P where "P X \<longleftrightarrow> (case X of (st', a', c') \<Rightarrow> inv_report k m st' \<and>
     a' + Phi_settle st' \<le> A \<and> c' + Phi_scan st' + 2 * Phi_settle st' \<le> C)" for X :: "'w counted_state"
  define Q where "Q X \<longleftrightarrow> P X \<and> queue (fst X) = []" for X :: "'w counted_state"
  have "Q (while (\<lambda>X. queue (fst X) \<noteq> []) additional_report_step_counted (fold initial_report_edge_counted [0..<m] (st,a,c)))"
  proof (rule while_rule[where P = P and r = "measure (\<lambda>X. Phi_scan (fst X))"])
    show "P (fold initial_report_edge_counted [0..<m] (st,a,c))"
      using R by (simp add: P_def A_def C_def)
  next
    fix X assume P: "P X" and b: "queue (fst X) \<noteq> []"
    obtain st' a' c' where X: "X = (st', a', c')" by (cases X) auto
    have I': "inv_report k m st'" "a' + Phi_settle st' \<le> A"
      "c' + Phi_scan st' + 2 * Phi_settle st' \<le> C" "queue st' \<noteq> []"
      using P b by (auto simp: P_def X)
    obtain j where j: "j \<le> length (sources_via st' (parent st' (hd (queue st')) (hd (stack st' (hd (queue st'))))) (hd (queue st')))"
      "additional_report_step_counted (st',a',c') = (additional_report_step st', a', c' + j)"
      using additional_report_step_counted_eq by blast
    note PH = additional_report_step_Phi[OF I'(1) I'(4)]
    show "P (additional_report_step_counted X)" using I' j PH(1,3) additional_report_step_inv[OF I'(1) I'(4) k]
      by (simp add: P_def X)
    show "(additional_report_step_counted X, X) \<in> measure (\<lambda>X. Phi_scan (fst X))"
      using j PH(1) by (simp add: X)
  next
    fix X assume "P X" "\<not> queue (fst X) \<noteq> []"
    then show "Q X" by (simp add: Q_def)
  qed simp
  then obtain st' a' c' where "report_phase_counted (st,a,c) = (st', a', c')" "Q (st', a', c')"
    by (cases "report_phase_counted (st,a,c)") (auto simp: report_phase_counted_def)
  then show ?thesis using that by (auto simp: Q_def P_def A_def C_def)
qed

lemma run_phase:
  assumes I: "inv_run k 0 st" and k: "k \<ge> 1" and i: "i \<le> n"
  obtains a' c' where "fold run_source_counted [0..<i] (st,a,c) = (fold run_source [0..<i] st, a', c')"
    "inv_run k i (fold run_source [0..<i] st)"
    "a' + Phi_settle (fold run_source [0..<i] st) \<le> a + Phi_settle st"
    "c' + Phi_scan (fold run_source [0..<i] st) + 2 * Phi_settle (fold run_source [0..<i] st)
      \<le> c + Phi_scan st + 2 * Phi_settle st"
proof -
  have "\<exists>a' c'. fold run_source_counted [0..<i] (st,a,c) = (fold run_source [0..<i] st, a', c') \<and>
    inv_run k i (fold run_source [0..<i] st) \<and>
    a' + Phi_settle (fold run_source [0..<i] st) \<le> a + Phi_settle st \<and>
    c' + Phi_scan (fold run_source [0..<i] st) + 2 * Phi_settle (fold run_source [0..<i] st)
      \<le> c + Phi_scan st + 2 * Phi_settle st"
    using i
  proof (induction i)
    case 0 then show ?case using I by simp
  next
    case (Suc i)
    let ?st = "fold run_source [0..<i] st"
    obtain a1 c1 where IH: "fold run_source_counted [0..<i] (st,a,c) = (?st, a1, c1)" "inv_run k i ?st"
      "a1 + Phi_settle ?st \<le> a + Phi_settle st"
      "c1 + Phi_scan ?st + 2 * Phi_settle ?st \<le> c + Phi_scan st + 2 * Phi_settle st"
      using Suc by auto
    have i: "i < n" using Suc.prems by simp
    have step: "\<exists>a2 c2. run_source_counted i (?st, a1, c1) = (run_source i ?st, a2, c2) \<and>
      a2 + Phi_settle (run_source i ?st) \<le> a1 + Phi_settle ?st \<and>
      c2 + Phi_scan (run_source i ?st) + 2 * Phi_settle (run_source i ?st)
        \<le> c1 + Phi_scan ?st + 2 * Phi_settle ?st"
    proof (cases "stack ?st i \<noteq> []")
      case False then show ?thesis by (simp add: run_source_counted_def run_source_def)
    next
      case True
      define x where "x = hd (stack ?st i)"
      have R: "unsettled ?st i = {} \<longrightarrow> stack ?st i = []"
        "unsettled ?st i \<noteq> {} \<longrightarrow> stack ?st i \<noteq> [] \<and> hd (stack ?st i) = next_target ?st i" "queue ?st = []"
        using IH(2) i by (auto simp: inv_run_def)
      have un: "unsettled ?st i \<noteq> {}" using R(1) True by blast
      have "x \<in> unsettled ?st i" using next_target_props(1)[OF un] R(2) un by (simp add: x_def)
      then have rx: "reachable i x" and nx: "\<not> settled ?st i x" by (auto simp: unsettled'_def)
      have xn: "x < n" using reachable_V[OF rx] i by auto
      obtain a2 c2 where S: "settle_counted i x (?st,a1,c1) = (settle i x ?st, a2, c2)"
        "a2 + Phi_settle (settle i x ?st) \<le> a1 + Phi_settle ?st"
        "c2 + Phi_scan (settle i x ?st) + 2 * Phi_settle (settle i x ?st)
          \<le> c1 + Phi_scan ?st + 2 * Phi_settle ?st"
        using settle_counted_pay[OF i xn nx R(3)] .
      show ?thesis using S True
        by (intro exI[of _ a2] exI[of _ c2]) (simp add: run_source_counted_def run_source_def x_def)
    qed
    then show ?case using IH run_source_inv[OF IH(2) i k] by auto
  qed
  then show ?thesis using that by blast
qed

lemma round_step:
  assumes I: "inv_round k st" and k: "k \<ge> 1"
  obtains st' a' c' where "round_counted (st,a,c) = (st', a', c')" "inv_round (Suc k) st'"
    "a' + Phi_settle st' \<le> a + Phi_settle st"
    "c' + Phi_scan st' + 2 * Phi_settle st' \<le> c + Phi_scan st + 2 * Phi_settle st + m"
proof -
  obtain st1 a1 c1 where R: "report_phase_counted (st,a,c) = (st1, a1, c1)"
    "inv_report k m st1" "queue st1 = []"
    "a1 + Phi_settle st1 \<le> a + Phi_settle st"
    "c1 + Phi_scan st1 + 2 * Phi_settle st1 \<le> c + Phi_scan st + 2 * Phi_settle st + m"
    using report_phase[OF I k] .
  have I1: "inv_run k 0 st1" using report_end_run[OF R(2,3) k] .
  obtain a2 c2 where U: "fold run_source_counted [0..<n] (st1,a1,c1) = (fold run_source [0..<n] st1, a2, c2)"
    "a2 + Phi_settle (fold run_source [0..<n] st1) \<le> a1 + Phi_settle st1"
    "c2 + Phi_scan (fold run_source [0..<n] st1) + 2 * Phi_settle (fold run_source [0..<n] st1)
      \<le> c1 + Phi_scan st1 + 2 * Phi_settle st1"
    using run_phase[OF I1 k order_refl] by metis
  have "round_counted (st,a,c) = (fold run_source [0..<n] st1, a2, c2)"
    using R(1) U(1) by (simp add: round_counted_def)
  then show ?thesis using that fold_run_inv[OF I1 k] R(4,5) U(2,3) by fastforce
qed

lemma rounds:
  obtains st a c where "(round_counted ^^ i) (fold init_source_counted [0..<n] (initial_state, 0, 0)) = (st, a, c)"
    "inv_round (Suc i) st"
    "a + Phi_settle st \<le> Phi_settle initial_state"
    "c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan initial_state + 2 * Phi_settle initial_state + i * m"
proof -
  have "\<exists>st a c. (round_counted ^^ i) (fold init_source_counted [0..<n] (initial_state, 0, 0)) = (st, a, c) \<and>
    inv_round (Suc i) st \<and> a + Phi_settle st \<le> Phi_settle initial_state \<and>
    c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan initial_state + 2 * Phi_settle initial_state + i * m"
  proof (induction i)
    case 0
    obtain a c where "fold init_source_counted [0..<n] (initial_state,0,0) = (fold init_source [0..<n] initial_state, a, c)"
      "a + Phi_settle (fold init_source [0..<n] initial_state) \<le> Phi_settle initial_state"
      "c + Phi_scan (fold init_source [0..<n] initial_state) + 2 * Phi_settle (fold init_source [0..<n] initial_state)
        \<le> Phi_scan initial_state + 2 * Phi_settle initial_state"
      using init_phase[OF order_refl] by metis
    then show ?case using init_inv by auto
  next
    case (Suc i)
    then obtain st a c where IH: "(round_counted ^^ i) (fold init_source_counted [0..<n] (initial_state, 0, 0)) = (st, a, c)"
      "inv_round (Suc i) st" "a + Phi_settle st \<le> Phi_settle initial_state"
      "c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan initial_state + 2 * Phi_settle initial_state + i * m"
      by blast
    obtain st' a' c' where S: "round_counted (st,a,c) = (st', a', c')" "inv_round (Suc (Suc i)) st'"
      "a' + Phi_settle st' \<le> a + Phi_settle st"
      "c' + Phi_scan st' + 2 * Phi_settle st' \<le> c + Phi_scan st + 2 * Phi_settle st + m"
      using round_step[OF IH(2)] by (metis le_add1 plus_1_eq_Suc)
    show ?case using IH S by (intro exI[of _ st'] exI[of _ a'] exI[of _ c']) auto
  qed
  then show ?thesis using that by blast
qed

subsection \<open>Main theorems\<close>

theorem prr_correct:
  assumes "v < n"
  shows "distance (fst prr) v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent (fst prr) v z = tree_parent v z"
proof -
  obtain st a c where R: "prr = (st, a, c)" "inv_round (Suc (n - 1)) st"
    using rounds[of "n - 1"] unfolding prr_def by metis
  have k: "Suc (n - 1) \<ge> n" by simp
  show "distance (fst prr) v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> parent (fst prr) v z = tree_parent v z"
    using final_correct[OF R(2) k assms] R(1) by auto
qed

theorem prr_weight_ops:
  "fst (snd prr) \<le> n * (n + m)"
  "snd (snd prr) \<le> 2 * n * (n + m) + 2 * n * m"
proof -
  obtain st a c where R: "prr = (st, a, c)"
    "a + Phi_settle st \<le> Phi_settle initial_state"
    "c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan initial_state + 2 * Phi_settle initial_state + (n - 1) * m"
    using rounds[of "n - 1"] unfolding prr_def by metis
  have S: "Phi_settle initial_state \<le> n * (n + m)" by (rule Phi_settle_le)
  have C: "Phi_scan initial_state \<le> n * m" by (rule Phi_scan_le_empty) (simp add: initial_state_def)
  have M: "(n - 1) * m \<le> n * m" by simp
  show "fst (snd prr) \<le> n * (n + m)" using R(1,2) S by simp
  have S2: "2 * Phi_settle initial_state \<le> 2 * n * (n + m)" using S by simp
  have "c \<le> 2 * n * (n + m) + 2 * n * m" using R(3) S2 C M by linarith
  then show "snd (snd prr) \<le> 2 * n * (n + m) + 2 * n * m" using R(1) by simp
qed

end

subsection \<open>Instances\<close>

text \<open>The theorems hold for every weight type of class \<open>weight\<close>; for
  illustration, real-valued weights:\<close>

corollary prr_real:
  fixes w :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes "prr_algo n es w" "v < n"
  shows "distance (fst (prr_algo.prr n es w)) v z = weighted_graph.delta n (set es) w v z"
    "fst (snd (prr_algo.prr n es w)) \<le> n * (n + length es)"
    "snd (snd (prr_algo.prr n es w)) \<le> 2 * n * (n + length es) + 2 * n * length es"
  using prr_algo.prr_correct(1)[OF assms] prr_algo.prr_weight_ops[OF assms(1)] by auto

end
