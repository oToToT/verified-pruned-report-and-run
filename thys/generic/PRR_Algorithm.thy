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

type_synonym 'w cst = "'w prr_st \<times> nat \<times> nat"

context prr_algo
begin

subsection \<open>Instrumented steps\<close>

definition relaxN :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w cst \<Rightarrow> 'w cst" where
  "relaxN s x t X = (case X of (st, a, c) \<Rightarrow>
     (relax s x t st, if sset st s t then (a, c) else (Suc a, Suc c)))"

definition offerN :: "nat \<Rightarrow> nat \<Rightarrow> 'w cst \<Rightarrow> 'w cst" where
  "offerN s t X = (case X of (st, a, c) \<Rightarrow>
     (offer s t st, a, if sset st s t \<or> sD st s t = None then c else Suc c))"

definition settleN :: "nat \<Rightarrow> nat \<Rightarrow> 'w cst \<Rightarrow> 'w cst" where
  "settleN s x X = (case X of (st, a, c) \<Rightarrow>
     (case fold (relaxN s x) (out x) (settle_mark s x st, a, c) of
        (st', a', c') \<Rightarrow> (pop_settled s st', a', c')))"

definition ireport_edgeN :: "nat \<Rightarrow> 'w cst \<Rightarrow> 'w cst" where
  "ireport_edgeN e X = (case X of (st, a, c) \<Rightarrow> (let s = fst (es!e); u = snd (es!e);
     p = skip st s u (sptr st e);
     st1 = st\<lparr>sptr := (sptr st)(e := p)\<rparr> in
     if p < length (sL st u) then offerN s (sL st u ! p) (st1, a, c)
     else if sH st u \<noteq> [] then offerN s (hd (sH st u)) (st1, a, c) else (st1, a, c)))"

definition pop_stepN :: "'w cst \<Rightarrow> 'w cst" where
  "pop_stepN X = (case X of (st, a, c) \<Rightarrow> (let u = hd (sQ st); st1 = st\<lparr>sQ := tl (sQ st)\<rparr>;
     t = hd (sH st u); x = sP st u t in
     fold (\<lambda>s. offerN s t) (sC st x u) (st1, a, c)))"

definition run_srcN :: "nat \<Rightarrow> 'w cst \<Rightarrow> 'w cst" where
  "run_srcN s X = (if sH (fst X) s \<noteq> [] then settleN s (hd (sH (fst X) s)) X else X)"

definition init_srcN :: "nat \<Rightarrow> 'w cst \<Rightarrow> 'w cst" where
  "init_srcN s X = (case X of (st, a, c) \<Rightarrow>
     settleN s s (st\<lparr>sD := upd2 (sD st) s s (Some (0,0))\<rparr>, a, c))"

text \<open>Report: Initial Report over all edges, then Additional Report until
  \<open>Q\<close> is empty. Termination of the loop is proved below (\<open>Phi_scan\<close>
  decreases).\<close>
definition report_phaseN :: "'w cst \<Rightarrow> 'w cst" where
  "report_phaseN X = while (\<lambda>X. sQ (fst X) \<noteq> []) pop_stepN (fold ireport_edgeN [0..<m] X)"

definition roundN :: "'w cst \<Rightarrow> 'w cst" where
  "roundN X = fold run_srcN [0..<n] (report_phaseN X)"

text \<open>The algorithm: state, number of weight additions, number of key comparisons.\<close>
definition prr :: "'w cst" where
  "prr = (roundN ^^ (n - 1)) (fold init_srcN [0..<n] (init_st, 0, 0))"

subsection \<open>The instrumented steps compute the elementary steps\<close>

lemma relaxN_eq: "\<exists>j\<le>1. relaxN s x t (st,a,c) = (relax s x t st, a + j, c + j)"
proof (cases "sset st s t")
  case True then show ?thesis by (intro exI[of _ 0]) (simp add: relaxN_def)
next
  case False then show ?thesis by (intro exI[of _ 1]) (simp add: relaxN_def)
qed

lemma fold_relaxN:
  "\<exists>j\<le>length ts. fold (relaxN s x) ts (st,a,c) = (fold (relax s x) ts st, a + j, c + j)"
proof (induction ts arbitrary: st a c)
  case Nil then show ?case by simp
next
  case (Cons t ts)
  obtain j where j: "j \<le> 1" "relaxN s x t (st,a,c) = (relax s x t st, a + j, c + j)"
    using relaxN_eq by blast
  obtain j' where j': "j' \<le> length ts"
    "fold (relaxN s x) ts (relax s x t st, a + j, c + j)
      = (fold (relax s x) ts (relax s x t st), a + j + j', c + j + j')"
    using Cons.IH by blast
  show ?case using j j' by (intro exI[of _ "j + j'"]) (simp add: add.assoc)
qed

lemma settleN_eq: "\<exists>j\<le>deg x. settleN s x (st,a,c) = (settle s x st, a + j, c + j)"
proof -
  obtain j where "j \<le> deg x" "fold (relaxN s x) (out x) (settle_mark s x st, a, c)
      = (fold (relax s x) (out x) (settle_mark s x st), a + j, c + j)"
    using fold_relaxN by blast
  then show ?thesis by (intro exI[of _ j]) (simp add: settleN_def settle_def relax_all_def)
qed

lemma offerN_eq: "\<exists>j\<le>1. offerN s t (st,a,c) = (offer s t st, a, c + j)"
proof (cases "sset st s t \<or> sD st s t = None")
  case True then show ?thesis by (intro exI[of _ 0]) (simp add: offerN_def)
next
  case False then show ?thesis by (intro exI[of _ 1]) (simp add: offerN_def)
qed

lemma fold_offerN:
  "\<exists>j\<le>length ss. fold (\<lambda>s. offerN s t) ss (st,a,c) = (fold (\<lambda>s. offer s t) ss st, a, c + j)"
proof (induction ss arbitrary: st c)
  case Nil then show ?case by simp
next
  case (Cons s ss)
  obtain j where j: "j \<le> 1" "offerN s t (st,a,c) = (offer s t st, a, c + j)"
    using offerN_eq by blast
  obtain j' where j': "j' \<le> length ss"
    "fold (\<lambda>s. offerN s t) ss (offer s t st, a, c + j)
      = (fold (\<lambda>s. offer s t) ss (offer s t st), a, c + j + j')"
    using Cons.IH by blast
  show ?case using j j' by (intro exI[of _ "j + j'"]) (simp add: add.assoc)
qed

lemma ireport_edgeN_eq: "\<exists>j\<le>1. ireport_edgeN e (st,a,c) = (ireport_edge e st, a, c + j)"
proof -
  define s where "s = fst (es!e)"
  define u where "u = snd (es!e)"
  define p where "p = skip st s u (sptr st e)"
  define st1 where "st1 = st\<lparr>sptr := (sptr st)(e := p)\<rparr>"
  have N: "ireport_edgeN e (st,a,c) = (if p < length (sL st u) then offerN s (sL st u ! p) (st1, a, c)
     else if sH st u \<noteq> [] then offerN s (hd (sH st u)) (st1, a, c) else (st1, a, c))"
    by (simp add: ireport_edgeN_def s_def u_def p_def st1_def Let_def)
  have P: "ireport_edge e st = (if p < length (sL st u) then offer s (sL st u ! p) st1
     else if sH st u \<noteq> [] then offer s (hd (sH st u)) st1 else st1)"
    by (simp add: ireport_edge_def s_def u_def p_def st1_def Let_def)
  show ?thesis
  proof (cases "p < length (sL st u)")
    case True then show ?thesis unfolding N P using offerN_eq by simp
  next
    case False
    then show ?thesis
    proof (cases "sH st u \<noteq> []")
      case True then show ?thesis unfolding N P using offerN_eq \<open>\<not> p < _\<close> by simp
    next
      case False then show ?thesis unfolding N P using \<open>\<not> p < _\<close> by (intro exI[of _ 0]) simp
    qed
  qed
qed

lemma fold_ireport_edgeN:
  "\<exists>j\<le>length es'. fold ireport_edgeN es' (st,a,c) = (fold ireport_edge es' st, a, c + j)"
proof (induction es' arbitrary: st c)
  case Nil then show ?case by simp
next
  case (Cons e es')
  obtain j where j: "j \<le> 1" "ireport_edgeN e (st,a,c) = (ireport_edge e st, a, c + j)"
    using ireport_edgeN_eq by blast
  obtain j' where j': "j' \<le> length es'"
    "fold ireport_edgeN es' (ireport_edge e st, a, c + j)
      = (fold ireport_edge es' (ireport_edge e st), a, c + j + j')"
    using Cons.IH by blast
  show ?case using j j' by (intro exI[of _ "j + j'"]) (simp add: add.assoc)
qed

lemma pop_stepN_eq:
  "\<exists>j\<le>length (sC st (sP st (hd (sQ st)) (hd (sH st (hd (sQ st))))) (hd (sQ st))).
     pop_stepN (st,a,c) = (pop_step st, a, c + j)"
proof -
  let ?u = "hd (sQ st)"
  let ?t = "hd (sH st ?u)"
  let ?x = "sP st ?u ?t"
  obtain j where "j \<le> length (sC st ?x ?u)"
    "fold (\<lambda>s. offerN s ?t) (sC st ?x ?u) (st\<lparr>sQ := tl (sQ st)\<rparr>, a, c)
      = (fold (\<lambda>s. offer s ?t) (sC st ?x ?u) (st\<lparr>sQ := tl (sQ st)\<rparr>), a, c + j)"
    using fold_offerN by blast
  then show ?thesis by (intro exI[of _ j]) (simp add: pop_stepN_def pop_step_def Let_def)
qed

subsection \<open>Potentials paying for the weight operations\<close>

lemma Phi_upd_D:
  "Phi_settle (st\<lparr>sD := D\<rparr>) = Phi_settle st" "Phi_scan (st\<lparr>sD := D\<rparr>) = Phi_scan st"
  by (simp_all add: Phi_settle_def Phi_scan_def avail_def cong: if_cong)

text \<open>A \<open>Settle\<close> of an unsettled vertex pays for its additions and comparisons
  from \<open>Phi_settle\<close>.\<close>
lemma settleN_pay:
  assumes "v < n" "x < n" "\<not> sset st v x" "sQ st = []"
  obtains a' c' where "settleN v x (st,a,c) = (settle v x st, a', c')"
    "a' + Phi_settle (settle v x st) \<le> a + Phi_settle st"
    "c' + Phi_scan (settle v x st) + 2 * Phi_settle (settle v x st)
      \<le> c + Phi_scan st + 2 * Phi_settle st"
proof -
  obtain j where j: "j \<le> deg x" "settleN v x (st,a,c) = (settle v x st, a + j, c + j)"
    using settleN_eq by blast
  have 1: "Phi_settle (settle v x st) + Suc (deg x) = Phi_settle st"
    using Phi_settle_settle[OF assms(1-3)] .
  have 2: "Phi_scan (settle v x st) \<le> Phi_scan st + deg x"
    using Phi_scan_settle[OF assms(4)] .
  show ?thesis using that[OF j(2)] j(1) 1 2 by linarith
qed

subsection \<open>Phases\<close>

lemma init_phase:
  assumes "i \<le> n"
  obtains a c where "fold init_srcN [0..<i] (init_st,0,0) = (fold init_src [0..<i] init_st, a, c)"
    "inv_init i (fold init_src [0..<i] init_st)"
    "a + Phi_settle (fold init_src [0..<i] init_st) \<le> Phi_settle init_st"
    "c + Phi_scan (fold init_src [0..<i] init_st) + 2 * Phi_settle (fold init_src [0..<i] init_st)
      \<le> Phi_scan init_st + 2 * Phi_settle init_st"
proof -
  have "\<exists>a c. fold init_srcN [0..<i] (init_st,0,0) = (fold init_src [0..<i] init_st, a, c) \<and>
    inv_init i (fold init_src [0..<i] init_st) \<and>
    a + Phi_settle (fold init_src [0..<i] init_st) \<le> Phi_settle init_st \<and>
    c + Phi_scan (fold init_src [0..<i] init_st) + 2 * Phi_settle (fold init_src [0..<i] init_st)
      \<le> Phi_scan init_st + 2 * Phi_settle init_st"
    using assms
  proof (induction i)
    case 0 then show ?case using inv_init_0 by simp
  next
    case (Suc i)
    let ?st = "fold init_src [0..<i] init_st"
    obtain a c where IH: "fold init_srcN [0..<i] (init_st,0,0) = (?st, a, c)" "inv_init i ?st"
      "a + Phi_settle ?st \<le> Phi_settle init_st"
      "c + Phi_scan ?st + 2 * Phi_settle ?st \<le> Phi_scan init_st + 2 * Phi_settle init_st"
      using Suc by auto
    have i: "i < n" using Suc.prems by simp
    define st0 where "st0 = ?st\<lparr>sD := upd2 (sD ?st) i i (Some (0,0))\<rparr>"
    have ns: "\<not> sset st0 i i" "sQ st0 = []" using IH(2) i by (auto simp: inv_init_def st0_def)
    obtain a' c' where S: "settleN i i (st0,a,c) = (settle i i st0, a', c')"
      "a' + Phi_settle (settle i i st0) \<le> a + Phi_settle st0"
      "c' + Phi_scan (settle i i st0) + 2 * Phi_settle (settle i i st0)
        \<le> c + Phi_scan st0 + 2 * Phi_settle st0"
      using settleN_pay[OF i i ns] .
    have eqN: "init_srcN i (?st, a, c) = (init_src i ?st, a', c')"
      using S(1) by (simp add: init_srcN_def init_src_def st0_def)
    have P0: "Phi_settle st0 = Phi_settle ?st" "Phi_scan st0 = Phi_scan ?st"
      unfolding st0_def by (rule Phi_upd_D)+
    have st': "settle i i st0 = init_src i ?st" by (simp add: init_src_def st0_def)
    show ?case
      using IH eqN S(2,3) P0 st' init_src_inv[OF IH(2) i] by (intro exI[of _ a'] exI[of _ c']) auto
  qed
  then show ?thesis using that by blast
qed

lemma ireport_phase:
  assumes I: "inv_round k st" and k: "k \<ge> 1" and j: "j \<le> m"
  obtains c' where "fold ireport_edgeN [0..<j] (st,a,c) = (fold ireport_edge [0..<j] st, a, c')"
    "inv_rep k j (fold ireport_edge [0..<j] st)"
    "c' + Phi_scan (fold ireport_edge [0..<j] st) \<le> c + Phi_scan st + j"
    "Phi_settle (fold ireport_edge [0..<j] st) = Phi_settle st"
proof -
  have "\<exists>c'. fold ireport_edgeN [0..<j] (st,a,c) = (fold ireport_edge [0..<j] st, a, c') \<and>
    inv_rep k j (fold ireport_edge [0..<j] st) \<and>
    c' + Phi_scan (fold ireport_edge [0..<j] st) \<le> c + Phi_scan st + j \<and>
    Phi_settle (fold ireport_edge [0..<j] st) = Phi_settle st"
    using j
  proof (induction j)
    case 0 then show ?case using inv_round_rep[OF I] by simp
  next
    case (Suc j)
    let ?st = "fold ireport_edge [0..<j] st"
    obtain c' where IH: "fold ireport_edgeN [0..<j] (st,a,c) = (?st, a, c')" "inv_rep k j ?st"
      "c' + Phi_scan ?st \<le> c + Phi_scan st + j" "Phi_settle ?st = Phi_settle st"
      using Suc by auto
    have jm: "j < m" using Suc.prems by simp
    obtain i where i: "i \<le> 1" "ireport_edgeN j (?st,a,c') = (ireport_edge j ?st, a, c' + i)"
      using ireport_edgeN_eq by blast
    note PH = ireport_edge_Phi[OF IH(2) jm]
    show ?case
      using IH i PH(2,4) ireport_edge_inv[OF IH(2) jm k]
      by (intro exI[of _ "c' + i"]) auto
  qed
  then show ?thesis using that by blast
qed

lemma report_phase:
  assumes I: "inv_round k st" and k: "k \<ge> 1"
  obtains st' a' c' where "report_phaseN (st,a,c) = (st', a', c')"
    "inv_rep k m st'" "sQ st' = []"
    "a' + Phi_settle st' \<le> a + Phi_settle st"
    "c' + Phi_scan st' + 2 * Phi_settle st' \<le> c + Phi_scan st + 2 * Phi_settle st + m"
proof -
  obtain c1 where R: "fold ireport_edgeN [0..<m] (st,a,c) = (fold ireport_edge [0..<m] st, a, c1)"
    "inv_rep k m (fold ireport_edge [0..<m] st)"
    "c1 + Phi_scan (fold ireport_edge [0..<m] st) \<le> c + Phi_scan st + m"
    "Phi_settle (fold ireport_edge [0..<m] st) = Phi_settle st"
    using ireport_phase[OF I k order_refl] .
  define A where "A = a + Phi_settle st"
  define C where "C = c + Phi_scan st + 2 * Phi_settle st + m"
  define P where "P X \<longleftrightarrow> (case X of (st', a', c') \<Rightarrow> inv_rep k m st' \<and>
     a' + Phi_settle st' \<le> A \<and> c' + Phi_scan st' + 2 * Phi_settle st' \<le> C)" for X :: "'w cst"
  define Q where "Q X \<longleftrightarrow> P X \<and> sQ (fst X) = []" for X :: "'w cst"
  have "Q (while (\<lambda>X. sQ (fst X) \<noteq> []) pop_stepN (fold ireport_edgeN [0..<m] (st,a,c)))"
  proof (rule while_rule[where P = P and r = "measure (\<lambda>X. Phi_scan (fst X))"])
    show "P (fold ireport_edgeN [0..<m] (st,a,c))"
      using R by (simp add: P_def A_def C_def)
  next
    fix X assume P: "P X" and b: "sQ (fst X) \<noteq> []"
    obtain st' a' c' where X: "X = (st', a', c')" by (cases X) auto
    have I': "inv_rep k m st'" "a' + Phi_settle st' \<le> A"
      "c' + Phi_scan st' + 2 * Phi_settle st' \<le> C" "sQ st' \<noteq> []"
      using P b by (auto simp: P_def X)
    obtain j where j: "j \<le> length (sC st' (sP st' (hd (sQ st')) (hd (sH st' (hd (sQ st'))))) (hd (sQ st')))"
      "pop_stepN (st',a',c') = (pop_step st', a', c' + j)"
      using pop_stepN_eq by blast
    note PH = pop_step_Phi[OF I'(1) I'(4)]
    show "P (pop_stepN X)" using I' j PH(1,3) pop_step_inv[OF I'(1) I'(4) k]
      by (simp add: P_def X)
    show "(pop_stepN X, X) \<in> measure (\<lambda>X. Phi_scan (fst X))"
      using j PH(1) by (simp add: X)
  next
    fix X assume "P X" "\<not> sQ (fst X) \<noteq> []"
    then show "Q X" by (simp add: Q_def)
  qed simp
  then obtain st' a' c' where "report_phaseN (st,a,c) = (st', a', c')" "Q (st', a', c')"
    by (cases "report_phaseN (st,a,c)") (auto simp: report_phaseN_def)
  then show ?thesis using that by (auto simp: Q_def P_def A_def C_def)
qed

lemma run_phase:
  assumes I: "inv_run k 0 st" and k: "k \<ge> 1" and i: "i \<le> n"
  obtains a' c' where "fold run_srcN [0..<i] (st,a,c) = (fold run_src [0..<i] st, a', c')"
    "inv_run k i (fold run_src [0..<i] st)"
    "a' + Phi_settle (fold run_src [0..<i] st) \<le> a + Phi_settle st"
    "c' + Phi_scan (fold run_src [0..<i] st) + 2 * Phi_settle (fold run_src [0..<i] st)
      \<le> c + Phi_scan st + 2 * Phi_settle st"
proof -
  have "\<exists>a' c'. fold run_srcN [0..<i] (st,a,c) = (fold run_src [0..<i] st, a', c') \<and>
    inv_run k i (fold run_src [0..<i] st) \<and>
    a' + Phi_settle (fold run_src [0..<i] st) \<le> a + Phi_settle st \<and>
    c' + Phi_scan (fold run_src [0..<i] st) + 2 * Phi_settle (fold run_src [0..<i] st)
      \<le> c + Phi_scan st + 2 * Phi_settle st"
    using i
  proof (induction i)
    case 0 then show ?case using I by simp
  next
    case (Suc i)
    let ?st = "fold run_src [0..<i] st"
    obtain a1 c1 where IH: "fold run_srcN [0..<i] (st,a,c) = (?st, a1, c1)" "inv_run k i ?st"
      "a1 + Phi_settle ?st \<le> a + Phi_settle st"
      "c1 + Phi_scan ?st + 2 * Phi_settle ?st \<le> c + Phi_scan st + 2 * Phi_settle st"
      using Suc by auto
    have i: "i < n" using Suc.prems by simp
    have step: "\<exists>a2 c2. run_srcN i (?st, a1, c1) = (run_src i ?st, a2, c2) \<and>
      a2 + Phi_settle (run_src i ?st) \<le> a1 + Phi_settle ?st \<and>
      c2 + Phi_scan (run_src i ?st) + 2 * Phi_settle (run_src i ?st)
        \<le> c1 + Phi_scan ?st + 2 * Phi_settle ?st"
    proof (cases "sH ?st i \<noteq> []")
      case False then show ?thesis by (simp add: run_srcN_def run_src_def)
    next
      case True
      define x where "x = hd (sH ?st i)"
      have R: "unset ?st i = {} \<longrightarrow> sH ?st i = []"
        "unset ?st i \<noteq> {} \<longrightarrow> sH ?st i \<noteq> [] \<and> hd (sH ?st i) = tgt ?st i" "sQ ?st = []"
        using IH(2) i by (auto simp: inv_run_def)
      have un: "unset ?st i \<noteq> {}" using R(1) True by blast
      have "x \<in> unset ?st i" using tgt_props(1)[OF un] R(2) un by (simp add: x_def)
      then have rx: "reachable i x" and nx: "\<not> sset ?st i x" by (auto simp: unset'_def)
      have xn: "x < n" using reachable_V[OF rx] i by auto
      obtain a2 c2 where S: "settleN i x (?st,a1,c1) = (settle i x ?st, a2, c2)"
        "a2 + Phi_settle (settle i x ?st) \<le> a1 + Phi_settle ?st"
        "c2 + Phi_scan (settle i x ?st) + 2 * Phi_settle (settle i x ?st)
          \<le> c1 + Phi_scan ?st + 2 * Phi_settle ?st"
        using settleN_pay[OF i xn nx R(3)] .
      show ?thesis using S True
        by (intro exI[of _ a2] exI[of _ c2]) (simp add: run_srcN_def run_src_def x_def)
    qed
    then show ?case using IH run_src_inv[OF IH(2) i k] by auto
  qed
  then show ?thesis using that by blast
qed

lemma round_step:
  assumes I: "inv_round k st" and k: "k \<ge> 1"
  obtains st' a' c' where "roundN (st,a,c) = (st', a', c')" "inv_round (Suc k) st'"
    "a' + Phi_settle st' \<le> a + Phi_settle st"
    "c' + Phi_scan st' + 2 * Phi_settle st' \<le> c + Phi_scan st + 2 * Phi_settle st + m"
proof -
  obtain st1 a1 c1 where R: "report_phaseN (st,a,c) = (st1, a1, c1)"
    "inv_rep k m st1" "sQ st1 = []"
    "a1 + Phi_settle st1 \<le> a + Phi_settle st"
    "c1 + Phi_scan st1 + 2 * Phi_settle st1 \<le> c + Phi_scan st + 2 * Phi_settle st + m"
    using report_phase[OF I k] .
  have I1: "inv_run k 0 st1" using report_end_run[OF R(2,3) k] .
  obtain a2 c2 where U: "fold run_srcN [0..<n] (st1,a1,c1) = (fold run_src [0..<n] st1, a2, c2)"
    "a2 + Phi_settle (fold run_src [0..<n] st1) \<le> a1 + Phi_settle st1"
    "c2 + Phi_scan (fold run_src [0..<n] st1) + 2 * Phi_settle (fold run_src [0..<n] st1)
      \<le> c1 + Phi_scan st1 + 2 * Phi_settle st1"
    using run_phase[OF I1 k order_refl] by metis
  have "roundN (st,a,c) = (fold run_src [0..<n] st1, a2, c2)"
    using R(1) U(1) by (simp add: roundN_def)
  then show ?thesis using that fold_run_inv[OF I1 k] R(4,5) U(2,3) by fastforce
qed

lemma rounds:
  obtains st a c where "(roundN ^^ i) (fold init_srcN [0..<n] (init_st, 0, 0)) = (st, a, c)"
    "inv_round (Suc i) st"
    "a + Phi_settle st \<le> Phi_settle init_st"
    "c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan init_st + 2 * Phi_settle init_st + i * m"
proof -
  have "\<exists>st a c. (roundN ^^ i) (fold init_srcN [0..<n] (init_st, 0, 0)) = (st, a, c) \<and>
    inv_round (Suc i) st \<and> a + Phi_settle st \<le> Phi_settle init_st \<and>
    c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan init_st + 2 * Phi_settle init_st + i * m"
  proof (induction i)
    case 0
    obtain a c where "fold init_srcN [0..<n] (init_st,0,0) = (fold init_src [0..<n] init_st, a, c)"
      "a + Phi_settle (fold init_src [0..<n] init_st) \<le> Phi_settle init_st"
      "c + Phi_scan (fold init_src [0..<n] init_st) + 2 * Phi_settle (fold init_src [0..<n] init_st)
        \<le> Phi_scan init_st + 2 * Phi_settle init_st"
      using init_phase[OF order_refl] by metis
    then show ?case using init_inv by auto
  next
    case (Suc i)
    then obtain st a c where IH: "(roundN ^^ i) (fold init_srcN [0..<n] (init_st, 0, 0)) = (st, a, c)"
      "inv_round (Suc i) st" "a + Phi_settle st \<le> Phi_settle init_st"
      "c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan init_st + 2 * Phi_settle init_st + i * m"
      by blast
    obtain st' a' c' where S: "roundN (st,a,c) = (st', a', c')" "inv_round (Suc (Suc i)) st'"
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
  shows "sD (fst prr) v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> sP (fst prr) v z = pred v z"
proof -
  obtain st a c where R: "prr = (st, a, c)" "inv_round (Suc (n - 1)) st"
    using rounds[of "n - 1"] unfolding prr_def by metis
  have k: "Suc (n - 1) \<ge> n" by simp
  show "sD (fst prr) v z = \<delta> v z"
    "reachable v z \<Longrightarrow> z \<noteq> v \<Longrightarrow> sP (fst prr) v z = pred v z"
    using final_correct[OF R(2) k assms] R(1) by auto
qed

theorem prr_weight_ops:
  "fst (snd prr) \<le> n * (n + m)"
  "snd (snd prr) \<le> 2 * n * (n + m) + 2 * n * m"
proof -
  obtain st a c where R: "prr = (st, a, c)"
    "a + Phi_settle st \<le> Phi_settle init_st"
    "c + Phi_scan st + 2 * Phi_settle st \<le> Phi_scan init_st + 2 * Phi_settle init_st + (n - 1) * m"
    using rounds[of "n - 1"] unfolding prr_def by metis
  have S: "Phi_settle init_st \<le> n * (n + m)" by (rule Phi_settle_le)
  have C: "Phi_scan init_st \<le> n * m" by (rule Phi_scan_le_empty) (simp add: init_st_def)
  have M: "(n - 1) * m \<le> n * m" by simp
  show "fst (snd prr) \<le> n * (n + m)" using R(1,2) S by simp
  have S2: "2 * Phi_settle init_st \<le> 2 * n * (n + m)" using S by simp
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
  shows "sD (fst (prr_algo.prr n es w)) v z = prr_graph.delta n (set es) w v z"
    "fst (snd (prr_algo.prr n es w)) \<le> n * (n + length es)"
    "snd (snd (prr_algo.prr n es w)) \<le> 2 * n * (n + length es) + 2 * n * length es"
  using prr_algo.prr_correct(1)[OF assms] prr_algo.prr_weight_ops[OF assms(1)] by auto

end
