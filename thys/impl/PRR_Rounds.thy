section \<open>The rounds of PR\&R\<close>
theory PRR_Rounds
  imports PRR_Loops
begin


subsection \<open>Programs\<close>

definition skip_settled_cond :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "skip_settled_cond n mem s u p = doN {
     len \<leftarrow> read_settled_order_length mem u;
     b \<leftarrow> less_op p len;
     MIf b (doN {
       z \<leftarrow> read_settled_order n mem u p;
       ns \<leftarrow> read_unsettled n mem s z;
       MIf ns (RETURNT False) (RETURNT True) }) (RETURNT False) }"

definition skip_settled_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "skip_settled_prog n mem s u p0 = monadic_WHILEIT (\<lambda>_. True) (skip_settled_cond n mem s u) (\<lambda>p. add_op p 1) p0"

definition initial_report_edge_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "initial_report_edge_prog n mem x j = doN {
     u \<leftarrow> read_target mem j;
     p0 \<leftarrow> read_edge_pointer mem j;
     p \<leftarrow> skip_settled_prog n mem x u p0;
     mem \<leftarrow> write_edge_pointer mem j p;
     len \<leftarrow> read_settled_order_length mem u;
     b \<leftarrow> less_op p len;
     MIf b (doN { t \<leftarrow> read_settled_order n mem u p; offer_prog n mem x t })
       (doN {
         he \<leftarrow> read_stack_empty mem u;
         MIf he (RETURNT mem) (doN { t \<leftarrow> read_stack_top mem u; offer_prog n mem x t }) }) }"

definition initial_report_body :: "nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "initial_report_body n st = (case st of (x, j, mem) \<Rightarrow> doN {
     x1 \<leftarrow> add_op x 1;
     hi \<leftarrow> read_offset mem x1;
     b \<leftarrow> less_op j hi;
     MIf b (doN {
       mem \<leftarrow> initial_report_edge_prog n mem x j;
       j \<leftarrow> add_op j 1;
       RETURNT (x, j, mem) })
     (RETURNT (x1, j, mem)) })"

definition initial_report_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "initial_report_prog n m mem = doN {
     (x, j, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, mem). less_op j m) (initial_report_body n) (0, 0, mem);
     RETURNT mem }"

text \<open>The parameter \<open>u\<close> is not used by the code; it names the list \<open>C[x,u]\<close> being walked.\<close>
definition scan_sources_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "scan_sources_body n x u t st = (case st of (k, c, mem) \<Rightarrow> doN {
     s \<leftarrow> sub_op c 1;
     mem \<leftarrow> offer_prog n mem s t;
     c \<leftarrow> read_sources_via_next n mem x s;
     k \<leftarrow> add_op k 1;
     RETURNT (k, c, mem) })"

definition additional_report_step_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "additional_report_step_prog n mem = doN {
     (mem, u) \<leftarrow> queue_pop_prog mem;
     t \<leftarrow> read_stack_top mem u;
     x \<leftarrow> read_parent n mem u t;
     c \<leftarrow> read_sources_via_head n mem x u;
     (k, c, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, mem). less_op 0 c) (scan_sources_body n x u t) (0, c, mem);
     RETURNT mem }"

definition queue_nonempty :: "nat list \<Rightarrow> (bool, ecost) nrest" where
  "queue_nonempty mem = doN { e \<leftarrow> read_queue_empty mem; MIf e (RETURNT False) (RETURNT True) }"

definition pop_all_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "pop_all_prog n mem = monadic_WHILEIT (\<lambda>_. True) queue_nonempty (additional_report_step_prog n) mem"

definition run_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "run_body n st = (case st of (i, mem) \<Rightarrow> doN {
     he \<leftarrow> read_stack_empty mem i;
     mem \<leftarrow> MIf he (RETURNT mem) (doN { x \<leftarrow> read_stack_top mem i; settle_prog n mem i x });
     i \<leftarrow> add_op i 1;
     RETURNT (i, mem) })"

definition run_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "run_prog n mem = doN {
     (i, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem). less_op i n) (run_body n) (0, mem);
     RETURNT mem }"

definition round_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "round_prog n mem = doN {
     m \<leftarrow> read_offset mem n;
     mem \<leftarrow> initial_report_prog n m mem;
     mem \<leftarrow> pop_all_prog n mem;
     run_prog n mem }"

definition rounds_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "rounds_body n st = (case st of (k, mem) \<Rightarrow> doN {
     mem \<leftarrow> round_prog n mem;
     k \<leftarrow> add_op k 1;
     RETURNT (k, mem) })"

definition rounds_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "rounds_prog n mem = doN {
     (k, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, mem). less_op k n) (rounds_body n) (1, mem);
     RETURNT mem }"

definition init_body :: "nat \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "init_body n st = (case st of (s, mem) \<Rightarrow> doN {
     mem \<leftarrow> write_distance n mem s s 0 0;
     mem \<leftarrow> settle_prog n mem s s;
     s \<leftarrow> add_op s 1;
     RETURNT (s, mem) })"

definition init_prog :: "nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "init_prog n mem = doN {
     (s, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem). less_op s n) (init_body n) (0, mem);
     RETURNT mem }"

sepref_register skip_settled_cond skip_settled_prog initial_report_edge_prog initial_report_body initial_report_prog scan_sources_body additional_report_step_prog queue_nonempty pop_all_prog
  run_body run_prog round_prog rounds_body rounds_prog init_body init_prog

sepref_def skip_settled_cond_impl is "uncurry4 skip_settled_cond" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding skip_settled_cond_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def skip_settled_impl is "uncurry4 skip_settled_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_assn"
  unfolding skip_settled_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def initial_report_edge_impl is "uncurry3 initial_report_edge_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding initial_report_edge_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def initial_report_body_impl is "uncurry initial_report_body" :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding initial_report_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def initial_report_impl is "uncurry2 initial_report_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding initial_report_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def scan_sources_body_impl is "uncurry4 scan_sources_body" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding scan_sources_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def additional_report_step_impl is "uncurry additional_report_step_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding additional_report_step_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def queue_nonempty_impl is "queue_nonempty" :: "nat64_array_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding queue_nonempty_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def pop_all_impl is "uncurry pop_all_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding pop_all_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_body_impl is "uncurry run_body" :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding run_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def run_impl is "uncurry run_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding run_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def round_impl is "uncurry round_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding round_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rounds_body_impl is "uncurry rounds_body" :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding rounds_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def rounds_impl is "uncurry rounds_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding rounds_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def init_body_impl is "uncurry init_body" :: "nat64_assn\<^sup>k *\<^sub>a (nat64_assn \<times>\<^sub>a nat64_array_assn)\<^sup>d \<rightarrow>\<^sub>a nat64_assn \<times>\<^sub>a nat64_array_assn"
  unfolding init_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def init_impl is "uncurry init_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding init_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

subsection \<open>Specifications\<close>

context prr_csr
begin

lemma L_len_le: "length (settled_order (alpha mem) u) \<le> n"
  by (simp add: alpha_sel alpha_settled_order_def)

lemma L_range: "well_formed_memory mem \<Longrightarrow> u < n \<Longrightarrow> p < length (settled_order (alpha mem) u) \<Longrightarrow> settled_order (alpha mem) u ! p < n"
  using alpha_settled_order_range by (simp add: alpha_sel)

lemma C_len_le: "well_formed_memory mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> length (sources_via (alpha mem) x u) \<le> n"
  using well_formed_sources_via_alpha by (metis card_lessThan card_mono distinct_card finite_lessThan well_formed_sources_via_def)

lemma C_range: "well_formed_memory mem \<Longrightarrow> x < n \<Longrightarrow> u < n \<Longrightarrow> set (sources_via (alpha mem) x u) \<subseteq> {..<n}"
  using well_formed_sources_via_alpha by (simp add: well_formed_sources_via_def)

lemma rep_D: "inv_report k j st \<Longrightarrow> v < n \<Longrightarrow> distance st v t \<noteq> None \<Longrightarrow> snd (the (distance st v t)) + 1 < word_bound"
  using D_ok(2)[of k st v t] by (auto simp: inv_report_def)

lemma rep_ptr: "inv_report k j st \<Longrightarrow> e < m' \<Longrightarrow> edge_pointer st e \<le> length (settled_order st (dst ! e))"
  using es'_nth[of e] by (auto simp: inv_report_def inv_edge_pointer_def)

subsubsection \<open>Initial Report\<close>

lemma skip_settled_cond_spec:
  assumes "well_formed_memory mem" "s < n" "u < n"
  shows "skip_settled_cond n mem s u p \<le> SPEC (\<lambda>b. b = (p < length (settled_order (alpha mem) u) \<and> settled (alpha mem) s (settled_order (alpha mem) u ! p))) (\<lambda>_. each_operation 35)"
  unfolding skip_settled_cond_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules)
  using assms apply (all \<open>(not_cost, (simp add: L_range; fail))?\<close>)
  apply (all \<open>(post simps: assms)?\<close>)
  done

lemma skip_settled_prog_spec:
  assumes "well_formed_memory mem" "s < n" "u < n" "p0 \<le> length (settled_order (alpha mem) u)"
  shows "skip_settled_prog n mem s u p0 \<le> SPEC (\<lambda>p. p = skip_settled (alpha mem) s u p0) (\<lambda>p. each_operation (40 * (p - p0) + 37))"
proof -
  define L where "L = settled_order (alpha mem) u"
  have Ln: "length L \<le> n" using L_len_le by (simp add: L_def)
  show ?thesis
    unfolding skip_settled_prog_def
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>p. p0 \<le> p \<and> p \<le> length L \<and> (\<forall>j. p0 \<le> j \<longrightarrow> j < p \<longrightarrow> settled (alpha mem) s (L ! j))"
          and E = "\<lambda>p. 40 * (length L - p)" and B = "\<lambda>p. p < length L \<and> settled (alpha mem) s (L ! p)"
          and cb = 35 and cf = "\<lambda>_ _. 1"]])
    subgoal using assms by (simp add: L_def)
    subgoal for p using skip_settled_cond_spec[OF assms(1-3), of p] by (simp add: L_def)
    subgoal for p
      apply (rule SPEC_conseq[OF add_op_spec])
      subgoal using Ln n2_lt by simp
      subgoal by (auto simp: less_Suc_eq Suc_eq_plus1[symmetric])
      done
    subgoal for p
      using skip_settled_eq[of p0 p "alpha mem" u s] by (auto simp: L_def intro!: each_operation_mono)
    done
qed

lemma initial_report_edge_prog_spec:
  assumes "well_formed_memory mem" "x < n" "off ! x \<le> j" "j < off ! Suc x"
    "edge_pointer (alpha mem) j \<le> length (settled_order (alpha mem) (dst ! j))"
    "\<And>t. t < n \<Longrightarrow> distance (alpha mem) x t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) x t)) + 1 < word_bound"
  shows "initial_report_edge_prog n mem x j \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = initial_report_edge j (alpha mem))
      (\<lambda>r. each_operation (40 * (edge_pointer (alpha r) j - edge_pointer (alpha mem) j) + 400))"
proof -
  have jm: "j < m'" using assms(2,4) off_le_m[of "Suc x"] by simp
  have src: "csr_source off j = x" using source_eqI assms(2-4) by blast
  have esj: "es' ! j = (x, dst ! j)" using es'_nth[OF jm] src by simp
  have u: "dst ! j < n" using dst_V[OF jm] .
  have sk: "skip_settled (alpha mem) x (dst ! j) (edge_pointer (alpha mem) j) \<le> length (settled_order (alpha mem) (dst ! j))"
    using skip_settled_props(2)[OF assms(5)] .
  have skn: "skip_settled (alpha mem) x (dst ! j) (edge_pointer (alpha mem) j) \<le> n" using sk L_len_le order_trans by blast
  show ?thesis
    unfolding initial_report_edge_prog_def SPEC_def arith_defs
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF skip_settled_prog_spec] gwp_SPEC_final[OF offer_prog_spec])
    using assms jm u sk skn apply (all \<open>(not_cost, (simp add: Htop_lt L_range; fail))?\<close>)
    apply (all \<open>(post' simps: assms initial_report_edge_def Let_def esj)?\<close>)
    done
qed

lemma initial_report_body_spec:
  assumes "well_formed_memory mem" "x < n" "off ! x \<le> j" "j < m'" "inv_report k j (alpha mem)"
  shows "initial_report_body n (x, j, mem) \<le> SPEC (\<lambda>(x', j', r). well_formed_memory r \<and>
        (if j < off ! Suc x then x' = x \<and> j' = Suc j \<and> alpha r = initial_report_edge j (alpha mem)
         else x' = Suc x \<and> j' = j \<and> r = mem))
     (\<lambda>(x', j', r). each_operation (if j < off ! Suc x then 40 * (edge_pointer (alpha r) j - edge_pointer (alpha mem) j) + 420 else 15))"
  unfolding initial_report_body_def SPEC_def arith_defs
  apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF initial_report_edge_prog_spec])
  using assms n2_lt m_lt rep_ptr[OF assms(5) assms(4)] rep_D[OF assms(5) assms(2)]
  apply (all \<open>(not_cost, (simp add: nth_plus1; fail))?\<close>)
  apply (all \<open>(post' simps: assms nth_plus1)?\<close>)
  done

lemma initial_report_loop_spec:
  assumes "well_formed_memory mem" "inv_report k 0 (alpha mem)" "k \<ge> 1" "mm = m'"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, j, mem). less_op j mm) (initial_report_body n) (0, 0, mem)
    \<le> SPEC (\<lambda>(x, j, r). well_formed_memory r \<and> inv_report k m' (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 600 * m' + 30 * n)
       (\<lambda>(x, j, r). each_operation (600 * m' + 30 * n + psi (alpha mem) - psi (alpha r) + 3))"
proof -
  have m0: "0 < m' \<Longrightarrow> 0 < n" using off_n off_0 by (cases n) auto
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(x, j, r). well_formed_memory r \<and> x \<le> n \<and> (j < m' \<longrightarrow> x < n) \<and> off ! x \<le> j \<and> j \<le> m' \<and> inv_report k j (alpha r)"
          and E = "\<lambda>(x, j, r). 600 * (m' - j) + 30 * (n - x) + psi (alpha r)"
          and B = "\<lambda>(x, j, r). j < m'" and cb = 1
          and cf = "\<lambda>(x, j, r) (x', j', r'). if j < off ! Suc x then 40 * (edge_pointer (alpha r') j - edge_pointer (alpha r) j) + 420 else 15"]])
    subgoal using assms m0 off_0 by simp
    subgoal for st using assms(4) by (cases st) (simp add: less_op_spec)
    subgoal premises p for st
    proof -
      obtain x j r where st: "st = (x, j, r)" by (cases st)
      have I: "well_formed_memory r" "x < n" "off ! x \<le> j" "j < m'" "inv_report k j (alpha r)"
        using p st by auto
      have adv: "off ! Suc x \<le> j \<Longrightarrow> Suc x < n" using I(2,4) off_n by (cases "Suc x = n") auto
      have inv: "inv_report k (Suc j) (initial_report_edge j (alpha r))" using initial_report_edge_inv[OF I(5) _ assms(3)] I(4) by simp
      have ps: "psi (initial_report_edge j (alpha r)) + 50 * (edge_pointer (initial_report_edge j (alpha r)) j - edge_pointer (alpha r) j) \<le> psi (alpha r) + 100"
        by (rule psi_ireport[OF I(5) I(4)])
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF initial_report_body_spec[OF I]])
        using I adv inv ps by (auto split: prod.splits if_splits)
    qed
    subgoal by (auto split: prod.splits intro!: each_operation_mono)
    done
qed

lemma initial_report_prog_spec:
  assumes "well_formed_memory mem" "inv_round k (alpha mem)" "k \<ge> 1" "mm = m'"
  shows "initial_report_prog n mm mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> inv_report k m' (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 600 * m' + 30 * n)
     (\<lambda>r. each_operation (600 * m' + 30 * n + psi (alpha mem) - psi (alpha r) + 5))"
  unfolding initial_report_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF initial_report_loop_spec[where k = k]] gwp_case_prod)
  using assms inv_round_rep[OF assms(2)] apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

subsubsection \<open>Additional Report\<close>

lemma scan_sources_body_spec:
  assumes "well_formed_memory mem" "x < n" "u < n" "t < n" "sources_via (alpha mem) x u = ys1 @ s # ys2" "c = Suc s" "k < n"
    "distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
  shows "scan_sources_body n x u t (k, c, mem) \<le> SPEC (\<lambda>(k', c', r). k' = Suc k \<and> c' = (case ys2 of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)
      \<and> well_formed_memory r \<and> alpha r = offer s t (alpha mem)) (\<lambda>_. each_operation 265)"
proof -
  have s: "s < n" using C_range[OF assms(1-3)] assms(5) by auto
  show ?thesis
    unfolding scan_sources_body_def SPEC_def arith_defs
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF offer_prog_spec]
        gwp_SPEC_final[OF read_sources_via_next_spec[where u = u and ?ys1.0 = ys1 and ?ys2.0 = ys2]])
    using assms s n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: assms)?\<close>)
    done
qed

lemma cw_loop_spec:
  assumes "well_formed_memory mem" "x < n" "u < n" "t < n" "c = (case sources_via (alpha mem) x u of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)"
    "\<And>s. s < n \<Longrightarrow> distance (alpha mem) s t \<noteq> None \<Longrightarrow> snd (the (distance (alpha mem) s t)) + 1 < word_bound"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, c, mem). less_op 0 c) (scan_sources_body n x u t) (0, c, mem)
    \<le> SPEC (\<lambda>(k, c, r). well_formed_memory r \<and> alpha r = fold (\<lambda>s. offer s t) (sources_via (alpha mem) x u) (alpha mem))
        (\<lambda>_. each_operation (270 * length (sources_via (alpha mem) x u) + 3))"
proof -
  define C where "C = sources_via (alpha mem) x u"
  have Cn: "length C \<le> n" using C_len_le[OF assms(1-3)] by (simp add: C_def)
  have Cr: "set C \<subseteq> {..<n}" using C_range[OF assms(1-3)] by (simp add: C_def)
  define enc :: "nat list \<Rightarrow> nat" where "enc xs = (case xs of [] \<Rightarrow> 0 | z # _ \<Rightarrow> Suc z)" for xs
  show ?thesis
    apply (rule SPEC_conseq[OF while_each_operation[where
          I = "\<lambda>(k, c, r). well_formed_memory r \<and> k \<le> length C \<and> c = enc (drop k C) \<and> alpha r = fold (\<lambda>s. offer s t) (take k C) (alpha mem)"
          and E = "\<lambda>(k, c, r). 270 * (length C - k)" and B = "\<lambda>(k, c, r). 0 < c" and cb = 1 and cf = "\<lambda>_ _. 265"]])
    subgoal using assms by (simp add: C_def enc_def)
    subgoal for st by (cases st) (simp add: less_op_spec)
    subgoal premises p for st
    proof -
      obtain k c r where st: "st = (k, c, r)" by (cases st)
      have I: "well_formed_memory r" "k \<le> length C" "c = enc (drop k C)" "alpha r = fold (\<lambda>s. offer s t) (take k C) (alpha mem)" "0 < c"
        using p st by auto
      have kC: "k < length C"
      proof (rule ccontr)
        assume "\<not> k < length C"
        then have "drop k C = []" by simp
        then show False using I(3,5) by (simp add: enc_def)
      qed
      have dr: "drop k C = C ! k # drop (Suc k) C" using kC by (simp add: Cons_nth_drop_Suc)
      have spl: "sources_via (alpha r) x u = take k C @ C ! k # drop (Suc k) C"
        using I(4) dr by (simp add: C_def) (metis append_take_drop_id)
      have ck: "c = Suc (C ! k)" using I(3) dr by (simp add: enc_def)
      have sn: "C ! k < n" using Cr kC nth_mem by blast
      have kn: "k < n" using kC Cn by simp
      have D: "distance (alpha r) = distance (alpha mem)" using I(4) by simp
      have tk: "take (Suc k) C = take k C @ [C ! k]" using kC by (simp add: take_Suc_conv_app_nth)
      show ?thesis unfolding st
        apply (rule SPEC_conseq[OF scan_sources_body_spec[OF I(1) assms(2-4) spl ck kn]])
        subgoal using D assms(6) sn by simp
        subgoal using I kC tk by (auto simp: enc_def)
        done
    qed
    subgoal by (auto simp: enc_def C_def split: prod.splits list.splits intro!: each_operation_mono)
    done
qed

lemma additional_report_step_prog_spec:
  assumes "well_formed_memory mem" "inv_report k m' (alpha mem)" "queue (alpha mem) \<noteq> []"
  shows "additional_report_step_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> alpha r = additional_report_step (alpha mem))
     (\<lambda>_. each_operation (270 * length (sources_via (alpha mem) (parent (alpha mem) (hd (queue (alpha mem))) (hd (stack (alpha mem) (hd (queue (alpha mem)))))) (hd (queue (alpha mem)))) + 80))"
proof -
  define u where "u = hd (queue (alpha mem))"
  have Q: "inv_queue (alpha mem)" using assms(2) by (simp add: inv_report_def)
  have u: "u < n" "stack (alpha mem) u \<noteq> []" using Q assms(3) by (auto simp: inv_queue_def u_def)
  have t: "hd (stack (alpha mem) u) < n" using Htop_lt[OF assms(1) u(2)] .
  have x: "parent (alpha mem) u (hd (stack (alpha mem) u)) < n" using alpha_parent_lt[OF assms(1) u(1) t] .
  show ?thesis
    unfolding additional_report_step_prog_def SPEC_def
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF queue_pop_a] gwp_SPEC_final[OF cw_loop_spec] gwp_case_prod)
    using assms u t x rep_D[OF assms(2)] apply (all \<open>(not_cost, (simp add: u_def[symmetric]; fail))?\<close>)
    apply (all \<open>(post' simps: assms u_def[symmetric] additional_report_step_def Let_def)?\<close>)
    done
qed

lemma queue_nonempty_spec: "well_formed_memory mem \<Longrightarrow> queue_nonempty mem \<le> SPEC (\<lambda>b. b = (queue (alpha mem) \<noteq> [])) (\<lambda>_. each_operation 12)"
  unfolding queue_nonempty_def SPEC_def
  apply (spec_vcg rules: read_write_rules)
  apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: )?\<close>)
  done

lemma pop_all_prog_spec:
  assumes "well_formed_memory mem" "inv_report k m' (alpha mem)" "k \<ge> 1"
  shows "pop_all_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> inv_report k m' (alpha r) \<and> queue (alpha r) = [] \<and> psi (alpha r) \<le> psi (alpha mem))
     (\<lambda>r. each_operation (psi (alpha mem) - psi (alpha r) + 14))"
  unfolding pop_all_prog_def
  apply (rule SPEC_conseq[OF while_each_operation[where I = "\<lambda>r. well_formed_memory r \<and> inv_report k m' (alpha r)" and E = "\<lambda>r. psi (alpha r)"
        and B = "\<lambda>r. queue (alpha r) \<noteq> []" and cb = 12
        and cf = "\<lambda>r _. 270 * length (sources_via (alpha r) (parent (alpha r) (hd (queue (alpha r))) (hd (stack (alpha r) (hd (queue (alpha r)))))) (hd (queue (alpha r)))) + 80"]])
  subgoal using assms by simp
  subgoal for r by (simp add: queue_nonempty_spec)
  subgoal premises p for r
    apply (rule SPEC_conseq[OF additional_report_step_prog_spec])
    using p additional_report_step_inv[of k "alpha r"] psi_pop[of k "alpha r"] assms(3) by auto
  subgoal by (auto intro!: each_operation_mono)
  done

subsubsection \<open>Run\<close>

lemma run_body_spec:
  assumes "well_formed_memory mem" "i < n" "inv_run k i (alpha mem)"
  shows "run_body n (i, mem) \<le> SPEC (\<lambda>(i', r). i' = Suc i \<and> well_formed_memory r \<and> alpha r = run_source i (alpha mem))
     (\<lambda>(i', r). each_operation (if stack (alpha mem) i = [] then 25 else
        180 * out_degree (hd (stack (alpha mem) i)) + 100 * (length (stack (alpha mem) i) - length (stack (alpha r) i)) + 190))"
proof -
  note R = run_pre[OF assms(3) assms(2)]
  show ?thesis
    unfolding run_body_def SPEC_def
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF settle_prog_spec] gwp_SPEC_final[OF add_op_spec])
    using assms R n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: assms run_source_def)?\<close>)
    done
qed

lemma run_loop_spec:
  assumes "well_formed_memory mem" "inv_run k 0 (alpha mem)" "k \<ge> 1"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, mem). less_op i n) (run_body n) (0, mem)
    \<le> SPEC (\<lambda>(i, r). well_formed_memory r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 300 * n)
       (\<lambda>(i, r). each_operation (300 * n + psi (alpha mem) - psi (alpha r) + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(i, r). well_formed_memory r \<and> i \<le> n \<and> inv_run k i (alpha r)"
        and E = "\<lambda>(i, r). 300 * (n - i) + psi (alpha r)" and B = "\<lambda>(i, r). i < n" and cb = 1
        and cf = "\<lambda>(i, r) (i', r'). if stack (alpha r) i = [] then 25 else
            180 * out_degree (hd (stack (alpha r) i)) + 100 * (length (stack (alpha r) i) - length (stack (alpha r') i)) + 190"]])
  subgoal using assms by simp
  subgoal for st by (cases st) (simp add: less_op_spec)
  subgoal premises p for st
  proof -
    obtain i r where st: "st = (i, r)" by (cases st)
    have I: "well_formed_memory r" "i < n" "inv_run k i (alpha r)" using p st by auto
    note R = run_pre[OF I(3) I(2)]
    have inv: "inv_run k (Suc i) (run_source i (alpha r))" by (rule run_source_inv[OF I(3) I(2) assms(3)])
    have Q: "queue (alpha r) = []" using I(3) by (simp add: inv_run_def)
    have ps: "psi (settle i (hd (stack (alpha r) i)) (alpha r)) + 300 * out_degree (hd (stack (alpha r) i))
        + 100 * (length (stack (alpha r) i) - length (stack (settle i (hd (stack (alpha r) i)) (alpha r)) i)) + 700 \<le> psi (alpha r)"
      if "stack (alpha r) i \<noteq> []"
      using psi_settle[OF I(2) R(1)[OF that] R(2)[OF that] Q] .
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF run_body_spec[OF I(1,2,3)]])
      using inv ps I(2) mult_diff_Suc[OF I(2), of 300] by (auto simp: run_source_def split: if_splits)
  qed
  subgoal using inv_run_round by (auto intro!: each_operation_mono)
  done

lemma run_prog_spec:
  assumes "well_formed_memory mem" "inv_run k 0 (alpha mem)" "k \<ge> 1"
  shows "run_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + 300 * n)
     (\<lambda>r. each_operation (300 * n + psi (alpha mem) - psi (alpha r) + 5))"
  unfolding run_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF run_loop_spec[where k = k]] gwp_case_prod)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

subsubsection \<open>Rounds\<close>

definition round_cost :: nat where "round_cost = 600 * m' + 400 * n + 100"

lemma round_prog_spec:
  assumes "well_formed_memory mem" "inv_round k (alpha mem)" "k \<ge> 1"
  shows "round_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + round_cost)
     (\<lambda>r. each_operation (round_cost + psi (alpha mem) - psi (alpha r)))"
  unfolding round_prog_def SPEC_def
  apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF initial_report_prog_spec[where k = k]] gwp_SPEC_final[OF pop_all_prog_spec[where k = k]]
     gwp_SPEC_final[OF run_prog_spec[where k = k]])
  using assms off_n apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(not_cost, (simp add: report_end_run assms; fail))?\<close>)
  apply (all \<open>(post' simps: assms round_cost_def)?\<close>)
  apply (all \<open>(rule Some_le_SomeI, rule each_operation_leI, uc_le, simp add: round_cost_def, linarith)?\<close>)
  done

lemma rounds_body_spec:
  assumes "well_formed_memory mem" "inv_round k (alpha mem)" "k \<ge> 1" "k < n"
  shows "rounds_body n (k, mem) \<le> SPEC (\<lambda>(k', r). k' = Suc k \<and> well_formed_memory r \<and> inv_round (Suc k) (alpha r) \<and> psi (alpha r) \<le> psi (alpha mem) + round_cost)
     (\<lambda>(k', r). each_operation (round_cost + psi (alpha mem) - psi (alpha r) + 1))"
  unfolding rounds_body_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF round_prog_spec[where k = k]] gwp_SPEC_final[OF add_op_spec])
  using assms n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

lemma rounds_loop_spec:
  assumes "well_formed_memory mem" "inv_round 1 (alpha mem)"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, mem). less_op k n) (rounds_body n) (1, mem)
    \<le> SPEC (\<lambda>(k, r). well_formed_memory r \<and> (\<exists>k'\<ge>n. inv_round k' (alpha r)) \<and> psi (alpha r) \<le> psi (alpha mem) + (round_cost + 10) * (n - 1))
       (\<lambda>(k, r). each_operation ((round_cost + 10) * (n - 1) + psi (alpha mem) - psi (alpha r) + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(k, r). well_formed_memory r \<and> 1 \<le> k \<and> inv_round k (alpha r)"
        and E = "\<lambda>(k, r). (round_cost + 10) * (n - k) + psi (alpha r)" and B = "\<lambda>(k, r). k < n" and cb = 1
        and cf = "\<lambda>(k, r) (k', r'). round_cost + psi (alpha r) - psi (alpha r') + 1"]])
  subgoal using assms by simp
  subgoal for st by (cases st) (simp add: less_op_spec)
  subgoal premises p for st
  proof -
    obtain k r where st: "st = (k, r)" by (cases st)
    have I: "well_formed_memory r" "inv_round k (alpha r)" "k \<ge> 1" "k < n" using p st by auto
    have md: "(round_cost + 10) * (n - k) = (round_cost + 10) * (n - Suc k) + (round_cost + 10)" using mult_diff_Suc[OF I(4)] .
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF rounds_body_spec[OF I]])
      using md by auto
  qed
  subgoal for st by (cases st) (auto intro!: each_operation_mono simp: not_less)
  done

lemma rounds_prog_spec:
  assumes "well_formed_memory mem" "inv_round 1 (alpha mem)"
  shows "rounds_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> (\<exists>k\<ge>n. inv_round k (alpha r)) \<and> psi (alpha r) \<le> psi (alpha mem) + (round_cost + 10) * (n - 1))
     (\<lambda>r. each_operation ((round_cost + 10) * (n - 1) + psi (alpha mem) - psi (alpha r) + 5))"
  unfolding rounds_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF rounds_loop_spec] gwp_case_prod)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

subsubsection \<open>Initialization\<close>

lemma psi_init_source:
  assumes "inv_init s st" "s < n"
  shows "psi (init_source s st) + 300 * out_degree s + 100 * (length (stack st s) - length (stack (init_source s st) s)) + 700 \<le> psi st"
proof -
  define st1 where "st1 = st\<lparr>distance := update2 (distance st) s s (Some (0, 0))\<rparr>"
  have "\<not> settled st1 s s" "queue st1 = []" using assms by (auto simp: inv_init_def st1_def)
  then have "psi (settle s s st1) + 300 * out_degree s + 100 * (length (stack st1 s) - length (stack (settle s s st1) s)) + 700 \<le> psi st1"
    using psi_settle[OF assms(2) assms(2)] by blast
  moreover have "psi st1 = psi st" by (simp add: st1_def psi_upd_D)
  moreover have "stack st1 = stack st" by (simp add: st1_def)
  ultimately show ?thesis by (simp add: init_source_def st1_def)
qed

lemma init_body_spec:
  assumes "well_formed_memory mem" "s < n" "inv_init s (alpha mem)"
  shows "init_body n (s, mem) \<le> SPEC (\<lambda>(s', r). s' = Suc s \<and> well_formed_memory r \<and> alpha r = init_source s (alpha mem))
     (\<lambda>(s', r). each_operation (180 * out_degree s + 100 * (length (stack (alpha mem) s) - length (stack (alpha r) s)) + 170))"
proof -
  have L: "settled_order (alpha mem) s = []" using assms(2,3) by (auto simp: inv_init_def)
  have W: "max_weight wt < word_bound" using weight_ok by (simp add: max_snat_def)
  show ?thesis
    unfolding init_body_def SPEC_def
    apply (spec_vcg rules: read_write_rules gwp_SPEC_final[OF settle_prog_spec] gwp_SPEC_final[OF add_op_spec])
    using assms L W n2_lt apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post' simps: assms init_source_def)?\<close>)
    done
qed

lemma init_loop_spec:
  assumes "well_formed_memory mem" "alpha mem = initial_state"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(s, mem). less_op s n) (init_body n) (0, mem)
    \<le> SPEC (\<lambda>(s, r). well_formed_memory r \<and> inv_round 1 (alpha r) \<and> psi (alpha r) \<le> psi initial_state + 200 * n)
       (\<lambda>(s, r). each_operation (200 * n + psi initial_state - psi (alpha r) + 3))"
  apply (rule SPEC_conseq[OF while_each_operation[where
        I = "\<lambda>(s, r). well_formed_memory r \<and> s \<le> n \<and> inv_init s (alpha r)"
        and E = "\<lambda>(s, r). 200 * (n - s) + psi (alpha r)" and B = "\<lambda>(s, r). s < n" and cb = 1
        and cf = "\<lambda>(s, r) (s', r'). 180 * out_degree s + 100 * (length (stack (alpha r) s) - length (stack (alpha r') s)) + 170"]])
  subgoal using assms inv_init_0 by simp
  subgoal for st by (cases st) (simp add: less_op_spec)
  subgoal premises p for st
  proof -
    obtain s r where st: "st = (s, r)" by (cases st)
    have I: "well_formed_memory r" "s < n" "inv_init s (alpha r)" using p st by auto
    have inv: "inv_init (Suc s) (init_source s (alpha r))" by (rule init_source_inv[OF I(3) I(2)])
    note ps = psi_init_source[OF I(3) I(2)]
    show ?thesis unfolding st
      apply (rule SPEC_conseq[OF init_body_spec[OF I]])
      using inv ps I(2) mult_diff_Suc[OF I(2), of 200] by auto
  qed
  subgoal using inv_init_round assms by (auto intro!: each_operation_mono)
  done

lemma init_prog_spec:
  assumes "well_formed_memory mem" "alpha mem = initial_state"
  shows "init_prog n mem \<le> SPEC (\<lambda>r. well_formed_memory r \<and> inv_round 1 (alpha r) \<and> psi (alpha r) \<le> psi initial_state + 200 * n)
     (\<lambda>r. each_operation (200 * n + psi initial_state - psi (alpha r) + 5))"
  unfolding init_prog_def SPEC_def
  apply (spec_vcg rules: gwp_SPEC_final[OF init_loop_spec] gwp_case_prod)
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post' simps: assms)?\<close>)
  done

end

end
