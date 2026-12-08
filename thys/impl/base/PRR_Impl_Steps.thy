section \<open>Elementary steps of PR\&R\<close>
theory PRR_Impl_Steps
  imports PRR_Impl_Base.PRR_Impl_Base
begin

section \<open>The elementary steps of PR\&R\<close>

text \<open>From here on, facts about the memory are kept in terms of \<open>alpha\<close>, so that the
  equations \<open>alpha r = \<dots>\<close> produced by the specifications chain by rewriting.\<close>
context prr_csr begin
declare alpha_sel[simp del]
end

text \<open>Postconditions: a cost goal is closed by counting, the remaining goals by simp.\<close>
method post uses simps splits =
  ((simp only: not_True_eq_False; fail)
   | (rule Some_le_SomeI, rule each_operation_leI, uc_le, ((simp (no_asm); fail) | simp add: simps))
   | (simp add: simps split: splits; fail))

definition lex_less3 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "lex_less3 a1 a2 a3 b1 b2 b3 = doN {
     c1 \<leftarrow> less_op a1 b1;
     MIf c1 (RETURNT True) (doN {
       e1 \<leftarrow> eq_op a1 b1;
       MIf e1 (doN {
         c2 \<leftarrow> less_op a2 b2;
         MIf c2 (RETURNT True) (doN {
           e2 \<leftarrow> eq_op a2 b2;
           MIf e2 (less_op a3 b3) (RETURNT False) }) })
       (RETURNT False) }) }"

definition relax_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "relax_prog n mem s x t w = doN {
     ns \<leftarrow> read_unsettled n mem s t;
     MIf ns (doN {
       dx \<leftarrow> read_distance_value n mem s x;
       hx \<leftarrow> read_distance_edges n mem s x;
       nd \<leftarrow> add_op dx w;
       nh \<leftarrow> add_op hx 1;
       none \<leftarrow> read_distance_none n mem s t;
       upd \<leftarrow> MIf none (RETURNT True) (doN {
         dt \<leftarrow> read_distance_value n mem s t;
         ht \<leftarrow> read_distance_edges n mem s t;
         pt \<leftarrow> read_parent n mem s t;
         lex_less3 nd nh x dt ht pt });
       MIf upd (doN {
         mem \<leftarrow> write_distance n mem s t nd nh;
         mem \<leftarrow> write_parent n mem s t x;
         bsx \<leftarrow> eq_op s x;
         sv \<leftarrow> MIf bsx (RETURNT t) (read_first_hop n mem s x);
         mem \<leftarrow> write_first_hop n mem s t sv;
         RETURNT mem }) (RETURNT mem) })
     (RETURNT mem) }"

definition settle_mark_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "settle_mark_prog n mem s x = doN {
     u \<leftarrow> read_first_hop n mem s x;
     mem \<leftarrow> write_settled n mem s x;
     mem \<leftarrow> settled_order_push_prog n mem s x;
     b \<leftarrow> eq_op s x;
     MIf b (RETURNT mem) (sources_via_push_prog n mem x u s) }"

definition offer_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "offer_prog n mem s t = doN {
     ns \<leftarrow> read_unsettled n mem s t;
     MIf ns (doN {
       none \<leftarrow> read_distance_none n mem s t;
       MIf none (RETURNT mem) (doN {
         d \<leftarrow> read_distance_value n mem s t;
         h \<leftarrow> read_distance_edges n mem s t;
         he \<leftarrow> read_stack_empty mem s;
         lt \<leftarrow> MIf he (RETURNT True) (doN {
           v \<leftarrow> read_stack_top mem s;
           kd \<leftarrow> read_key_value n mem s v;
           kh \<leftarrow> read_key_edges n mem s v;
           lex_less3 d h t kd kh v });
         MIf lt (doN {
           nin \<leftarrow> read_not_in_stack n mem s t;
           mem \<leftarrow> MIf nin (RETURNT mem) (stack_remove_prog n mem s t);
           mem \<leftarrow> stack_push_prog n mem s t;
           mem \<leftarrow> write_stack_key n mem s t d h;
           nq \<leftarrow> read_not_in_queue mem s;
           MIf nq (queue_push_prog mem s) (RETURNT mem) }) (RETURNT mem) }) })
     (RETURNT mem) }"

sepref_register lex_less3 relax_prog settle_mark_prog offer_prog

sepref_def lex_less3_impl is "uncurry5 lex_less3" :: "nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding lex_less3_def arith_defs nres_acost_bind_assoc by sepref

sepref_def relax_impl is "uncurry5 relax_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding relax_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def settle_mark_impl is "uncurry3 settle_mark_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding settle_mark_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def offer_impl is "uncurry3 offer_prog" :: "nat64_assn\<^sup>k *\<^sub>a nat64_array_assn\<^sup>d *\<^sub>a nat64_assn\<^sup>k *\<^sub>a nat64_assn\<^sup>k \<rightarrow>\<^sub>a nat64_array_assn"
  unfolding offer_prog_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

lemma lex_less3_spec: "lex_less3 a1 a2 a3 b1 b2 b3 \<le> SPEC (\<lambda>r. r = (((a1,a2),a3) < ((b1,b2),b3))) (\<lambda>_. each_operation 10)"
  unfolding lex_less3_def SPEC_def arith_defs
  apply (spec_vcg rules: )
  apply (all \<open>(post simps: less_prod_def)?\<close>)
  done

lemmas lex_less3_rule = gwp_SPEC_final[OF lex_less3_spec]

context prr_csr
begin

lemma alpha_first_hop_lt: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> first_hop (alpha mem) s t < n"
  using PS_range by (simp add: alpha_sel)

lemma alpha_parent_lt: "well_formed_memory mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> parent (alpha mem) s t < n"
  using PS_range by (simp add: alpha_sel)

lemma Htop_lt: "well_formed_memory mem \<Longrightarrow> stack (alpha mem) s \<noteq> [] \<Longrightarrow> hd (stack (alpha mem) s) < n"
  using alpha_stack_range[of mem "hd (alpha_stack mem s)" s] by (simp add: alpha_sel)

lemmas read_write_rules = read_unsettled_rule read_distance_none_rule read_distance_value_rule read_distance_edges_rule read_parent_rule read_first_hop_rule
  read_key_value_rule read_key_edges_rule read_stack_empty_rule read_stack_top_rule read_not_in_stack_rule read_not_in_queue_rule read_queue_empty_rule
  read_settled_order_length_rule read_settled_order_rule read_edge_pointer_rule read_sources_via_head_rule read_offset_rule read_target_rule read_weight_rule
  write_distance_rule write_stack_key_rule write_parent_rule write_first_hop_rule write_settled_rule write_edge_pointer_rule
  gwp_SPEC_final[OF settled_order_push_a] gwp_SPEC_final[OF stack_remove_a] gwp_SPEC_final[OF stack_push_a]
  gwp_SPEC_final[OF sources_via_push_a] gwp_SPEC_final[OF queue_push_a] lex_less3_rule

end

subsection \<open>A while rule for the cost bundle\<close>

lemma one_of_each_operation_le_cancel: "a *m one_of_each_operation \<le> b *m one_of_each_operation \<Longrightarrow> a \<le> b"
  unfolding less_eq_acost_def costmult_def one_of_each_operation_def
  by (drule spec[of _ "''add''"]) simp

lemma if_le_cases: "(b \<Longrightarrow> x \<le> A) \<Longrightarrow> (\<not> b \<Longrightarrow> x \<le> B) \<Longrightarrow> x \<le> (if b then A else B)"
  by simp

text \<open>Total correctness and cost of a loop from specifications of its condition and its
  body. The program carries the trivial invariant; the proof invariant \<open>I\<close> and the
  potential \<open>E\<close> are supplied here.\<close>
lemma while_each_operation:
  fixes E :: "'s \<Rightarrow> nat" and c :: "'s \<Rightarrow> ('s, ecost) nrest" and bm :: "'s \<Rightarrow> (bool, ecost) nrest"
  assumes I0: "I s0"
    and cond: "\<And>s. I s \<Longrightarrow> bm s \<le> SPEC (\<lambda>b. b = B s) (\<lambda>_. each_operation cb)"
    and body: "\<And>s. I s \<Longrightarrow> B s \<Longrightarrow> c s \<le> SPEC (\<lambda>s'. I s' \<and> cf s s' + cb + 2 + E s' \<le> E s) (\<lambda>s'. each_operation (cf s s'))"
  shows "monadic_WHILEIT (\<lambda>_. True) bm c s0
      \<le> SPEC (\<lambda>s. I s \<and> \<not> B s \<and> E s \<le> E s0) (\<lambda>s. each_operation (E s0 - E s + cb + 2))"
proof -
  have "monadic_WHILEIT (\<lambda>_. True) bm c s0 \<le> monadic_WHILEIET I (\<lambda>s. E s *m one_of_each_operation) bm c s0"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  also have "\<dots> \<le> SPEC (\<lambda>s. I s \<and> \<not> B s \<and> E s \<le> E s0) (\<lambda>s. each_operation (E s0 - E s + cb + 2))"
    unfolding SPEC_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_monadic_WHILEIET)
    subgoal by (rule wfR2_If_if_wfR2) simp
    subgoal for s
      apply (rule gwp_SPEC_final[OF cond], assumption)
      apply (rule gwp_SPECT_I)
      apply (rule if_le_cases)
      subgoal
        apply (rule gwp_consume)
        apply (rule gwp_SPEC_final[OF body], assumption, simp)
        apply (elim conjE)
        apply (rule loop_body_UcI, assumption)
         apply uc_le
        apply simp
        done
      subgoal
        apply (rule loop_exit_conditionI)
        apply (drule one_of_each_operation_le_cancel)
        apply (simp add: costmult_minus_distrib lift_one_of_each_operation)
        apply (rule each_operation_leI, uc_le, simp)
        done
      done
    subgoal by (rule I0)
    done
  finally show ?thesis .
qed

lemma SPEC_conseq: "m \<le> SPEC P T \<Longrightarrow> (\<And>r. P r \<Longrightarrow> P' r \<and> T r \<le> T' r) \<Longrightarrow> m \<le> SPEC P' T'"
  unfolding SPEC_def by (erule order_trans) (auto simp: le_fun_def)

lemma gwp_case_prod: "(\<And>a b. p = (a, b) \<Longrightarrow> Some t \<le> gwp (f a b) Q) \<Longrightarrow> Some t \<le> gwp (case p of (a, b) \<Rightarrow> f a b) Q"
  by (cases p) simp

lemma removeAll_hd: "distinct xs \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> removeAll (hd xs) xs = tl xs"
  by (cases xs) (auto simp: removeAll_id)

lemma dropWhile_drop:
  "i \<le> length xs \<Longrightarrow> (\<forall>k<i. P (xs ! k)) \<Longrightarrow> (drop i xs = [] \<or> \<not> P (hd (drop i xs)))
    \<Longrightarrow> dropWhile P xs = drop i xs"
proof (induction xs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  show ?case
  proof (cases i)
    case 0 then show ?thesis using Cons.prems by auto
  next
    case (Suc i')
    have Pa: "P a" using Cons.prems(2) Suc by force
    have "\<forall>k<i'. P (xs ! k)"
    proof (intro allI impI)
      fix k assume "k < i'"
      then have "Suc k < i" using Suc by simp
      then show "P (xs ! k)" using Cons.prems(2) by force
    qed
    then have "dropWhile P xs = drop i' xs" using Cons.IH[of i'] Cons.prems Suc by simp
    then show ?thesis using Pa Suc by simp
  qed
qed

lemma less_op_spec: "less_op a b \<le> SPEC (\<lambda>r. r = (a < b)) (\<lambda>_. each_operation 1)"
  unfolding SPEC_def arith_defs
  apply (spec_vcg rules: )
  apply (all \<open>(post simps: )?\<close>)
  done

lemma add_op_spec:
  assumes "a + b < word_bound"
  shows "add_op a b \<le> SPEC (\<lambda>r. r = a + b) (\<lambda>_. each_operation 1)"
  unfolding SPEC_def arith_defs
  apply (spec_vcg rules: )
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: )?\<close>)
  done

lemma mul_op_spec:
  assumes "a * b < word_bound"
  shows "mul_op a b \<le> SPEC (\<lambda>r. r = a * b) (\<lambda>_. each_operation 1)"
  unfolding SPEC_def arith_defs
  apply (spec_vcg rules: )
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: )?\<close>)
  done

lemma nth_plus1: "xs ! (i + 1) = xs ! Suc i"
  by (simp only: Suc_eq_plus1)

lemma mult_diff_Suc: "k < n \<Longrightarrow> c * (n - k) = c * (n - Suc k) + (c::nat)"
  by (metis Suc_diff_Suc add.commute mult_Suc_right)

text \<open>Postconditions with tuples: first take the tuples apart.\<close>
method post' uses simps splits = ((clarsimp simp only: prod.case)?, (post simps: simps splits: splits)?)

end
