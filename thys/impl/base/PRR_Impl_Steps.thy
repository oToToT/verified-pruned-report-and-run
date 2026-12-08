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
   | (rule Some_le_SomeI, rule Uc_leI, uc_le, ((simp (no_asm); fail) | simp add: simps))
   | (simp add: simps split: splits; fail))

definition lt3 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "lt3 a1 a2 a3 b1 b2 b3 = doN {
     c1 \<leftarrow> ltc a1 b1;
     MIf c1 (RETURNT True) (doN {
       e1 \<leftarrow> eqc a1 b1;
       MIf e1 (doN {
         c2 \<leftarrow> ltc a2 b2;
         MIf c2 (RETURNT True) (doN {
           e2 \<leftarrow> eqc a2 b2;
           MIf e2 (ltc a3 b3) (RETURNT False) }) })
       (RETURNT False) }) }"

definition relax_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "relax_c n mem s x t w = doN {
     ns \<leftarrow> rd_unset n mem s t;
     MIf ns (doN {
       dx \<leftarrow> rd_Dd n mem s x;
       hx \<leftarrow> rd_Dh n mem s x;
       nd \<leftarrow> addc dx w;
       nh \<leftarrow> addc hx 1;
       none \<leftarrow> rd_Dnone n mem s t;
       upd \<leftarrow> MIf none (RETURNT True) (doN {
         dt \<leftarrow> rd_Dd n mem s t;
         ht \<leftarrow> rd_Dh n mem s t;
         pt \<leftarrow> rd_P n mem s t;
         lt3 nd nh x dt ht pt });
       MIf upd (doN {
         mem \<leftarrow> wr_D n mem s t nd nh;
         mem \<leftarrow> wr_P n mem s t x;
         bsx \<leftarrow> eqc s x;
         sv \<leftarrow> MIf bsx (RETURNT t) (rd_S n mem s x);
         mem \<leftarrow> wr_S n mem s t sv;
         RETURNT mem }) (RETURNT mem) })
     (RETURNT mem) }"

definition settle_mark_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "settle_mark_c n mem s x = doN {
     u \<leftarrow> rd_S n mem s x;
     mem \<leftarrow> wr_set n mem s x;
     mem \<leftarrow> Lpush_c n mem s x;
     b \<leftarrow> eqc s x;
     MIf b (RETURNT mem) (Cpush_c n mem x u s) }"

definition offer_c :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "offer_c n mem s t = doN {
     ns \<leftarrow> rd_unset n mem s t;
     MIf ns (doN {
       none \<leftarrow> rd_Dnone n mem s t;
       MIf none (RETURNT mem) (doN {
         d \<leftarrow> rd_Dd n mem s t;
         h \<leftarrow> rd_Dh n mem s t;
         he \<leftarrow> rd_Hempty mem s;
         lt \<leftarrow> MIf he (RETURNT True) (doN {
           v \<leftarrow> rd_Htop mem s;
           kd \<leftarrow> rd_Kd n mem s v;
           kh \<leftarrow> rd_Kh n mem s v;
           lt3 d h t kd kh v });
         MIf lt (doN {
           nin \<leftarrow> rd_Hnotin n mem s t;
           mem \<leftarrow> MIf nin (RETURNT mem) (Hrem_c n mem s t);
           mem \<leftarrow> Hpush_c n mem s t;
           mem \<leftarrow> wr_K n mem s t d h;
           nq \<leftarrow> rd_notinQ mem s;
           MIf nq (Qpush_c mem s) (RETURNT mem) }) (RETURNT mem) }) })
     (RETURNT mem) }"

sepref_register lt3 relax_c settle_mark_c offer_c

sepref_def lt3_impl is "uncurry5 lt3" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding lt3_def arith_defs nres_acost_bind_assoc by sepref

sepref_def relax_impl is "uncurry5 relax_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding relax_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def settle_mark_impl is "uncurry3 settle_mark_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding settle_mark_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def offer_impl is "uncurry3 offer_c" :: "sa\<^sup>k *\<^sub>a ma\<^sup>d *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding offer_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

lemma lt3_spec: "lt3 a1 a2 a3 b1 b2 b3 \<le> SPEC (\<lambda>r. r = (((a1,a2),a3) < ((b1,b2),b3))) (\<lambda>_. Uc 10)"
  unfolding lt3_def SPEC_def arith_defs
  apply (spec_vcg rules: )
  apply (all \<open>(post simps: less_prod_def)?\<close>)
  done

lemmas lt3_rule = gwp_SPEC_final[OF lt3_spec]

context prr_csr
begin

lemma aS_lt: "wf mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> sS (alpha mem) s t < n"
  using PS_range by (simp add: alpha_sel)

lemma aP_lt: "wf mem \<Longrightarrow> s < n \<Longrightarrow> t < n \<Longrightarrow> sP (alpha mem) s t < n"
  using PS_range by (simp add: alpha_sel)

lemma Htop_lt: "wf mem \<Longrightarrow> sH (alpha mem) s \<noteq> [] \<Longrightarrow> hd (sH (alpha mem) s) < n"
  using aH_range[of mem "hd (aH mem s)" s] by (simp add: alpha_sel)

lemmas rw_rules = rd_unset_rule rd_Dnone_rule rd_Dd_rule rd_Dh_rule rd_P_rule rd_S_rule
  rd_Kd_rule rd_Kh_rule rd_Hempty_rule rd_Htop_rule rd_Hnotin_rule rd_notinQ_rule rd_Qempty_rule
  rd_Llen_rule rd_L_rule rd_ptr_rule rd_Chead_rule rd_off_rule rd_dst_rule rd_wt_rule
  wr_D_rule wr_K_rule wr_P_rule wr_S_rule wr_set_rule wr_ptr_rule
  gwp_SPEC_final[OF Lpush_a] gwp_SPEC_final[OF Hrem_a] gwp_SPEC_final[OF Hpush_a]
  gwp_SPEC_final[OF Cpush_a] gwp_SPEC_final[OF Qpush_a] lt3_rule

end

subsection \<open>A while rule for the cost bundle\<close>

lemma Ucost_le_cancel: "a *m Ucost \<le> b *m Ucost \<Longrightarrow> a \<le> b"
  unfolding less_eq_acost_def costmult_def Ucost_def
  by (drule spec[of _ "''add''"]) simp

lemma if_le_cases: "(b \<Longrightarrow> x \<le> A) \<Longrightarrow> (\<not> b \<Longrightarrow> x \<le> B) \<Longrightarrow> x \<le> (if b then A else B)"
  by simp

text \<open>Total correctness and cost of a loop from specifications of its condition and its
  body. The program carries the trivial invariant; the proof invariant \<open>I\<close> and the
  potential \<open>E\<close> are supplied here.\<close>
lemma while_Uc:
  fixes E :: "'s \<Rightarrow> nat" and c :: "'s \<Rightarrow> ('s, ecost) nrest" and bm :: "'s \<Rightarrow> (bool, ecost) nrest"
  assumes I0: "I s0"
    and cond: "\<And>s. I s \<Longrightarrow> bm s \<le> SPEC (\<lambda>b. b = B s) (\<lambda>_. Uc cb)"
    and body: "\<And>s. I s \<Longrightarrow> B s \<Longrightarrow> c s \<le> SPEC (\<lambda>s'. I s' \<and> cf s s' + cb + 2 + E s' \<le> E s) (\<lambda>s'. Uc (cf s s'))"
  shows "monadic_WHILEIT (\<lambda>_. True) bm c s0
      \<le> SPEC (\<lambda>s. I s \<and> \<not> B s \<and> E s \<le> E s0) (\<lambda>s. Uc (E s0 - E s + cb + 2))"
proof -
  have "monadic_WHILEIT (\<lambda>_. True) bm c s0 \<le> monadic_WHILEIET I (\<lambda>s. E s *m Ucost) bm c s0"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  also have "\<dots> \<le> SPEC (\<lambda>s. I s \<and> \<not> B s \<and> E s \<le> E s0) (\<lambda>s. Uc (E s0 - E s + cb + 2))"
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
        apply (drule Ucost_le_cancel)
        apply (simp add: costmult_minus_distrib lift_Ucost)
        apply (rule Uc_leI, uc_le, simp)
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

lemma ltc_spec: "ltc a b \<le> SPEC (\<lambda>r. r = (a < b)) (\<lambda>_. Uc 1)"
  unfolding SPEC_def arith_defs
  apply (spec_vcg rules: )
  apply (all \<open>(post simps: )?\<close>)
  done

lemma addc_spec:
  assumes "a + b < MAXW"
  shows "addc a b \<le> SPEC (\<lambda>r. r = a + b) (\<lambda>_. Uc 1)"
  unfolding SPEC_def arith_defs
  apply (spec_vcg rules: )
  using assms apply (all \<open>(not_cost, (simp; fail))?\<close>)
  apply (all \<open>(post simps: )?\<close>)
  done

lemma mulc_spec:
  assumes "a * b < MAXW"
  shows "mulc a b \<le> SPEC (\<lambda>r. r = a * b) (\<lambda>_. Uc 1)"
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
