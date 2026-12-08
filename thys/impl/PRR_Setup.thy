section \<open>Setting up the memory of PR\&R\<close>
theory PRR_Setup
  imports PRR_Impl_Base.PRR_Impl_Steps
begin

text \<open>The memory is one array of 64 bit words. Its header holds the base address of each
  region, the regions 18--20 hold the input graph in CSR form, and all other cells are 0.\<close>

subsection \<open>Programs\<close>

definition rsz :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "rsz n m k = doN {
     c1 \<leftarrow> ltc k 13;
     MIf c1 (mulc n n) (doN {
       c2 \<leftarrow> ltc k 17;
       MIf c2 (RETURNT n) (doN {
         c3 \<leftarrow> eqc k 17;
         MIf c3 (RETURNT 1) (doN {
           c4 \<leftarrow> eqc k 18;
           MIf c4 (addc n 1) (RETURNT m) }) }) }) }"

definition hdr_body :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> (nat \<times> nat \<times> nat list, ecost) nrest" where
  "hdr_body n m st = (case st of (k, b, mem) \<Rightarrow> doN {
     mem \<leftarrow> mop_array_upd mem k b;
     r \<leftarrow> rsz n m k;
     b \<leftarrow> addc b r;
     k \<leftarrow> addc k 1;
     RETURNT (k, b, mem) })"

definition off_body :: "nat list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "off_body offA st = (case st of (x, mem) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth offA x;
     mem \<leftarrow> mwr mem 18 x v;
     x \<leftarrow> addc x 1;
     RETURNT (x, mem) })"

definition edge_body :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<times> nat list \<Rightarrow> (nat \<times> nat list, ecost) nrest" where
  "edge_body dstA wtA st = (case st of (j, mem) \<Rightarrow> doN {
     d \<leftarrow> mop_array_nth dstA j;
     w \<leftarrow> mop_array_nth wtA j;
     mem \<leftarrow> mwr mem 19 j d;
     mem \<leftarrow> mwr mem 20 j w;
     j \<leftarrow> addc j 1;
     RETURNT (j, mem) })"

definition setup_c :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "setup_c n m offA dstA wtA = doN {
     nn \<leftarrow> mulc n n;
     a \<leftarrow> mulc 13 nn;
     b \<leftarrow> mulc 5 n;
     c \<leftarrow> mulc 3 m;
     s \<leftarrow> addc 24 a;
     s \<leftarrow> addc s b;
     s \<leftarrow> addc s c;
     mem \<leftarrow> mop_array_new sa 0 s;
     (k, b, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, b, mem). ltc k 22) (hdr_body n m) (0, 22, mem);
     n1 \<leftarrow> addc n 1;
     (x, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, mem). ltc x n1) (off_body offA) (0, mem);
     (j, mem) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). ltc j m) (edge_body dstA wtA) (0, mem);
     RETURNT mem }"

sepref_register rsz hdr_body off_body edge_body setup_c

sepref_def rsz_impl is "uncurry2 rsz" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a sa\<^sup>k \<rightarrow>\<^sub>a sa"
  unfolding rsz_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def hdr_body_impl is "uncurry2 hdr_body" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a (sa \<times>\<^sub>a sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding hdr_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def off_body_impl is "uncurry off_body" :: "ma\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding off_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def edge_body_impl is "uncurry2 edge_body" :: "ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a (sa \<times>\<^sub>a ma)\<^sup>d \<rightarrow>\<^sub>a sa \<times>\<^sub>a ma"
  unfolding edge_body_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

sepref_def setup_impl is "uncurry4 setup_c" :: "sa\<^sup>k *\<^sub>a sa\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k *\<^sub>a ma\<^sup>k \<rightarrow>\<^sub>a ma"
  unfolding setup_c_def arith_defs nres_acost_bind_assoc
  apply (annot_snat_const "TYPE(64)")? by sepref

subsection \<open>Specifications of the array primitives\<close>

lemma nth_spec: "i < length xs \<Longrightarrow> mop_array_nth xs i \<le> SPEC (\<lambda>r. r = xs ! i) (\<lambda>_. Uc 2)"
  unfolding SPEC_def
  apply (rule gwp_specifies_I)
  unfolding mop_array_nth_def mop_list_get_def
  apply (refine_vcg \<open>-\<close>)
   apply (rule SPEC_postI, simp)
   apply (rule Uc_leI, uc_le)
  by simp_all

lemma upd_spec: "i < length xs \<Longrightarrow> mop_array_upd xs i v \<le> SPEC (\<lambda>r. r = xs[i := v]) (\<lambda>_. Uc 2)"
  unfolding SPEC_def
  apply (rule gwp_specifies_I)
  unfolding mop_array_upd_def mop_list_set_def
  apply (refine_vcg \<open>-\<close>)
   apply (rule SPEC_postI, simp)
   apply (rule Uc_leI, uc_le)
  by simp_all

lemma Uc_malloc: "cost ''malloc'' (enat s) \<le> Uc s"
  unfolding Uc_def lift_acost_def costmult_def less_eq_acost_def Ucost_def cost_def zero_acost_def
  by auto

lemma new_spec: "mop_array_new A 0 s \<le> SPEC (\<lambda>r. r = replicate s 0) (\<lambda>_. Uc (s + 5))"
proof -
  have "lift_acost (cost'_narray_new s) \<le> Uc (s + 5)"
  proof -
    have "lift_acost (cost'_narray_new s) = cost ''malloc'' (enat s) + (cost ''free'' 1 + (cost ''if'' 1
        + (cost ''if'' 1 + (cost ''icmp_eq'' 1 + cost ''ptrcmp_eq'' 1))))"
      by (simp add: uc_norm one_enat_def)
    also have "\<dots> \<le> Uc s + Uc 5"
      by (rule add_mono[OF Uc_malloc]) (rule Uc_leI, uc_le, simp)
    finally show ?thesis by (simp add: Uc_add)
  qed
  note C = this
  show ?thesis
    unfolding SPEC_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using C by (auto simp: PROTECT_def)
qed

lemmas nth_rule = gwp_SPEC_final[OF nth_spec]
lemmas upd_rule = gwp_SPEC_final[OF upd_spec]
lemmas new_rule = gwp_SPEC_final[OF new_spec]

subsection \<open>Correctness of the set-up\<close>

context prr_csr
begin

definition cellf :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cellf x j i = (if i < NR then rbase n m' i
     else if rbase n m' 18 \<le> i \<and> i < rbase n m' 18 + x then off ! (i - rbase n m' 18)
     else if rbase n m' 19 \<le> i \<and> i < rbase n m' 19 + j then dst ! (i - rbase n m' 19)
     else if rbase n m' 20 \<le> i \<and> i < rbase n m' 20 + j then wt ! (i - rbase n m' 20)
     else 0)"

definition memc :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "memc x j = map (cellf x j) [0..<msize n m']"

definition memh :: "nat \<Rightarrow> nat list" where
  "memh k = map (\<lambda>i. if i < k then rbase n m' i else 0) [0..<msize n m']"

lemma rb19: "rbase n m' 19 = rbase n m' 18 + Suc n"
  and rb20: "rbase n m' 20 = rbase n m' 19 + m'"
  and rb21: "rbase n m' 21 = rbase n m' 20 + m'"
  and rbm: "msize n m' = rbase n m' 21 + m'"
  by (simp_all add: rbase_vals)

lemma NR_22: "NR = 22" by (simp add: NR_def)

lemma memh_NR: "memh 22 = memc 0 0"
  unfolding memh_def memc_def cellf_def by (simp add: NR_22)

lemma hdr_memc: "hdr (memc x j)"
  unfolding hdr_def memc_def cellf_def using NR_le_msize by simp

lemma memh_upd: "k < 22 \<Longrightarrow> (memh k)[k := rbase n m' k] = memh (Suc k)"
  unfolding memh_def using NR_le_msize
  by (intro nth_equalityI) (auto simp: nth_list_update NR_22)

lemma memc_off: assumes "x < Suc n"
  shows "Sv 18 x (off ! x) (memc x 0) = memc (Suc x) 0"
proof -
  have b: "rbase n m' 18 + x < msize n m'" using rbase_lt_msize[of 18 x n m'] assms by simp
  have g: "NR \<le> rbase n m' 18" by (rule rbase_ge_NR)
  show ?thesis unfolding Sv_def memc_def
    using b g by (intro nth_equalityI) (auto simp: nth_list_update cellf_def)
qed

lemma memc_edge: assumes "j < m'"
  shows "Sv 20 j (wt ! j) (Sv 19 j (dst ! j) (memc (Suc n) j)) = memc (Suc n) (Suc j)"
proof -
  have b: "rbase n m' 20 + j < msize n m'" using rbase_lt_msize[of 20 j n m'] assms by simp
  have g: "NR \<le> rbase n m' 18" by (rule rbase_ge_NR)
  show ?thesis unfolding Sv_def memc_def
    using b g assms rb19 rb20 by (intro nth_equalityI) (auto simp: nth_list_update cellf_def)
qed

lemma in_region:
  assumes "k < NR" "i < rsize n m' k" "k' < NR"
  shows "(rbase n m' k' \<le> rbase n m' k + i \<and> rbase n m' k + i < rbase n m' k' + rsize n m' k') \<longleftrightarrow> k = k'"
proof
  assume a: "rbase n m' k' \<le> rbase n m' k + i \<and> rbase n m' k + i < rbase n m' k' + rsize n m' k'"
  let ?i = "rbase n m' k + i - rbase n m' k'"
  have "rbase n m' k + i = rbase n m' k' + ?i" "?i < rsize n m' k'" using a by auto
  then show "k = k'" using rbase_disj[of i n m' k ?i k'] assms by simp
qed (use assms in simp)

lemma G_memc:
  assumes "k < NR" "i < rsize n m' k"
  shows "G k i (memc (Suc n) m') = (if k = 18 then off ! i else if k = 19 then dst ! i
     else if k = 20 then wt ! i else 0)"
proof -
  have b: "rbase n m' k + i < msize n m'" by (rule rbase_lt_msize[OF assms])
  have g: "\<not> rbase n m' k + i < NR" using rbase_ge_NR[of n m' k] by simp
  note r18 = in_region[OF assms, of 18] and r19 = in_region[OF assms, of 19]
    and r20 = in_region[OF assms, of 20]
  show ?thesis unfolding G_def memc_def using b g r18 r19 r20
    by (auto simp: cellf_def)
qed

lemma walk_0[simp]: "walk f 0 k = []"
  by (cases k) auto

lemma init_mem: "wf (memc (Suc n) m') \<and> alpha (memc (Suc n) m') = init_st"
proof -
  let ?M = "memc (Suc n) m'"
  have G0: "G k i ?M = 0" if "k < 18" "i < rsize n m' k" for k i
    using G_memc[of k i] that by (simp add: NR_22)
  have G21: "G 21 i ?M = 0" if "i < m'" for i using G_memc[of 21 i] that by (simp add: NR_22)
  have Gsq: "G k (s * n + t) ?M = 0" if "k < 13" "s < n" "t < n" for k s t
    using G0[of k "s * n + t"] that by (simp add: rsize_def)
  have Gv: "G k s ?M = 0" if "13 \<le> k" "k < 17" "s < n" for k s
    using G0[of k s] that by (simp add: rsize_def)
  have G17: "G 17 0 ?M = 0" using G0[of 17 0] by (simp add: rsize_def)
  have hd: "length ?M = msize n m' \<and> (\<forall>k<NR. ?M ! k = rbase n m' k)"
    using hdr_memc unfolding hdr_def by blast
  have gG: "wf_G ?M"
    unfolding wf_G_def using G_memc[of 18] G_memc[of 19] G_memc[of 20] by (simp add: NR_22)
  have gPS: "wf_PS ?M" unfolding wf_PS_def using Gsq G21 by auto
  have gL: "wf_L ?M" unfolding wf_L_def using Gv by auto
  have gH: "\<forall>s<n. \<exists>xs. wf_H ?M s xs"
    using Gv Gsq by (auto simp: wf_H_def dll_def intro!: exI[of _ "[]"])
  have gC: "\<forall>x<n. \<forall>u<n. \<exists>ys. wf_C ?M x u ys"
    using Gsq by (auto simp: wf_C_def intro!: exI[of _ "[]"])
  have gQ: "wf_Q ?M" using G17 Gv by (auto simp: wf_Q_def qlist_def)
  have W: "wf ?M" unfolding wf_def using hd gG gPS gL gH gC gQ by blast
  have A: "alpha ?M = init_st"
    unfolding alpha_defs init_st_def using Gsq Gv G17 G21
    by (auto simp: fun_eq_iff row_def)
  show ?thesis using W A by blast
qed


subsection \<open>Specifications of the set-up loops\<close>

lemma hdr_Sv[simp]: "hdr mem \<Longrightarrow> hdr (Sv k i v mem)"
  unfolding hdr_def using Sv_hdr by simp

lemma memh_0: "memh 0 = replicate (msize n m') 0"
  unfolding memh_def by (simp add: map_replicate_const)

lemma msize_eq: "msize n m' = 24 + 13 * (n * n) + 5 * n + 3 * m'"
  by (simp add: rbase_vals)

lemma msize_MAXW: "msize n m' < MAXW" by (rule msize_lt)

lemma rbase_Suc_lt: "k < NR \<Longrightarrow> rbase n m' k + rsize n m' k < MAXW"
  using rbase_mono[of "Suc k" NR n m'] msize_lt by (simp add: rbase_Suc msize_def)

lemma rsz_spec: "rsz n m' k \<le> SPEC (\<lambda>r. r = rsize n m' k) (\<lambda>_. Uc 10)"
proof -
  have n1: "n + 1 < MAXW" using msize_lt msize_eq by linarith
  show ?thesis
    unfolding rsz_def SPEC_def arith_defs
    apply (spec_vcg rules: )
    using nn_lt n1 apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: rsize_def)?\<close>)
    done
qed

lemma hdr_body_spec:
  assumes "k < 22"
  shows "hdr_body n m' (k, rbase n m' k, memh k)
    \<le> SPEC (\<lambda>(k', b', r). k' = Suc k \<and> b' = rbase n m' (Suc k) \<and> r = memh (Suc k)) (\<lambda>_. Uc 20)"
proof -
  have a: "k < length (memh k)" using assms NR_le_msize by (simp add: memh_def NR_22)
  have b: "rbase n m' k + rsize n m' k < MAXW" using rbase_Suc_lt assms by (simp add: NR_22)
  have c: "k + 1 < MAXW" using assms msize_lt msize_eq by linarith
  show ?thesis
    unfolding hdr_body_def SPEC_def arith_defs
    apply (spec_vcg rules: upd_rule gwp_SPEC_final[OF rsz_spec])
    using assms a b c apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: memh_upd assms rbase_Suc)?\<close>)
    done
qed

lemma hdr_loop_spec:
  assumes "mem0 = memh 0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(k, b, mem). ltc k 22) (hdr_body n m') (0, 22, mem0)
    \<le> SPEC (\<lambda>(k, b, mem). mem = memc 0 0) (\<lambda>_. Uc 553)"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(k, b, mem). k \<le> 22 \<and> b = rbase n m' k \<and> mem = memh k"
        and E = "\<lambda>(k, b, mem). 25 * (22 - k)" and B = "\<lambda>(k, b, mem). k < 22" and cb = 1
        and cf = "\<lambda>_ _. 20"]])
  subgoal using assms by (simp add: rbase_vals)
  subgoal for st by (cases st) (simp add: ltc_spec)
  subgoal for st
    by (cases st) (auto intro!: SPEC_conseq[OF hdr_body_spec])
  subgoal for st by (cases st) (auto simp: memh_NR intro!: Uc_mono)
  done

lemma off_body_spec:
  assumes "x < Suc n"
  shows "off_body off (x, memc x 0) \<le> SPEC (\<lambda>(x', r). x' = Suc x \<and> r = memc (Suc x) 0) (\<lambda>_. Uc 15)"
proof -
  have a: "x < length off" using assms off_len by simp
  have b: "x + 1 < MAXW" using assms msize_lt msize_eq by linarith
  show ?thesis
    unfolding off_body_def SPEC_def arith_defs
    apply (spec_vcg rules: nth_rule mwr_rule)
    using assms a b hdr_memc apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: memc_off assms)?\<close>)
    done
qed

lemma off_loop_spec:
  assumes "mem0 = memc 0 0" "n1 = Suc n"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, mem). ltc x n1) (off_body off) (0, mem0)
    \<le> SPEC (\<lambda>(x, mem). mem = memc (Suc n) 0) (\<lambda>_. Uc (20 * n + 23))"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(x, mem). x \<le> Suc n \<and> mem = memc x 0"
        and E = "\<lambda>(x, mem). 20 * (Suc n - x)" and B = "\<lambda>(x, mem). x < Suc n" and cb = 1
        and cf = "\<lambda>_ _. 15"]])
  subgoal using assms by simp
  subgoal for st using assms by (cases st) (simp add: ltc_spec)
  subgoal for st
    by (cases st) (auto intro!: SPEC_conseq[OF off_body_spec])
  subgoal for st by (cases st) (auto intro!: Uc_mono)
  done

lemma edge_body_spec:
  assumes "j < m'"
  shows "edge_body dst wt (j, memc (Suc n) j)
    \<le> SPEC (\<lambda>(j', r). j' = Suc j \<and> r = memc (Suc n) (Suc j)) (\<lambda>_. Uc 20)"
proof -
  have a: "j < length dst" "j < length wt" using assms wt_len by simp_all
  have b: "j + 1 < MAXW" using assms msize_lt msize_eq by linarith
  show ?thesis
    unfolding edge_body_def SPEC_def arith_defs
    apply (spec_vcg rules: nth_rule mwr_rule)
    using assms a b hdr_memc apply (all \<open>(not_cost, (simp; fail))?\<close>)
    apply (all \<open>(post simps: memc_edge assms)?\<close>)
    done
qed

lemma edge_loop_spec:
  assumes "mem0 = memc (Suc n) 0"
  shows "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(j, mem). ltc j m') (edge_body dst wt) (0, mem0)
    \<le> SPEC (\<lambda>(j, mem). mem = memc (Suc n) m') (\<lambda>_. Uc (25 * m' + 3))"
  apply (rule SPEC_conseq[OF while_Uc[where
        I = "\<lambda>(j, mem). j \<le> m' \<and> mem = memc (Suc n) j"
        and E = "\<lambda>(j, mem). 25 * (m' - j)" and B = "\<lambda>(j, mem). j < m'" and cb = 1
        and cf = "\<lambda>_ _. 20"]])
  subgoal using assms by simp
  subgoal for st by (cases st) (simp add: ltc_spec)
  subgoal for st
    by (cases st) (auto intro!: SPEC_conseq[OF edge_body_spec])
  subgoal for st by (cases st) (auto intro!: Uc_mono)
  done

lemma setup_c_spec:
  "setup_c n m' off dst wt \<le> SPEC (\<lambda>r. r = memc (Suc n) m') (\<lambda>_. Uc (msize n m' + 20 * n + 25 * m' + 600))"
proof -
  have M: "24 + 13 * (n * n) + 5 * n + 3 * m' < MAXW" using msize_lt msize_eq by simp
  show ?thesis
    unfolding setup_c_def SPEC_def
    apply (spec_vcg rules: gwp_SPEC_final[OF addc_spec] gwp_SPEC_final[OF mulc_spec] new_rule
        gwp_SPEC_final[OF hdr_loop_spec] gwp_SPEC_final[OF off_loop_spec]
        gwp_SPEC_final[OF edge_loop_spec] gwp_case_prod)
    using M nn_lt apply (all \<open>(not_cost, (simp add: memh_0 msize_eq; fail))?\<close>)
    apply (all \<open>(post' simps: msize_eq)?\<close>)
    done
qed

end

end
