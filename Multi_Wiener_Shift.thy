theory Multi_Wiener_Shift
  imports Wiener_Shift Euclidean_Brownian_Motion
begin

section \<open>The canonical Wiener space with several drivers\<close>

text \<open>The finite product of copies of the Wiener measure, its coordinate Brownian motions,
  joint independence of their increments, and the coordinatewise path shift, which preserves
  the measure.\<close>

definition multi_wiener_paths :: "('i::finite \<Rightarrow> real \<Rightarrow> real) set" where
  "multi_wiener_paths = {w. \<forall>i. w i \<in> wiener_paths}"
definition multi_wiener_space :: "('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener_space = PiM UNIV (\<lambda>_. wiener_space)"
definition multi_wiener :: "('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener = PiM UNIV (\<lambda>_. wiener)"

lemma space_multi_wiener_space: "space multi_wiener_space = multi_wiener_paths"
  by (auto simp: multi_wiener_space_def multi_wiener_paths_def space_PiM space_wiener_space PiE_def)

lemma sets_multi_wiener [simp, measurable_cong]: "sets multi_wiener = sets multi_wiener_space"
  unfolding multi_wiener_def multi_wiener_space_def by (rule sets_PiM_cong) simp_all

lemma space_multi_wiener: "space multi_wiener = multi_wiener_paths"
  by (auto simp: multi_wiener_def multi_wiener_paths_def space_PiM space_wiener PiE_def)

lemma prob_space_multi_wiener: "prob_space multi_wiener"
  unfolding multi_wiener_def by (intro prob_space_PiM prob_space_wiener)

lemma multi_wiener_space_component [measurable]:
  "(\<lambda>w. w i) \<in> multi_wiener_space \<rightarrow>\<^sub>M wiener_space"
  unfolding multi_wiener_space_def by (rule measurable_component_singleton) simp

lemma multi_wiener_space_coordinate [measurable]:
  "(\<lambda>w. w i t) \<in> borel_measurable multi_wiener_space"
  by (rule measurable_compose[OF multi_wiener_space_component wiener_space_coordinate])

lemma measurable_multi_wiener_spaceI:
  assumes "\<And>i. (\<lambda>x. f x i) \<in> N \<rightarrow>\<^sub>M wiener_space"
  shows "f \<in> N \<rightarrow>\<^sub>M multi_wiener_space"
proof -
  have h: "f x i \<in> space wiener_space" if "x \<in> space N" for x i
    using measurable_space[OF assms[of i], of x] that by simp
  have "(\<lambda>x i. f x i) \<in> N \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. wiener_space)"
    by (rule measurable_PiM_single'[of UNIV "\<lambda>i x. f x i" N "\<lambda>_. wiener_space"])
      (use assms h in \<open>auto simp: space_PiM PiE_def\<close>)
  then show ?thesis unfolding multi_wiener_space_def by simp
qed

lemma multi_wiener_component_law: "distr multi_wiener wiener_space (\<lambda>w. w i) = wiener"
proof -
  have "distr multi_wiener wiener_space (\<lambda>w. w i) = distr multi_wiener wiener (\<lambda>w. w i)"
    by (rule distr_cong) simp_all
  also have "\<dots> = wiener" unfolding multi_wiener_def
    by (rule distr_PiM_component) (simp_all add: prob_space_wiener)
  finally show ?thesis .
qed

lemma measurable_multi_wiener_eval:
  assumes "w \<in> M \<rightarrow>\<^sub>M multi_wiener_space" "f \<in> borel_measurable M" "\<And>x. x \<in> space M \<Longrightarrow> 0 \<le> f x"
  shows "(\<lambda>x. w x i (f x)) \<in> borel_measurable M"
  by (rule measurable_wiener_eval[OF measurable_compose[OF assms(1) multi_wiener_space_component] assms(2,3)])

definition multi_wiener_process :: "'i::finite \<Rightarrow> (real, 'i \<Rightarrow> real \<Rightarrow> real, real) stochastic_process" where
  "multi_wiener_process i = prob_space.process_of multi_wiener borel {0..} (\<lambda>t w. w i t) 0"

lemma
  shows multi_wiener_process_source: "proc_source (multi_wiener_process i) = multi_wiener"
    and multi_wiener_process_target: "proc_target (multi_wiener_process i) = borel"
    and multi_wiener_process_index: "proc_index (multi_wiener_process i) = {0..}"
    and multi_wiener_process_apply: "0 \<le> t \<Longrightarrow> process (multi_wiener_process i) t w = w i t"
proof -
  have m: "\<forall>t\<in>{0..}. (\<lambda>w. w i t) \<in> multi_wiener \<rightarrow>\<^sub>M borel" by simp
  show "proc_source (multi_wiener_process i) = multi_wiener" "proc_target (multi_wiener_process i) = borel"
    unfolding multi_wiener_process_def
    by (simp_all add: prob_space.source_process_of[OF prob_space_multi_wiener m]
        prob_space.target_process_of[OF prob_space_multi_wiener m])
  show "proc_index (multi_wiener_process i) = {0..}"
    unfolding multi_wiener_process_def by (simp add: prob_space.index_process_of[OF prob_space_multi_wiener])
  show "process (multi_wiener_process i) t w = w i t" if "0 \<le> t"
    unfolding multi_wiener_process_def using that
    by (simp add: prob_space.process_process_of[OF prob_space_multi_wiener m])
qed

theorem multi_wiener_brownian_motion: "brownian_motion (multi_wiener_process i)"
proof (intro brownian_motion.intro)
  interpret mw: prob_space multi_wiener by (rule prob_space_multi_wiener)
  have wc: "(\<lambda>w. w i) \<in> multi_wiener \<rightarrow>\<^sub>M wiener_space" by simp
  show "proc_index (multi_wiener_process i) = {0..}" by (rule multi_wiener_process_index)
  show "AE w in proc_source (multi_wiener_process i). process (multi_wiener_process i) 0 w = 0"
    by (rule AE_I2) (auto simp: multi_wiener_process_source multi_wiener_process_apply space_multi_wiener
        multi_wiener_paths_def wiener_paths_def)
  show "indep_increments (multi_wiener_process i)"
  proof (rule indep_incrementsI)
    fix l :: "real list"
    assume l: "set l \<subseteq> proc_index (multi_wiener_process i)" "sorted l" "2 \<le> length l"
    have l0: "0 \<le> l ! k" if "k < length l" for k
      using l(1) nth_mem[OF that] by (auto simp: multi_wiener_process_index)
    have ne: "{1..<length l} \<noteq> {}" using l(3) by auto
    have ind: "prob_space.indep_vars wiener (\<lambda>_. borel)
        (\<lambda>k v. v (l ! k) - v (l ! (k - 1))) {1..<length l}"
    proof -
      have "prob_space.indep_vars (proc_source wiener_process) (\<lambda>_. proc_target wiener_process)
          (\<lambda>k v. process wiener_process (l ! k) v - process wiener_process (l ! (k - 1)) v) {1..<length l}"
        by (rule indep_incrementsE[OF wiener_bm.indep_increments])
          (use l in \<open>auto simp: multi_wiener_process_index wiener_process_index\<close>)
      then show ?thesis unfolding wiener_process_source wiener_process_target
        by (rule prob_space.indep_vars_cong[OF prob_space_wiener, THEN iffD1, OF refl _ refl, rotated])
          (auto simp: wiener_process_apply l0)
    qed
    have "prob_space.indep_vars multi_wiener (\<lambda>_. borel)
        (\<lambda>k x. x i (l ! k) - x i (l ! (k - 1))) {1..<length l}"
      using ind unfolding multi_wiener_component_law[of i, symmetric]
      by (subst (asm) indep_vars_distr_iff[OF prob_space_multi_wiener wc _ ne]) simp_all
    then show "prob_space.indep_vars (proc_source (multi_wiener_process i)) (\<lambda>_. proc_target (multi_wiener_process i))
        (\<lambda>k v. process (multi_wiener_process i) (l ! k) v - process (multi_wiener_process i) (l ! (k - 1)) v)
        {1..<length l}"
      unfolding multi_wiener_process_source multi_wiener_process_target
      by (rule prob_space.indep_vars_cong[OF prob_space_multi_wiener, THEN iffD1, OF refl _ refl, rotated])
        (auto simp: multi_wiener_process_apply l0)
  qed
  show "distr (proc_source (multi_wiener_process i)) borel
      (\<lambda>w. process (multi_wiener_process i) t w - process (multi_wiener_process i) s w) = centered_normal (t - s)"
    if "0 \<le> s" "s \<le> t" for s t
  proof -
    have d: "(\<lambda>w. w t - w s) \<in> wiener_space \<rightarrow>\<^sub>M borel" by measurable
    have "distr multi_wiener borel (\<lambda>x. x i t - x i s) = distr wiener borel (\<lambda>w. w t - w s)"
      unfolding multi_wiener_component_law[of i, symmetric] using distr_distr[OF d wc] by (simp add: comp_def)
    also have "\<dots> = distr (proc_source wiener_process) borel
        (\<lambda>w. process wiener_process t w - process wiener_process s w)"
      using that by (simp add: wiener_process_source wiener_process_apply)
    also have "\<dots> = centered_normal (t - s)" by (rule wiener_bm.normal_increments[OF that])
    finally show ?thesis using that by (simp add: multi_wiener_process_source multi_wiener_process_apply)
  qed
  show "AE w in proc_source (multi_wiener_process i). continuous_on {0..} (\<lambda>t. process (multi_wiener_process i) t w)"
  proof (rule AE_I2)
    fix w assume "w \<in> space (proc_source (multi_wiener_process i))"
    then have "continuous_on {0..} (w i)"
      by (simp add: multi_wiener_process_source space_multi_wiener multi_wiener_paths_def wiener_paths_def)
    then show "continuous_on {0..} (\<lambda>t. process (multi_wiener_process i) t w)"
      by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: multi_wiener_process_apply)
  qed
qed

theorem multi_wiener_indep_increments:
  assumes "set l \<subseteq> {0..}" "sorted l" "2 \<le> length l"
  shows "prob_space.indep_vars multi_wiener (\<lambda>_. borel)
    (\<lambda>(i, k) w. w i (l ! k) - w i (l ! (k - 1))) (UNIV \<times> {1..<length l})"
proof -
  have l0: "0 \<le> l ! k" if "k < length l" for k using assms(1) nth_mem[OF that] by auto
  have ne: "{1..<length l} \<noteq> {}" using assms(3) by auto
  have ind: "prob_space.indep_vars wiener (\<lambda>_. borel)
      (\<lambda>k v. v (l ! k) - v (l ! (k - 1))) {1..<length l}"
  proof -
    have "prob_space.indep_vars (proc_source wiener_process) (\<lambda>_. proc_target wiener_process)
        (\<lambda>k v. process wiener_process (l ! k) v - process wiener_process (l ! (k - 1)) v) {1..<length l}"
      by (rule indep_incrementsE[OF wiener_bm.indep_increments]) (use assms in \<open>auto simp: wiener_process_index\<close>)
    then show ?thesis unfolding wiener_process_source wiener_process_target
      by (rule prob_space.indep_vars_cong[OF prob_space_wiener, THEN iffD1, OF refl _ refl, rotated])
        (auto simp: wiener_process_apply l0)
  qed
  have key: "prob_space.indep_vars multi_wiener (\<lambda>(i, j). borel)
      (\<lambda>(i, k) w. w i (l ! k) - w i (l ! (k - 1))) (UNIV \<times> {1..<length l})"
    unfolding multi_wiener_def
    by (rule indep_vars_PiM_finite_family[of UNIV "{1..<length l}" "\<lambda>_. wiener" "\<lambda>_ _. borel"
        "\<lambda>_ k v. v (l ! k) - v (l ! (k - 1))"]) (use ne ind prob_space_wiener finite_UNIV in auto)
  show ?thesis using key by (simp only: case_prod_const)
qed

definition multi_wiener_shift :: "real \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> real" where
  "multi_wiener_shift s w = (\<lambda>i. wiener_shift s (w i))"

lemma multi_wiener_shift_0 [simp]: "multi_wiener_shift 0 w = w"
  by (simp add: multi_wiener_shift_def)

lemma multi_wiener_shift_add: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow>
  multi_wiener_shift t (multi_wiener_shift s w) = multi_wiener_shift (s + t) w"
  by (simp add: multi_wiener_shift_def wiener_shift_add)

lemma multi_wiener_shift_apply: "w \<in> multi_wiener_paths \<Longrightarrow> 0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow>
  multi_wiener_shift s w i t = w i (s + t) - w i s"
  by (simp add: multi_wiener_shift_def multi_wiener_paths_def wiener_shift_apply)

lemma multi_wiener_shift_paths: "w \<in> multi_wiener_paths \<Longrightarrow> multi_wiener_shift s w \<in> multi_wiener_paths"
  by (simp add: multi_wiener_shift_def multi_wiener_paths_def wiener_shift_paths)

lemma measurable_multi_wiener_shift_joint:
  "(\<lambda>p. multi_wiener_shift (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_wiener_space \<rightarrow>\<^sub>M multi_wiener_space"
proof (rule measurable_multi_wiener_spaceI)
  fix i :: 'a
  have "(\<lambda>p. (fst p, snd p i)) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_wiener_space \<rightarrow>\<^sub>M
      (borel :: real measure) \<Otimes>\<^sub>M wiener_space"
    by measurable
  from measurable_compose[OF this measurable_wiener_shift_joint]
  show "(\<lambda>x. multi_wiener_shift (fst x) (snd x) i) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_wiener_space \<rightarrow>\<^sub>M wiener_space"
    by (simp add: comp_def multi_wiener_shift_def)
qed

lemma measurable_multi_wiener_shift [measurable]: "multi_wiener_shift s \<in> multi_wiener_space \<rightarrow>\<^sub>M multi_wiener_space"
  using measurable_Pair_compose_split[OF measurable_multi_wiener_shift_joint[unfolded split_beta'[symmetric]],
      of "\<lambda>_. s" multi_wiener_space "\<lambda>w. w"]
  by simp

theorem multi_wiener_shift_preserving:
  "0 \<le> s \<Longrightarrow> distr multi_wiener multi_wiener_space (multi_wiener_shift s) = multi_wiener"
proof -
  assume s: "0 \<le> s"
  have pw: "\<And>i. i \<in> UNIV \<Longrightarrow> prob_space wiener" by (rule prob_space_wiener)
  have sh: "wiener_shift s \<in> wiener \<rightarrow>\<^sub>M wiener" by simp
  have dw: "distr wiener wiener (wiener_shift s) = wiener"
    using wiener_shift_preserving[OF s] by (simp add: distr_cong[OF refl sets_wiener[symmetric]])
  have e: "sets (PiM UNIV (\<lambda>_. wiener_space)) = sets (PiM UNIV (\<lambda>_. wiener))"
    by (rule sets_PiM_cong) simp_all
  have "distr multi_wiener multi_wiener_space (multi_wiener_shift s) =
      distr (PiM UNIV (\<lambda>_. wiener)) (PiM UNIV (\<lambda>_. wiener)) (compose UNIV (wiener_shift s))"
    unfolding multi_wiener_def multi_wiener_space_def
    by (rule distr_cong) (simp_all add: e compose_def multi_wiener_shift_def fun_eq_iff)
  also have "\<dots> = PiM UNIV (\<lambda>_. distr wiener wiener (wiener_shift s))"
    by (rule distr_PiM_finite_prob_space'[OF finite]) (use prob_space_wiener sh in auto)
  also have "\<dots> = multi_wiener"
    unfolding multi_wiener_def by (simp add: dw)
  finally show ?thesis .
qed

end
