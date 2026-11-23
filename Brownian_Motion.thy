theory Brownian_Motion
  imports Gaussian_Process
begin

section \<open>Brownian motion\<close>

lemma gaussian_process_fourth_increment_moment_ordered:
  assumes s: "0 \<le> s" and st: "s \<le> t"
  shows "(\<integral>\<^sup>+ w. ennreal (dist (process gaussian_process t w)
    (process gaussian_process s w) ^ 4) \<partial>proc_source gaussian_process) =
    ennreal (3 * (dist t s)^2)"
proof -
  have meas: "(\<lambda>w. process gaussian_process t w -
    process gaussian_process s w) \<in> borel_measurable (proc_source gaussian_process)"
    using stochastic_process_measurable[of gaussian_process t]
      stochastic_process_measurable[of gaussian_process s]
    by (simp add: gaussian_process_target)
  have law: "distr (proc_source gaussian_process) borel
    (\<lambda>w. process gaussian_process t w - process gaussian_process s w) =
    centered_normal (t - s)"
    by (rule gaussian_process_increment_law[OF s st])
  have f_base: "(\<lambda>x :: real. ennreal (x^4)) \<in> borel_measurable borel"
    by measurable
  have f_meas: "(\<lambda>x :: real. ennreal (x^4)) \<in>
    borel_measurable (centered_normal (t - s))"
    using f_base
    by (simp only: measurable_cong_sets[OF sets_centered_normal refl])
  have f_meas_distr: "(\<lambda>x :: real. ennreal (x^4)) \<in>
    borel_measurable (distr (proc_source gaussian_process) borel
      (\<lambda>w. process gaussian_process t w - process gaussian_process s w))"
    using f_meas by (simp only: law)
  have "(\<integral>\<^sup>+ w. ennreal ((process gaussian_process t w -
      process gaussian_process s w)^4) \<partial>proc_source gaussian_process) =
    (\<integral>\<^sup>+ x. ennreal (x^4) \<partial>centered_normal (t - s))"
    using nn_integral_distr[OF meas f_meas_distr] by (simp only: law)
  also have "... = ennreal (3 * (t - s)^2)"
    by (rule centered_normal_fourth_nn_integral) (use st in simp)
  finally show ?thesis using st
    by (simp add: dist_real_def power_even_abs)
qed

lemma gaussian_process_fourth_increment_moment:
  assumes s: "0 \<le> s" and t: "0 \<le> t"
  shows "(\<integral>\<^sup>+ w. ennreal (dist (process gaussian_process t w)
    (process gaussian_process s w) ^ 4) \<partial>proc_source gaussian_process) =
    ennreal (3 * (dist t s)^2)"
proof (cases "s \<le> t")
  case True
  then show ?thesis by (rule gaussian_process_fourth_increment_moment_ordered[OF s])
next
  case False
  then have st: "t \<le> s" by simp
  have "(\<integral>\<^sup>+ w. ennreal (dist (process gaussian_process t w)
      (process gaussian_process s w) ^ 4) \<partial>proc_source gaussian_process) =
    (\<integral>\<^sup>+ w. ennreal (dist (process gaussian_process s w)
      (process gaussian_process t w) ^ 4) \<partial>proc_source gaussian_process)"
    by (simp add: dist_commute)
  also have "... = ennreal (3 * (dist s t)^2)"
    by (rule gaussian_process_fourth_increment_moment_ordered[OF t st])
  finally show ?thesis by (simp add: dist_commute)
qed

lemma gaussian_process_KC_bound:
  assumes "0 \<le> s" "0 \<le> t"
  shows "(\<integral>\<^sup>+ w. dist (process gaussian_process t w)
    (process gaussian_process s w) powr 4 \<partial>proc_source gaussian_process) \<le>
    3 * dist t s powr 2"
  using gaussian_process_fourth_increment_moment[OF assms]
  by (simp add: powr_realpow)

lemma gaussian_process_Kolmogorov_Chentsov:
  assumes "0 < \<gamma>" "\<gamma> < 1 / 4"
  shows "Kolmogorov_Chentsov gaussian_process 4 1 3 \<gamma>"
proof (unfold_locales)
  fix s t :: real
  assume "0 \<le> s" "0 \<le> t"
  then show "(\<integral>\<^sup>+ w. dist (process gaussian_process t w)
      (process gaussian_process s w) powr 4 \<partial>proc_source gaussian_process) \<le>
    3 * dist t s powr (1 + 1)"
    using gaussian_process_KC_bound[OF \<open>0 \<le> s\<close> \<open>0 \<le> t\<close>] by simp
qed (use assms in \<open>auto simp: gaussian_process_index gaussian_process_target\<close>)

theorem gaussian_process_continuous_modification:
  assumes "0 < \<gamma>" "\<gamma> < 1 / 4"
  shows "\<exists>B. modification gaussian_process B \<and>
    (\<forall>w. local_holder_on \<gamma> {0..} (\<lambda>t. process B t w))"
  using Kolmogorov_Chentsov.continuous_modification
    [OF gaussian_process_Kolmogorov_Chentsov[OF assms]] .

theorem brownian_continuous_modification:
  assumes gamma: "0 < \<gamma>" "\<gamma> < 1 / 4"
  shows "\<exists>B. modification gaussian_process B \<and>
    (\<forall>w. local_holder_on \<gamma> {0..} (\<lambda>t. process B t w)) \<and>
    indep_increments B \<and>
    (AE w in proc_source B. process B 0 w = 0) \<and>
    (\<forall>s t. 0 \<le> s \<and> s \<le> t \<longrightarrow>
      distr (proc_source B) borel
        (\<lambda>w. process B t w - process B s w) = centered_normal (t - s))"
proof -
  obtain B where mod: "modification gaussian_process B"
    and holder: "\<forall>w. local_holder_on \<gamma> {0..} (\<lambda>t. process B t w)"
    using gaussian_process_continuous_modification[OF gamma] by blast
  have compat: "compatible gaussian_process B" by (rule modificationD(1)[OF mod])
  have source: "proc_source B = proc_source gaussian_process"
    using compatible_source[OF compat] by simp
  have target: "sets (proc_target B) = sets borel"
    using compatible_target[OF compat] by (simp add: gaussian_process_target)
  have indep: "indep_increments B"
    using modification_indep_increments[OF mod target] gaussian_process_indep_increments
    by blast
  have zero: "AE w in proc_source B. process B 0 w = 0"
  proof -
    have ae: "AE w in proc_source gaussian_process.
      process gaussian_process 0 w = process B 0 w"
      by (rule modificationD(2)[OF mod]) (simp add: gaussian_process_index)
    show ?thesis using ae gaussian_process_starts_at_zero
      by (simp only: source) auto
  qed
  have inc: "distr (proc_source B) borel
      (\<lambda>w. process B t w - process B s w) = centered_normal (t - s)"
    if s: "0 \<le> s" and st: "s \<le> t" for s t
  proof -
    have s_index: "s \<in> proc_index gaussian_process"
      using s by (simp add: gaussian_process_index)
    have t_index: "t \<in> proc_index gaussian_process"
      using s st by (simp add: gaussian_process_index)
    have ae_s: "AE w in proc_source gaussian_process.
      process gaussian_process s w = process B s w"
      by (rule modificationD(2)[OF mod s_index])
    have ae_t: "AE w in proc_source gaussian_process.
      process gaussian_process t w = process B t w"
      by (rule modificationD(2)[OF mod t_index])
    have ae: "AE w in proc_source gaussian_process.
      process B t w - process B s w =
        process gaussian_process t w - process gaussian_process s w"
      using ae_s ae_t by eventually_elim simp
    have rv_gauss: "(\<lambda>w. process gaussian_process t w -
      process gaussian_process s w) \<in> borel_measurable (proc_source gaussian_process)"
      using stochastic_process_measurable[of gaussian_process t]
        stochastic_process_measurable[of gaussian_process s]
      by (simp add: gaussian_process_target)
    have B_t: "process B t \<in> borel_measurable (proc_source B)"
      using stochastic_process_measurable[of B t]
      by (simp only: measurable_cong_sets[OF refl target])
    have B_s: "process B s \<in> borel_measurable (proc_source B)"
      using stochastic_process_measurable[of B s]
      by (simp only: measurable_cong_sets[OF refl target])
    have rv_B: "(\<lambda>w. process B t w - process B s w) \<in>
      borel_measurable (proc_source B)"
      using B_t B_s by simp
    have "distr (proc_source B) borel
      (\<lambda>w. process B t w - process B s w) =
      distr (proc_source gaussian_process) borel
        (\<lambda>w. process gaussian_process t w - process gaussian_process s w)"
      by (rule distr_cong_AE[OF source refl _ rv_B rv_gauss])
         (use ae in \<open>simp only: source\<close>)
    also have "... = centered_normal (t - s)"
      by (rule gaussian_process_increment_law[OF s st])
    finally show ?thesis .
  qed
  show ?thesis using mod holder indep zero inc by blast
qed

text \<open>The Gaussian projective limit admits a locally Holder-continuous
  Brownian modification with independent normal increments and initial value
  zero almost surely. The existence theorem leaves the modification abstract.\<close>

end
