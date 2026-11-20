theory Gaussian_Increments
  imports "Kolmogorov_Chentsov.Kolmogorov_Chentsov" "HOL-Probability.Distributions"
begin

section \<open>Normal laws for increments\<close>

text \<open>HOL-Probability's normal_density takes a standard deviation, not a variance.
  The zero-variance case is a point mass; no zero-standard-deviation density is used.
  The negative-variance branch makes this a total measure-valued function, but
  subsequent theorems about Gaussian increments will assume nonnegative variances.\<close>

definition centered_normal :: "real \<Rightarrow> real measure" where
  "centered_normal v =
    (if v \<le> 0 then return borel 0
     else density lborel (normal_density 0 (sqrt v)))"

lemma centered_normal_zero [simp]: "centered_normal 0 = return borel 0"
  by (simp add: centered_normal_def)

lemma centered_normal_nonpositive [simp]:
  "v \<le> 0 \<Longrightarrow> centered_normal v = return borel 0"
  by (simp add: centered_normal_def)

lemma prob_space_centered_normal [intro]: "prob_space (centered_normal v)"
proof (cases "v \<le> 0")
  case True
  then show ?thesis by (simp add: centered_normal_def prob_space_return)
next
  case False
  then have sigma: "0 < sqrt v" by simp
  show ?thesis
    using False sigma by (simp add: centered_normal_def prob_space_normal_density)
qed

lemma sets_centered_normal [simp]: "sets (centered_normal v) = sets borel"
  by (simp add: centered_normal_def)

lemma integrable_centered_normal_moment:
  assumes "0 \<le> v"
  shows "integrable (centered_normal v) (\<lambda>x. x^k)"
proof (cases "v = 0")
  case True
  then show ?thesis
    by (intro integrableI_bounded) (simp_all add: nn_integral_return)
next
  case False
  with assms have "0 < v" by simp
  then show ?thesis
    using integrable_normal_moment[of "sqrt v" 0 k]
    by (simp add: centered_normal_def integrable_density normal_density_nonneg)
qed

lemma centered_normal_mean:
  assumes "0 \<le> v"
  shows "(\<integral>x. x \<partial>centered_normal v) = 0"
proof (cases "v = 0")
  case True
  then show ?thesis by (simp add: integral_return)
next
  case False
  with assms have "0 < v" by simp
  then have "0 < sqrt v" by simp
  then show ?thesis
    using \<open>0 < v\<close> integral_normal_moment_nz_1[of "sqrt v" 0]
    by (simp add: centered_normal_def integral_density normal_density_nonneg)
qed

lemma centered_normal_fourth_moment:
  assumes "0 \<le> v"
  shows "(\<integral>x. x^4 \<partial>centered_normal v) = 3 * v^2"
proof (cases "v = 0")
  case True
  then show ?thesis by (simp add: integral_return)
next
  case False
  with assms have v: "0 < v" by simp
  then have sigma: "0 < sqrt v" by simp
  have "(\<integral>x. x^4 \<partial>centered_normal v) =
        (\<integral>x. normal_density 0 (sqrt v) x * x^4 \<partial>lborel)"
    using v by (simp add: centered_normal_def integral_density normal_density_nonneg)
  also have "... = 3 * v^2"
    using integral_normal_moment_even[OF sigma, of 0 2]
    by (simp add: power2_eq_square fact_numeral)
  finally show ?thesis .
qed

lemma centered_normal_fourth_nn_integral:
  assumes v: "0 \<le> v"
  shows "(\<integral>\<^sup>+x. ennreal (x^4) \<partial>centered_normal v) = ennreal (3 * v^2)"
proof (cases "v = 0")
  case True
  then show ?thesis
    by (simp add: centered_normal_def nn_integral_return)
next
  case False
  with v have pos: "0 < v" by simp
  then have sigma: "0 < sqrt v" by simp
  have integrable: "integrable lborel (\<lambda>x. normal_density 0 (sqrt v) x * x^4)"
    using integrable_normal_moment[OF sigma, of 0 4] by simp
  have "(\<integral>\<^sup>+x. ennreal (x^4) \<partial>centered_normal v) =
    (\<integral>\<^sup>+x. ennreal (normal_density 0 (sqrt v) x * x^4) \<partial>lborel)"
    using pos by (simp add: centered_normal_def nn_integral_density ennreal_mult')
  also have "... = (\<integral>x. normal_density 0 (sqrt v) x * x^4 \<partial>lborel)"
    by (rule nn_integral_eq_integral) (auto intro: integrable)
  also have "... = 3 * v^2"
    using integral_normal_moment_even[OF sigma, of 0 2]
    by (simp add: power2_eq_square fact_numeral)
  finally show ?thesis .
qed

end
