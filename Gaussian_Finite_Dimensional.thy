theory Gaussian_Finite_Dimensional
  imports Gaussian_Increments
begin

section \<open>Finite-dimensional laws from independent increments\<close>

text \<open>The list of times will be assumed sorted, distinct, and nonnegative in
  subsequent results. Index 0 represents the increment from time 0 to ts!0.
  Out-of-range indices are assigned variance 0 to keep this definition total.\<close>

definition increment_variance :: "real list \<Rightarrow> nat \<Rightarrow> real" where
  "increment_variance ts i =
    (if i \<ge> length ts then 0
     else if i = 0 then ts ! 0
     else ts ! i - ts ! (i - 1))"

lemma increment_variance_nonnegative:
  assumes "sorted ts" "\<forall>t\<in>set ts. 0 \<le> t" "i < length ts"
  shows "0 \<le> increment_variance ts i"
  using assms by (cases i) (auto simp: increment_variance_def sorted_iff_nth_mono)

definition increment_law :: "real list \<Rightarrow> (nat \<Rightarrow> real) measure" where
  "increment_law ts =
    PiM {..<length ts} (\<lambda>i. centered_normal (increment_variance ts i))"

lemma prob_space_increment_law [intro]: "prob_space (increment_law ts)"
  unfolding increment_law_def
  by (rule prob_space_PiM) (simp add: prob_space_centered_normal)

lemma sets_increment_law [simp]:
  "sets (increment_law ts) = sets (PiM {..<length ts} (\<lambda>_. borel))"
  unfolding increment_law_def
  by (rule sets_PiM_cong) simp_all

lemma increment_law_component:
  assumes "i < length ts"
  shows "distr (increment_law ts) (centered_normal (increment_variance ts i))
           (\<lambda>w. w i) = centered_normal (increment_variance ts i)"
  unfolding increment_law_def
  by (rule distr_PiM_component) (auto intro: prob_space_centered_normal simp: assms)

definition partial_sums :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "partial_sums n increments i =
    (if i < n then (\<Sum>j\<le>i. increments j) else undefined)"

lemma partial_sums_increment:
  assumes "0 < i" "i < n"
  shows "partial_sums n w i - partial_sums n w (i - 1) = w i"
  using assms by (cases i) (simp_all add: partial_sums_def sum.atMost_Suc)

definition gaussian_finite_law :: "real list \<Rightarrow> (nat \<Rightarrow> real) measure" where
  "gaussian_finite_law ts =
    distr (increment_law ts) (PiM {..<length ts} (\<lambda>_. borel))
      (partial_sums (length ts))"

lemma measurable_partial_sums:
  "partial_sums (length ts) \<in>
    measurable (increment_law ts) (PiM {..<length ts} (\<lambda>_. borel))"
proof (rule measurable_PiM_single')
  fix i assume i: "i \<in> {..<length ts}"
  have eq: "borel_measurable (increment_law ts) =
      borel_measurable (PiM {..<length ts} (\<lambda>_. borel))"
    by (rule measurable_cong_sets) simp_all
  show "(\<lambda>w. partial_sums (length ts) w i) \<in> borel_measurable (increment_law ts)"
    using i by (auto simp: eq partial_sums_def intro!: borel_measurable_sum measurable_component_singleton)
next
  show "partial_sums (length ts) \<in>
    space (increment_law ts) \<rightarrow> (\<Pi>\<^sub>E i\<in>{..<length ts}. space borel)"
    by (auto simp: partial_sums_def space_PiM PiE_iff split: if_splits)
qed

lemma prob_space_gaussian_finite_law [intro]: "prob_space (gaussian_finite_law ts)"
  unfolding gaussian_finite_law_def
  by (rule prob_space.prob_space_distr[OF prob_space_increment_law measurable_partial_sums])

lemma gaussian_finite_law_empty:
  "gaussian_finite_law [] = PiM {} (\<lambda>_. borel)"
proof -
  have "gaussian_finite_law [] =
    distr (count_space {\<lambda>_. undefined}) (count_space {\<lambda>_. undefined}) (partial_sums 0)"
    by (simp add: gaussian_finite_law_def increment_law_def PiM_empty)
  also have "... = distr (count_space {\<lambda>_. undefined}) (count_space {\<lambda>_. undefined}) id"
    by (rule distr_cong) (auto simp: partial_sums_def)
  also have "... = PiM {} (\<lambda>_. borel)"
    by (simp add: PiM_empty id_def)
  finally show ?thesis .
qed

lemma gaussian_finite_law_initial:
  assumes ts: "ts \<noteq> []"
  shows "distr (gaussian_finite_law ts) borel (\<lambda>w. w 0) =
    centered_normal (ts ! 0)"
proof -
  have idx: "0 < length ts" using ts by simp
  have coord: "(\<lambda>w. w 0) \<in> measurable (PiM {..<length ts} (\<lambda>_. borel)) borel"
    by (rule measurable_component_singleton) (simp add: ts)
  have "distr (gaussian_finite_law ts) borel (\<lambda>w. w 0) =
        distr (increment_law ts) borel ((\<lambda>w. w 0) \<circ> partial_sums (length ts))"
    unfolding gaussian_finite_law_def
    by (rule distr_distr[OF coord measurable_partial_sums])
  also have "... = distr (increment_law ts) borel (\<lambda>w. w 0)"
    by (rule distr_cong) (simp_all add: partial_sums_def ts)
  also have "... = centered_normal (increment_variance ts 0)"
    using increment_law_component[OF idx]
    by (simp cong: distr_cong)
  also have "... = centered_normal (ts ! 0)"
    using idx by (simp add: increment_variance_def)
  finally show ?thesis .
qed

lemma gaussian_finite_law_starts_at_zero:
  assumes ts: "ts \<noteq> []" "ts ! 0 = 0"
  shows "AE w in gaussian_finite_law ts. w 0 = 0"
proof -
  have coord: "(\<lambda>w. w 0) \<in> borel_measurable (gaussian_finite_law ts)"
    by (simp add: gaussian_finite_law_def measurable_component_singleton ts)
  have law: "distr (gaussian_finite_law ts) borel (\<lambda>w. w 0) = return borel 0"
    using gaussian_finite_law_initial[OF ts(1)] ts(2) by simp
  have ae_zero: "AE x in return borel (0::real). x = 0"
    by (subst AE_return) (auto simp: Measurable.pred_def)
  have "AE x in distr (gaussian_finite_law ts) borel (\<lambda>w. w 0). x = 0"
    using ae_zero by (simp only: law)
  then show ?thesis by (rule AE_distrD[OF coord])
qed

lemma gaussian_finite_law_increment:
  assumes i: "0 < i" "i < length ts"
  shows "distr (gaussian_finite_law ts) borel (\<lambda>w. w i - w (i - 1)) =
    centered_normal (increment_variance ts i)"
proof -
  have first: "(\<lambda>w :: nat \<Rightarrow> real. w i) \<in>
      borel_measurable (PiM {..<length ts} (\<lambda>_. borel))"
    by (rule measurable_component_singleton) (use i in auto)
  have second: "(\<lambda>w :: nat \<Rightarrow> real. w (i - 1)) \<in>
      borel_measurable (PiM {..<length ts} (\<lambda>_. borel))"
    by (rule measurable_component_singleton) (use i in auto)
  have coord: "(\<lambda>w :: nat \<Rightarrow> real. w i - w (i - 1)) \<in>
      borel_measurable (PiM {..<length ts} (\<lambda>_. borel))"
    using first second by (rule borel_measurable_diff)
  have "distr (gaussian_finite_law ts) borel (\<lambda>w. w i - w (i - 1)) =
        distr (increment_law ts) borel
          ((\<lambda>w. w i - w (i - 1)) \<circ> partial_sums (length ts))"
    unfolding gaussian_finite_law_def
    by (rule distr_distr[OF coord measurable_partial_sums])
  also have "... = distr (increment_law ts) borel (\<lambda>w. w i)"
    using partial_sums_increment[OF i] by (intro distr_cong) (auto simp: comp_def)
  also have "... = centered_normal (increment_variance ts i)"
    using increment_law_component[OF i(2)] by (simp cong: distr_cong)
  finally show ?thesis .
qed

text \<open>Next: show that these laws have the expected normal
  independent increments, and are consistent under deletion of any time.
  Prove consistency for the actual joint laws, not the AFP stochastic-process
  operation distributions (which forms a product of one-dimensional marginals).\<close>

end
