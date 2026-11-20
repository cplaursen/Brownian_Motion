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

lemma sets_gaussian_finite_law [simp]:
  "sets (gaussian_finite_law ts) = sets (PiM {..<length ts} (\<lambda>_. borel))"
  by (simp add: gaussian_finite_law_def)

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

lemma increment_law_independent:
  assumes nonempty: "ts \<noteq> []"
  shows "prob_space.indep_vars (increment_law ts)
     (\<lambda>i. centered_normal (increment_variance ts i)) (\<lambda>i w. w i)
     {..<length ts}"
proof -
  let ?I = "{..<length ts}"
  let ?M = "\<lambda>i. centered_normal (increment_variance ts i)"
  have prod: "product_prob_space ?M"
    by (rule product_prob_spaceI) (rule prob_space_centered_normal)
  have rv: "\<And>i. i \<in> ?I \<Longrightarrow>
    (\<lambda>w. w i) \<in> measurable (increment_law ts) (?M i)"
    by (simp add: increment_law_def measurable_component_singleton)
  have identity: "(\<lambda>w. \<lambda>i\<in>?I. w i) = (\<lambda>w. restrict w ?I)"
    by (simp add: fun_eq_iff restrict_def)
  have restricted: "PiM ?I ?M =
    distr (increment_law ts) (PiM ?I ?M) (\<lambda>w. restrict w ?I)"
    unfolding increment_law_def
    by (rule product_prob_space.distr_restrict[OF prod]) simp_all
  have law: "distr (increment_law ts) (PiM ?I ?M)
          (\<lambda>w. \<lambda>i\<in>?I. w i) = PiM ?I ?M"
    by (subst identity) (rule restricted[symmetric])
  have iff: "prob_space.indep_vars (increment_law ts) ?M (\<lambda>i w. w i) ?I \<longleftrightarrow>
    distr (increment_law ts) (PiM ?I ?M) (\<lambda>w. \<lambda>i\<in>?I. w i) =
      PiM ?I (\<lambda>i. distr (increment_law ts) (?M i) (\<lambda>w. w i))"
    by (rule prob_space.indep_vars_iff_distr_eq_PiM'[OF prob_space_increment_law])
       (use nonempty rv in auto)
  have marginals: "PiM ?I (\<lambda>i. distr (increment_law ts) (?M i) (\<lambda>w. w i)) =
    PiM ?I ?M"
    by (rule PiM_cong) (auto intro: increment_law_component)
  show ?thesis using iff law marginals by simp
qed

definition coordinate_increments :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "coordinate_increments n w i =
    (if i < n then (if i = 0 then w 0 else w i - w (i - 1)) else undefined)"

lemma coordinate_increments_partial_sums:
  "coordinate_increments n (partial_sums n w) = restrict w {..<n}"
proof (rule ext)
  fix i
  have initial: "0 < n \<Longrightarrow> partial_sums n w 0 = w 0"
    by (simp add: partial_sums_def)
  show "coordinate_increments n (partial_sums n w) i = restrict w {..<n} i"
  proof (cases "i < n")
    case False
    then show ?thesis by (simp add: coordinate_increments_def restrict_def)
  next
    case True
    show ?thesis
    proof (cases "i = 0")
      case True
      with \<open>i < n\<close> show ?thesis
        by (simp add: coordinate_increments_def restrict_def initial)
    next
      case False
      with True have pos: "0 < i" by simp
      have step: "partial_sums n w i - partial_sums n w (i - 1) = w i"
        by (rule partial_sums_increment[OF pos True])
      with True False show ?thesis
        by (simp add: coordinate_increments_def restrict_def)
    qed
  qed
qed

lemma measurable_coordinate_increments:
  "coordinate_increments (length ts) \<in>
    measurable (PiM {..<length ts} (\<lambda>_. borel)) (increment_law ts)"
proof -
  let ?I = "{..<length ts}"
  let ?B = "\<lambda>_. borel"
  have meas: "coordinate_increments (length ts) \<in> measurable (PiM ?I ?B) (PiM ?I ?B)"
  proof (rule measurable_PiM_single')
    fix i assume i: "i \<in> ?I"
    have first: "(\<lambda>w :: nat \<Rightarrow> real. w i) \<in> borel_measurable (PiM ?I ?B)"
      by (rule measurable_component_singleton) (use i in auto)
    show "(\<lambda>w. coordinate_increments (length ts) w i) \<in>
      borel_measurable (PiM ?I ?B)"
    proof (cases "i = 0")
      case True
      with i first show ?thesis by (simp add: coordinate_increments_def)
    next
      case False
      have second: "(\<lambda>w :: nat \<Rightarrow> real. w (i - 1)) \<in>
        borel_measurable (PiM ?I ?B)"
        by (rule measurable_component_singleton) (use i False in auto)
      from i False first second show ?thesis
        by (simp add: coordinate_increments_def borel_measurable_diff)
    qed
  next
    show "coordinate_increments (length ts) \<in>
      space (PiM ?I ?B) \<rightarrow> (\<Pi>\<^sub>E i\<in>?I. space borel)"
      by (auto simp: coordinate_increments_def space_PiM PiE_iff split: if_splits)
  qed
  show ?thesis using meas
    by (simp only: measurable_cong_sets[OF refl sets_increment_law[symmetric]])
qed

lemma gaussian_finite_law_coordinate_increments:
  "distr (gaussian_finite_law ts) (increment_law ts)
    (coordinate_increments (length ts)) = increment_law ts"
proof -
  let ?I = "{..<length ts}"
  have prod: "product_prob_space (\<lambda>i. centered_normal (increment_variance ts i))"
    by (rule product_prob_spaceI) (rule prob_space_centered_normal)
  have "distr (gaussian_finite_law ts) (increment_law ts)
      (coordinate_increments (length ts)) =
    distr (increment_law ts) (increment_law ts)
      (coordinate_increments (length ts) \<circ> partial_sums (length ts))"
    unfolding gaussian_finite_law_def
    by (rule distr_distr[OF measurable_coordinate_increments measurable_partial_sums])
  also have "... = distr (increment_law ts) (increment_law ts)
    (\<lambda>w. restrict w ?I)"
    using coordinate_increments_partial_sums by (intro distr_cong) (auto simp: comp_def)
  also have "... = increment_law ts"
    unfolding increment_law_def
    by (rule sym, rule product_prob_space.distr_restrict[OF prod]) simp_all
  finally show ?thesis .
qed

lemma gaussian_finite_law_independent_increments:
  assumes nonempty: "ts \<noteq> []"
  shows "prob_space.indep_vars (gaussian_finite_law ts)
    (\<lambda>i. centered_normal (increment_variance ts i))
    (\<lambda>i w. coordinate_increments (length ts) w i) {..<length ts}"
proof -
  let ?I = "{..<length ts}"
  let ?M = "\<lambda>i. centered_normal (increment_variance ts i)"
  let ?D = "coordinate_increments (length ts)"
  have full: "?D \<in> measurable (gaussian_finite_law ts) (increment_law ts)"
    using measurable_coordinate_increments
    by (simp only: measurable_cong_sets[OF sets_gaussian_finite_law refl])
  have component: "(\<lambda>w. w i) \<in> measurable (increment_law ts) (?M i)"
    if "i \<in> ?I" for i
    unfolding increment_law_def
    by (rule measurable_component_singleton) (use that in auto)
  have rv: "(\<lambda>w. ?D w i) \<in> measurable (gaussian_finite_law ts) (?M i)"
    if "i \<in> ?I" for i
    using measurable_compose[OF full component[OF that]] by (simp add: comp_def)
  have identity: "(\<lambda>w. \<lambda>i\<in>?I. ?D w i) = ?D"
    by (auto simp: fun_eq_iff coordinate_increments_def)
  have joint: "distr (gaussian_finite_law ts) (PiM ?I ?M)
      (\<lambda>w. \<lambda>i\<in>?I. ?D w i) = PiM ?I ?M"
    using gaussian_finite_law_coordinate_increments[of ts]
    by (simp only: identity increment_law_def)
  have marginals: "distr (gaussian_finite_law ts) (?M i) (\<lambda>w. ?D w i) = ?M i"
    if i: "i \<in> ?I" for i
  proof -
    have "distr (gaussian_finite_law ts) (?M i) (\<lambda>w. ?D w i) =
      distr (distr (gaussian_finite_law ts) (increment_law ts) ?D)
        (?M i) (\<lambda>w. w i)"
      using distr_distr[OF component[OF i] full] by (simp add: comp_def)
    also have "... = ?M i"
      using increment_law_component[of i ts] i
      by (simp add: gaussian_finite_law_coordinate_increments)
    finally show ?thesis .
  qed
  have iff: "prob_space.indep_vars (gaussian_finite_law ts) ?M
      (\<lambda>i w. ?D w i) ?I \<longleftrightarrow>
    distr (gaussian_finite_law ts) (PiM ?I ?M)
      (\<lambda>w. \<lambda>i\<in>?I. ?D w i) =
    PiM ?I (\<lambda>i. distr (gaussian_finite_law ts) (?M i) (\<lambda>w. ?D w i))"
    by (rule prob_space.indep_vars_iff_distr_eq_PiM'[OF prob_space_gaussian_finite_law])
       (use nonempty rv in auto)
  have product: "PiM ?I (\<lambda>i. distr (gaussian_finite_law ts) (?M i) (\<lambda>w. ?D w i)) =
    PiM ?I ?M"
    by (rule PiM_cong) (auto intro: marginals)
  show ?thesis using iff joint product by simp
qed

lemma partial_sums_restrict:
  assumes "k \<le> n"
  shows "restrict (partial_sums n w) {..<k} =
    partial_sums k (restrict w {..<k})"
  using assms by (intro ext) (auto simp: restrict_def partial_sums_def intro!: sum.cong)

lemma increment_variance_take:
  assumes "k \<le> length ts" "i < k"
  shows "increment_variance (take k ts) i = increment_variance ts i"
proof -
  have len: "length (take k ts) = k" using assms by simp
  have nth: "take k ts ! j = ts ! j" if "j < k" for j
    using that assms by simp
  show ?thesis
    using assms len nth by (cases i) (auto simp: increment_variance_def)
qed

lemma increment_law_prefix:
  assumes k: "k \<le> length ts"
  shows "distr (increment_law ts)
    (PiM {..<k} (\<lambda>i. centered_normal (increment_variance (take k ts) i)))
    (\<lambda>w. restrict w {..<k}) = increment_law (take k ts)"
proof -
  have prod: "product_prob_space (\<lambda>i. centered_normal (increment_variance ts i))"
    by (rule product_prob_spaceI) (rule prob_space_centered_normal)
  have targets: "PiM {..<k} (\<lambda>i. centered_normal (increment_variance (take k ts) i)) =
      PiM {..<k} (\<lambda>i. centered_normal (increment_variance ts i))"
    by (intro PiM_cong) (auto simp: k increment_variance_take)
  have restricted: "distr (PiM {..<length ts}
        (\<lambda>i. centered_normal (increment_variance ts i)))
        (PiM {..<k} (\<lambda>i. centered_normal (increment_variance ts i)))
        (\<lambda>w. restrict w {..<k}) =
      PiM {..<k} (\<lambda>i. centered_normal (increment_variance ts i))"
    by (rule sym, rule product_prob_space.distr_restrict[OF prod]) (use k in auto)
  show ?thesis
    unfolding increment_law_def
    using k by (simp only: length_take min_absorb2 targets restricted)
qed

lemma gaussian_finite_law_prefix:
  assumes k: "k \<le> length ts"
  shows "distr (gaussian_finite_law ts) (PiM {..<k} (\<lambda>_. borel))
    (\<lambda>w. restrict w {..<k}) = gaussian_finite_law (take k ts)"
proof -
  let ?B = "\<lambda>_. borel"
  have length: "length (take k ts) = k" using k by simp
  have measurable_restrict: "(\<lambda>w. restrict w {..<k}) \<in>
      measurable (PiM {..<length ts} ?B) (PiM {..<k} ?B)"
    by (rule measurable_restrict_subset) (use k in auto)
  have measurable_sums: "partial_sums k \<in>
      measurable (increment_law (take k ts)) (PiM {..<k} ?B)"
    using measurable_partial_sums[of "take k ts"] by (simp only: length)
  have target_sets: "sets (increment_law (take k ts)) = sets (PiM {..<k} ?B)"
    by (simp only: sets_increment_law length)
  have measurable_increments: "(\<lambda>w. restrict w {..<k}) \<in>
      measurable (increment_law ts) (increment_law (take k ts))"
    using measurable_restrict
    by (simp only: measurable_cong_sets[OF sets_increment_law target_sets])
  have "distr (gaussian_finite_law ts) (PiM {..<k} ?B)
      (\<lambda>w. restrict w {..<k}) =
    distr (increment_law ts) (PiM {..<k} ?B)
      ((\<lambda>w. restrict w {..<k}) \<circ> partial_sums (length ts))"
    unfolding gaussian_finite_law_def
    by (rule distr_distr[OF measurable_restrict measurable_partial_sums])
  also have "... = distr (increment_law ts) (PiM {..<k} ?B)
      (partial_sums k \<circ> (\<lambda>w. restrict w {..<k}))"
    using partial_sums_restrict[OF k] by (intro distr_cong) (auto simp: comp_def)
  also have "... = distr (distr (increment_law ts) (increment_law (take k ts))
      (\<lambda>w. restrict w {..<k})) (PiM {..<k} ?B) (partial_sums k)"
    by (rule distr_distr[OF measurable_sums measurable_increments, symmetric])
  also have "... = gaussian_finite_law (take k ts)"
  proof -
    have prefix: "distr (increment_law ts) (increment_law (take k ts))
        (\<lambda>w. restrict w {..<k}) = increment_law (take k ts)"
      using increment_law_prefix[OF k]
      by (simp only: increment_law_def length)
    show ?thesis by (simp only: prefix gaussian_finite_law_def length)
  qed
  finally show ?thesis .
qed

corollary gaussian_finite_law_butlast:
  assumes "ts \<noteq> []"
  shows "distr (gaussian_finite_law ts)
    (PiM {..<length (butlast ts)} (\<lambda>_. borel))
    (\<lambda>w. restrict w {..<length (butlast ts)}) =
    gaussian_finite_law (butlast ts)"
  using gaussian_finite_law_prefix[of "length ts - 1" ts] assms
  by (simp add: butlast_conv_take)

text \<open>Next: merge adjacent independent normals to prove consistency
  when deleting an intermediate time. Prove consistency for the actual joint
  laws, not the AFP stochastic-process operation distributions (which forms a
  product of one-dimensional marginals).\<close>

end
