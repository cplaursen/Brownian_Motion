theory Gaussian_Process
  imports Gaussian_Finite_Dimensional "HOL-Probability.Projective_Limit"
begin

section \<open>From consistent laws to a Gaussian process\<close>

definition ordered_times :: "real set \<Rightarrow> real list" where
  "ordered_times T = sorted_list_of_set T"

definition time_index :: "real set \<Rightarrow> real \<Rightarrow> nat" where
  "time_index T t = (THE i. i < length (ordered_times T) \<and> ordered_times T ! i = t)"

lemma ordered_times_finite:
  assumes "finite T"
  shows "set (ordered_times T) = T" "distinct (ordered_times T)"
    "sorted (ordered_times T)" "length (ordered_times T) = card T"
  using assms by (simp_all add: ordered_times_def)

lemma time_index_unique:
  assumes finite: "finite T" and t: "t \<in> T"
  shows "time_index T t < length (ordered_times T)"
    "ordered_times T ! time_index T t = t"
proof -
  have membership: "t \<in> set (ordered_times T)"
    using ordered_times_finite[OF finite] t by simp
  then obtain i where i: "i < length (ordered_times T)"
    "ordered_times T ! i = t" by (auto simp: in_set_conv_nth)
  have unique: "j = i" if "j < length (ordered_times T)"
    "ordered_times T ! j = t" for j
    using ordered_times_finite(2)[OF finite] that i
    by (auto simp: distinct_conv_nth)
  have equivalence: "(j < length (ordered_times T) \<and> ordered_times T ! j = t) \<longleftrightarrow> j = i"
    for j using i unique by blast
  have index: "time_index T t = i"
    unfolding time_index_def by (simp only: equivalence; rule the_equality; simp)
  show "time_index T t < length (ordered_times T)"
    "ordered_times T ! time_index T t = t" using index i by auto
qed

lemma ordered_times_delete:
  assumes finite: "finite T" and t: "t \<in> T"
  shows "ordered_times (T - {t}) =
    delete_time (ordered_times T) (time_index T t)"
proof -
  let ?xs = "ordered_times T"
  let ?j = "time_index T t"
  have j: "?j < length ?xs" and nth: "?xs ! ?j = t"
    using time_index_unique[OF finite t] by auto
  have absent: "t \<notin> set (take ?j ?xs)"
  proof
    assume "t \<in> set (take ?j ?xs)"
    then obtain k where k: "k < ?j" "?xs ! k = t"
      by (auto simp: in_set_conv_nth)
    have "k = ?j"
      using k nth j ordered_times_finite(2)[OF finite]
      by (auto simp: distinct_conv_nth)
    with k show False by simp
  qed
  have split: "?xs = take ?j ?xs @ t # drop (Suc ?j) ?xs"
    using id_take_nth_drop[OF j] nth by simp
  have remove: "remove1 t ?xs = delete_time ?xs ?j"
    by (subst split) (simp add: delete_time_def remove1_append absent)
  have "ordered_times (T - {t}) = remove1 t ?xs"
    using finite by (simp add: ordered_times_def sorted_list_of_set_remove)
  with remove show ?thesis by simp
qed

definition set_coordinates :: "real set \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real" where
  "set_coordinates T w = (\<lambda>t\<in>T. w (time_index T t))"

lemma set_coordinates_delete:
  assumes finite: "finite T" and t: "t \<in> T"
  shows "set_coordinates (T - {t})
      (delete_coordinate (length (ordered_times T)) (time_index T t) w) =
    restrict (set_coordinates T w) (T - {t})"
proof (rule ext)
  fix s
  show "set_coordinates (T - {t})
      (delete_coordinate (length (ordered_times T)) (time_index T t) w) s =
    restrict (set_coordinates T w) (T - {t}) s"
  proof (cases "s \<in> T - {t}")
    case False
    have lhs: "set_coordinates (T - {t})
      (delete_coordinate (length (ordered_times T)) (time_index T t) w) s = undefined"
      using False by (simp only: set_coordinates_def restrict_def if_False)
    have rhs: "restrict (set_coordinates T w) (T - {t}) s = undefined"
      using False by (simp only: restrict_def if_False)
    show ?thesis using lhs rhs by simp
  next
    case True
    let ?xs = "ordered_times T"
    let ?ys = "ordered_times (T - {t})"
    let ?j = "time_index T t"
    let ?i = "time_index (T - {t}) s"
    let ?k = "if ?i < ?j then ?i else Suc ?i"
    have j: "?j < length ?xs" by (rule time_index_unique(1)[OF finite t])
    have i: "?i < length ?ys" and y: "?ys ! ?i = s"
      using time_index_unique[OF _ True] finite by auto
    have deletion: "?ys = delete_time ?xs ?j"
      by (rule ordered_times_delete[OF finite t])
    have len: "length ?ys = length ?xs - 1"
      by (simp add: deletion delete_time_length[OF j])
    have k: "?k < length ?xs" using i len by auto
    have xy: "?ys ! ?i = ?xs ! ?k"
      using delete_time_nth[OF j, of ?i] i deletion
      by (cases "?i < ?j") auto
    have x: "?xs ! ?k = s" using xy y by simp
    have s_index: "time_index T s < length ?xs" "?xs ! time_index T s = s"
      using time_index_unique[OF finite] True by auto
    have inj: "inj_on (nth ?xs) {..<length ?xs}"
      using ordered_times_finite(2)[OF finite]
      by (auto simp: distinct_conv_nth inj_on_def)
    have index: "time_index T s = ?k"
      by (rule inj_onD[OF inj]) (use s_index k x in auto)
    show ?thesis using True i len index
      by (simp add: set_coordinates_def delete_coordinate_def restrict_def)
  qed
qed

definition gaussian_set_law :: "real set \<Rightarrow> (real \<Rightarrow> real) measure" where
  "gaussian_set_law T =
    distr (gaussian_finite_law (ordered_times T)) (PiM T (\<lambda>_. borel))
      (set_coordinates T)"

lemma measurable_set_coordinates:
  assumes finite: "finite T"
  shows "set_coordinates T \<in>
    measurable (PiM {..<length (ordered_times T)} (\<lambda>_. borel))
      (PiM T (\<lambda>_. borel))"
proof (rule measurable_PiM_single')
  fix t assume t: "t \<in> T"
  show "(\<lambda>w. set_coordinates T w t) \<in>
    borel_measurable (PiM {..<length (ordered_times T)} (\<lambda>_. borel))"
    using time_index_unique(1)[OF finite t]
    by (simp add: set_coordinates_def measurable_component_singleton t)
next
  show "set_coordinates T \<in>
    space (PiM {..<length (ordered_times T)} (\<lambda>_. borel)) \<rightarrow>
      (\<Pi>\<^sub>E t\<in>T. space borel)"
    by (auto simp: set_coordinates_def space_PiM PiE_iff split: if_splits)
qed

lemma prob_space_gaussian_set_law:
  assumes "finite T"
  shows "prob_space (gaussian_set_law T)"
proof -
  have measurable: "set_coordinates T \<in>
    measurable (gaussian_finite_law (ordered_times T)) (PiM T (\<lambda>_. borel))"
    using measurable_set_coordinates[OF assms]
    by (simp only: measurable_cong_sets[OF sets_gaussian_finite_law refl])
  show ?thesis unfolding gaussian_set_law_def
    by (rule prob_space.prob_space_distr[OF prob_space_gaussian_finite_law measurable])
qed

lemma sets_gaussian_set_law:
  "sets (gaussian_set_law T) = sets (PiM T (\<lambda>_. borel))"
  by (simp add: gaussian_set_law_def)

lemma gaussian_set_law_delete:
  assumes finite: "finite T" and nonnegative: "T \<subseteq> {0..}"
    and t: "t \<in> T"
  shows "distr (gaussian_set_law T) (PiM (T - {t}) (\<lambda>_. borel))
    (\<lambda>w. restrict w (T - {t})) = gaussian_set_law (T - {t})"
proof -
  let ?S = "T - {t}"
  let ?xs = "ordered_times T"
  let ?ys = "ordered_times ?S"
  let ?j = "time_index T t"
  let ?B = "\<lambda>_. borel"
  let ?del = "delete_coordinate (length ?xs) ?j"
  have j: "?j < length ?xs" by (rule time_index_unique(1)[OF finite t])
  have deletion: "?ys = delete_time ?xs ?j"
    by (rule ordered_times_delete[OF finite t])
  have ordered: "sorted ?xs" using ordered_times_finite(3)[OF finite] .
  have nonneg: "\<forall>u\<in>set ?xs. 0 \<le> u"
    using nonnegative ordered_times_finite(1)[OF finite] by auto
  have finite_S: "finite ?S" using finite by simp
  have coord_meas: "set_coordinates T \<in>
    measurable (gaussian_finite_law ?xs) (PiM T ?B)"
    using measurable_set_coordinates[OF finite]
    by (simp only: measurable_cong_sets[OF sets_gaussian_finite_law refl])
  have restrict_meas: "(\<lambda>w. restrict w ?S) \<in>
    measurable (PiM T ?B) (PiM ?S ?B)"
    by (rule measurable_restrict_subset) auto
  have del_meas: "?del \<in> measurable (gaussian_finite_law ?xs)
      (PiM {..<length ?ys} ?B)"
    using measurable_delete_coordinate[of ?j ?xs, OF j]
    by (simp only: deletion measurable_cong_sets[OF sets_gaussian_finite_law refl])
  have set_meas: "set_coordinates ?S \<in>
    measurable (PiM {..<length ?ys} ?B) (PiM ?S ?B)"
    by (rule measurable_set_coordinates[OF finite_S])
  have "distr (gaussian_set_law T) (PiM ?S ?B) (\<lambda>w. restrict w ?S) =
    distr (gaussian_finite_law ?xs) (PiM ?S ?B)
      ((\<lambda>w. restrict w ?S) \<circ> set_coordinates T)"
    unfolding gaussian_set_law_def
    by (rule distr_distr[OF restrict_meas coord_meas])
  also have "... = distr (gaussian_finite_law ?xs) (PiM ?S ?B)
    (set_coordinates ?S \<circ> ?del)"
    using set_coordinates_delete[OF finite t]
    by (intro distr_cong) (auto simp: comp_def)
  also have "... = distr (distr (gaussian_finite_law ?xs)
      (PiM {..<length ?ys} ?B) ?del) (PiM ?S ?B) (set_coordinates ?S)"
    by (rule distr_distr[OF set_meas del_meas, symmetric])
  also have "... = gaussian_set_law ?S"
    using gaussian_finite_law_delete_time_any[OF ordered nonneg j]
    by (simp only: deletion gaussian_set_law_def)
  finally show ?thesis .
qed

lemma gaussian_set_law_consistent:
  assumes subset: "J \<subseteq> H" and finite: "finite H"
    and nonnegative: "H \<subseteq> {0..}"
  shows "gaussian_set_law J =
    distr (gaussian_set_law H) (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J)"
proof -
  let ?B = "\<lambda>_. borel"
  have finite_J: "finite J" by (rule finite_subset[OF subset finite])
  have J_nonnegative: "J \<subseteq> {0..}" using subset nonnegative by auto
  have consistent: "distr (gaussian_set_law (J \<union> K)) (PiM J ?B)
      (\<lambda>w. restrict w J) = gaussian_set_law J"
    if finK: "finite K" and nonnegK: "K \<subseteq> {0..}" and disjK: "K \<inter> J = {}"
    for K
    using finK nonnegK disjK
  proof (induction K rule: finite_induct)
    case empty
    have space: "space (gaussian_set_law J) = space (PiM J ?B)"
      using sets_gaussian_set_law by (rule sets_eq_imp_space_eq)
    have identity: "restrict w J = w" if "w \<in> space (gaussian_set_law J)" for w
      using that by (auto simp: space space_PiM PiE_iff extensional_def
        restrict_def fun_eq_iff)
    have "distr (gaussian_set_law J) (PiM J ?B) (\<lambda>w. restrict w J) =
      distr (gaussian_set_law J) (PiM J ?B) id"
      by (rule distr_cong) (use identity in auto)
    also have "... = gaussian_set_law J"
      by (simp add: id_def distr_id2 sets_gaussian_set_law)
    finally show ?case by (simp only: Un_empty_right)
  next
    case (insert t K)
    let ?M = "J \<union> K"
    let ?L = "J \<union> insert t K"
    have t: "t \<notin> ?M" using insert by auto
    have nonnegM: "?M \<subseteq> {0..}" using insert J_nonnegative by auto
    have nonnegL: "?L \<subseteq> {0..}" using insert J_nonnegative by auto
    have finiteL: "finite ?L" using insert finite_J by simp
    have del: "?L - {t} = ?M" using t by auto
    have one: "distr (gaussian_set_law ?L) (PiM ?M ?B)
      (\<lambda>w. restrict w ?M) = gaussian_set_law ?M"
      using gaussian_set_law_delete[OF finiteL nonnegL, of t]
      by (simp only: del) simp
    have IH: "distr (gaussian_set_law ?M) (PiM J ?B)
      (\<lambda>w. restrict w J) = gaussian_set_law J"
      by (rule insert.IH) (use insert in auto)
    have restrict_J: "(\<lambda>w. restrict w J) \<in>
      measurable (PiM ?M ?B) (PiM J ?B)"
      by (rule measurable_restrict_subset) auto
    have restrict_M_base: "(\<lambda>w. restrict w ?M) \<in>
      measurable (PiM ?L ?B) (PiM ?M ?B)"
      by (rule measurable_restrict_subset) auto
    have restrict_M: "(\<lambda>w. restrict w ?M) \<in>
      measurable (gaussian_set_law ?L) (PiM ?M ?B)"
      using restrict_M_base
      by (simp only: measurable_cong_sets[OF sets_gaussian_set_law refl])
    have "distr (gaussian_set_law ?L) (PiM J ?B) (\<lambda>w. restrict w J) =
      distr (gaussian_set_law ?L) (PiM J ?B)
        ((\<lambda>w. restrict w J) \<circ> (\<lambda>w. restrict w ?M))"
      by (intro distr_cong) (auto simp: comp_def restrict_def fun_eq_iff)
    also have "... = distr (distr (gaussian_set_law ?L) (PiM ?M ?B)
        (\<lambda>w. restrict w ?M)) (PiM J ?B) (\<lambda>w. restrict w J)"
      by (rule distr_distr[OF restrict_J restrict_M, symmetric])
    also have "... = gaussian_set_law J" using one IH by simp
    finally show ?case .
  qed
  have diff: "finite (H - J)" using finite by simp
  have H_eq: "H = J \<union> (H - J)" using subset by auto
  have law: "distr (gaussian_set_law (J \<union> (H - J))) (PiM J ?B)
      (\<lambda>w. restrict w J) = gaussian_set_law J"
    by (rule consistent[OF diff]) (use nonnegative in auto)
  show ?thesis using law H_eq by metis
qed

interpretation gaussian: projective_family "{0..} :: real set"
  gaussian_set_law "\<lambda>_. borel :: real measure"
proof (intro projective_family.intro)
  fix J H :: "real set"
  assume "J \<subseteq> H" "finite H" "H \<subseteq> {0..}"
  then show "gaussian_set_law J =
    distr (gaussian_set_law H) (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J)"
    by (rule gaussian_set_law_consistent)
next
  fix J :: "real set"
  assume "finite J" "J \<subseteq> {0..}"
  show "prob_space (gaussian_set_law J)"
    by (rule prob_space_gaussian_set_law[OF \<open>finite J\<close>])
qed

interpretation gaussian_limit: polish_projective "{0..} :: real set" gaussian_set_law
  by (rule polish_projective.intro[OF gaussian.projective_family_axioms])

definition gaussian_path_law :: "(real \<Rightarrow> real) measure" where
  "gaussian_path_law =
    projective_family.lim ({0..} :: real set) gaussian_set_law (\<lambda>_. borel)"

lemma prob_space_gaussian_path_law: "prob_space gaussian_path_law"
  unfolding gaussian_path_law_def
  by (rule gaussian_limit.P.prob_space_axioms)

lemma sets_gaussian_path_law:
  "sets gaussian_path_law = sets (PiM {0..} (\<lambda>_. borel :: real measure))"
  by (simp only: gaussian_path_law_def gaussian.sets_lim)

lemma gaussian_limit_marginal:
  assumes finite: "finite J" and subset: "J \<subseteq> {0..}"
  shows "distr gaussian_path_law (PiM J (\<lambda>_. borel))
      (\<lambda>w. restrict w J) = gaussian_set_law J"
proof (rule measure_eqI)
  show "sets (distr gaussian_path_law (PiM J (\<lambda>_. borel))
      (\<lambda>w. restrict w J)) = sets (gaussian_set_law J)"
    by (simp add: sets_gaussian_set_law)
next
  fix A assume A: "A \<in> sets (distr gaussian_path_law
    (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J))"
  have A': "A \<in> sets (PiM J (\<lambda>_. borel))" using A by simp
  have measurable: "(\<lambda>w. restrict w J) \<in>
      measurable gaussian_path_law (PiM J (\<lambda>_. borel))"
    using measurable_restrict_subset[OF subset, of "\<lambda>_. borel"]
    by (simp only: gaussian_path_law_def
      measurable_cong_sets[OF gaussian.sets_lim refl])
  have emb_eq: "prod_emb ({0..} :: real set) (\<lambda>_. borel :: real measure) J A =
    (\<lambda>w. restrict w J) -` A \<inter> space gaussian_path_law"
    by (simp add: prod_emb_def gaussian_path_law_def space_PiM)
  have "emeasure (distr gaussian_path_law (PiM J (\<lambda>_. borel))
      (\<lambda>w. restrict w J)) A =
    emeasure gaussian_path_law ((\<lambda>w. restrict w J) -` A \<inter> space gaussian_path_law)"
    by (rule emeasure_distr[OF measurable A'])
  also have "... = emeasure gaussian_path_law
    (prod_emb {0..} (\<lambda>_. borel) J A)"
    using emb_eq by simp
  also have "... = emeasure (gaussian_set_law J) A"
    using gaussian_limit.emeasure_lim_emb[OF subset finite A']
    by (simp only: gaussian_path_law_def)
  finally show "emeasure (distr gaussian_path_law (PiM J (\<lambda>_. borel))
      (\<lambda>w. restrict w J)) A = emeasure (gaussian_set_law J) A" .
qed

interpretation gaussian_path: prob_space gaussian_path_law
  by (rule prob_space_gaussian_path_law)

lemma gaussian_path_coordinate_measurable:
  assumes "t \<in> {0..}"
  shows "(\<lambda>w :: real \<Rightarrow> real. w t) \<in> borel_measurable gaussian_path_law"
  using measurable_component_singleton[of t "{0..}" "\<lambda>_. borel :: real measure"]
    assms
  by (simp only: measurable_cong_sets[OF sets_gaussian_path_law refl])

lemma gaussian_path_coordinates_measurable:
  "\<forall>t\<in>{0..}. (\<lambda>w :: real \<Rightarrow> real. w t) \<in> borel_measurable gaussian_path_law"
  using gaussian_path_coordinate_measurable by auto

definition gaussian_process :: "(real, real \<Rightarrow> real, real) stochastic_process" where
  "gaussian_process = prob_space.process_of gaussian_path_law borel {0..}
    (\<lambda>t w. w t) 0"

lemma gaussian_process_index: "proc_index gaussian_process = {0..}"
  by (simp add: gaussian_process_def)

lemma gaussian_process_source: "proc_source gaussian_process = gaussian_path_law"
  using gaussian_path_coordinates_measurable
  by (simp add: gaussian_process_def)

lemma gaussian_process_target: "proc_target gaussian_process = borel"
  using gaussian_path_coordinates_measurable
  by (simp add: gaussian_process_def)

lemma gaussian_process_coordinate:
  assumes "t \<in> {0..}"
  shows "process gaussian_process t = (\<lambda>w. w t)"
  using gaussian_path_coordinates_measurable assms
  by (simp add: gaussian_process_def gaussian_path.process_of_apply)

lemma gaussian_process_joint_law:
  assumes finite: "finite J" and subset: "J \<subseteq> {0..}"
  shows "distr (proc_source gaussian_process)
      (PiM J (\<lambda>_. proc_target gaussian_process))
      (\<lambda>w. \<lambda>t\<in>J. process gaussian_process t w) = gaussian_set_law J"
proof -
  have equal: "(\<lambda>w. \<lambda>t\<in>J. process gaussian_process t w) =
    (\<lambda>w. restrict w J)"
    using subset by (auto simp: fun_eq_iff restrict_def gaussian_process_coordinate)
  show ?thesis using gaussian_limit_marginal[OF finite subset]
    by (simp only: gaussian_process_source gaussian_process_target equal)
qed

lemma gaussian_set_law_zero_component:
  "distr (gaussian_set_law {0}) borel (\<lambda>w. w 0) = return borel 0"
proof -
  have ordered: "ordered_times {0} = [0]"
    by (simp add: ordered_times_def)
  have index: "time_index {0} 0 = 0"
    using time_index_unique(1)[of "{0}" 0] by (simp add: ordered)
  have coord: "(\<lambda>w :: real \<Rightarrow> real. w 0) \<in>
    borel_measurable (PiM {0} (\<lambda>_. borel))"
    by (rule measurable_component_singleton) simp
  have base: "set_coordinates {0} \<in>
    measurable (PiM {..<length (ordered_times {0})} (\<lambda>_. borel))
      (PiM {0} (\<lambda>_. borel))"
    by (rule measurable_set_coordinates) simp
  have map: "set_coordinates {0} \<in>
    measurable (gaussian_finite_law [0]) (PiM {0} (\<lambda>_. borel))"
    using base
    by (simp only: ordered measurable_cong_sets[OF sets_gaussian_finite_law refl])
  have comp: "(\<lambda>w. w 0) \<circ> set_coordinates {0} = (\<lambda>w. w 0)"
    using index by (auto simp: fun_eq_iff set_coordinates_def)
  have "distr (gaussian_set_law {0}) borel (\<lambda>w. w 0) =
    distr (gaussian_finite_law [0]) borel ((\<lambda>w. w 0) \<circ> set_coordinates {0})"
    unfolding gaussian_set_law_def
    using distr_distr[OF coord map] by (simp only: ordered)
  also have "... = return borel 0"
  proof -
    have initial: "distr (gaussian_finite_law [0]) borel (\<lambda>w. w 0) =
      centered_normal 0"
      using gaussian_finite_law_initial[of "[0]"] by simp
    show ?thesis using initial by (simp only: comp centered_normal_zero)
  qed
  finally show ?thesis .
qed

lemma gaussian_process_starts_at_zero:
  "AE w in proc_source gaussian_process. process gaussian_process 0 w = 0"
proof -
  have coord: "(\<lambda>w :: real \<Rightarrow> real. w 0) \<in>
    borel_measurable (PiM {0} (\<lambda>_. borel))"
    by (rule measurable_component_singleton) simp
  have subset_zero: "({0} :: real set) \<subseteq> {0..}" by simp
  have restrict_base: "(\<lambda>(w :: real \<Rightarrow> real). restrict w {0}) \<in>
    measurable (PiM ({0..} :: real set) (\<lambda>_. borel :: real measure))
      (PiM {0} (\<lambda>_. borel))"
    by (rule measurable_restrict_subset[OF subset_zero])
  have restrict: "(\<lambda>w. restrict w {0}) \<in>
    measurable gaussian_path_law (PiM {0} (\<lambda>_. borel))"
    using restrict_base
    by (simp only: measurable_cong_sets[OF sets_gaussian_path_law refl])
  have comp: "(\<lambda>w. w 0) \<circ> (\<lambda>w. restrict w {0}) = (\<lambda>w. w 0)"
    by (simp add: fun_eq_iff restrict_def)
  have law: "distr gaussian_path_law borel (\<lambda>w. w 0) = return borel 0"
    using distr_distr[OF coord restrict] gaussian_limit_marginal[of "{0}"]
      gaussian_set_law_zero_component
    by (simp only: comp) simp
  have ae_zero: "AE x in return borel (0::real). x = 0"
    by (subst AE_return) (auto simp: Measurable.pred_def)
  have measurable_zero: "(\<lambda>w :: real \<Rightarrow> real. w 0) \<in>
    borel_measurable gaussian_path_law"
    by (rule gaussian_path_coordinate_measurable) simp
  have ae_law: "AE x in distr gaussian_path_law borel (\<lambda>w. w 0). x = 0"
    using ae_zero by (simp only: law)
  have ae: "AE w in gaussian_path_law. w 0 = 0"
    by (rule AE_distrD[OF measurable_zero ae_law])
  have proc0: "process gaussian_process 0 = (\<lambda>w. w 0)"
    by (rule gaussian_process_coordinate) simp
  show ?thesis using ae
    by (simp only: gaussian_process_source proc0)
qed

text \<open>The process starts at zero almost surely. Next: transfer the
  normal law and joint independence of its increments, then prove the
  fourth-moment bound for Kolmogorov-Chentsov.\<close>

end
