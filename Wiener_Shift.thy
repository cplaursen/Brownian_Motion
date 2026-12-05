theory Wiener_Shift
  imports Brownian_Motion
begin

section \<open>The canonical Wiener space and its shift\<close>

text \<open>Every Brownian motion with Borel target has the Gaussian finite-dimensional
  laws. Hence its law on path space is unique, and the increments after a fixed
  time again form a Brownian motion with the same law.\<close>

subsection \<open>Finite-dimensional laws of an arbitrary Brownian motion\<close>

context brownian_motion
begin

lemma ordered_list_joint_law:
  assumes target: "sets (proc_target W) = sets borel"
    and sorted: "sorted ts" and distinct: "distinct ts"
    and nonneg: "\<forall>t\<in>set ts. 0 \<le> t" and ne: "ts \<noteq> []"
  shows "distr (proc_source W) (PiM {..<length ts} (\<lambda>_. borel))
    (\<lambda>w. \<lambda>i\<in>{..<length ts}. process W (ts ! i) w) = gaussian_finite_law ts"
proof -
  let ?M = "proc_source W"
  let ?X = "process W"
  let ?n = "length ts"
  let ?l = "0 # ts"
  let ?B = "\<lambda>_. borel :: real measure"
  let ?D = "\<lambda>k w. ?X (?l ! k) w - ?X (?l ! (k - 1)) w"
  let ?E = "\<lambda>i w. ?D (Suc i) w"
  have P: "prob_space ?M" by (rule proc_source.prob_space_axioms)
  have Xm[measurable]: "?X t \<in> borel_measurable ?M" for t
    using stochastic_process_measurable[of W t] by (simp only: measurable_cong_sets[OF refl target])
  have Dm[measurable]: "?D k \<in> borel_measurable ?M" for k by measurable
  have grid: "set ?l \<subseteq> proc_index W \<and> sorted ?l \<and> 2 \<le> length ?l"
    using nonneg sorted ne by (auto simp: index Suc_le_eq)
  have ind: "prob_space.indep_vars ?M ?B ?D {1..<Suc ?n}"
    using indep_incrementsE[OF indep_increments grid]
    unfolding prob_space.indep_vars_def2[OF P] by (simp add: measurable_cong_sets[OF refl target] target)
  have law_D: "distr ?M (PiM {1..<Suc ?n} ?B) (\<lambda>w. \<lambda>k\<in>{1..<Suc ?n}. ?D k w) =
      PiM {1..<Suc ?n} (\<lambda>k. distr ?M borel (?D k))"
    using ind ne by (subst (asm) prob_space.indep_vars_iff_distr_eq_PiM[OF P]) simp_all
  have var: "distr ?M borel (?D (Suc i)) = centered_normal (increment_variance ts i)"
    if i: "i < ?n" for i
  proof -
    have le: "?l ! i \<le> ?l ! Suc i" "0 \<le> ?l ! i"
      using sorted nonneg i by (auto simp: nth_Cons' sorted_iff_nth_mono)
    show ?thesis using normal_increments[OF le(2) le(1)] i
      by (cases i) (auto simp: increment_variance_def nth_Cons')
  qed
  have reindex: "(\<lambda>w. \<lambda>i\<in>{..<?n}. ?E i w) = (\<lambda>x. \<lambda>i\<in>{..<?n}. x (Suc i)) \<circ> (\<lambda>w. \<lambda>k\<in>{1..<Suc ?n}. ?D k w)"
    by (auto simp: fun_eq_iff)
  have rm: "(\<lambda>x. \<lambda>i\<in>{..<?n}. x (Suc i)) \<in> PiM {1..<Suc ?n} ?B \<rightarrow>\<^sub>M PiM {..<?n} ?B"
    by (rule measurable_PiM_single') (auto simp: space_PiM PiE_iff split: if_splits)
  have Dtm: "(\<lambda>w. \<lambda>k\<in>{1..<Suc ?n}. ?D k w) \<in> ?M \<rightarrow>\<^sub>M PiM {1..<Suc ?n} ?B"
    by (rule measurable_PiM_single') (auto split: if_splits)
  have Em: "(\<lambda>w. \<lambda>i\<in>{..<?n}. ?E i w) \<in> ?M \<rightarrow>\<^sub>M PiM {..<?n} ?B"
    by (rule measurable_PiM_single') (auto split: if_splits)
  have law_E: "distr ?M (PiM {..<?n} ?B) (\<lambda>w. \<lambda>i\<in>{..<?n}. ?E i w) = increment_law ts"
  proof -
    have "distr ?M (PiM {..<?n} ?B) (\<lambda>w. \<lambda>i\<in>{..<?n}. ?E i w) =
        distr (PiM {1..<Suc ?n} (\<lambda>k. distr ?M borel (?D k))) (PiM {..<?n} ?B) (\<lambda>x. \<lambda>i\<in>{..<?n}. x (Suc i))"
      unfolding reindex law_D[symmetric] by (rule distr_distr[OF rm Dtm, symmetric])
    also have "\<dots> = distr (PiM {1..<Suc ?n} (\<lambda>k. distr ?M borel (?D k)))
        (PiM {..<?n} (\<lambda>i. distr ?M borel (?D (Suc i)))) (\<lambda>x. \<lambda>i\<in>{..<?n}. x (Suc i))"
      by (rule distr_cong) (auto intro!: sets_PiM_cong)
    also have "\<dots> = PiM {..<?n} (\<lambda>i. distr ?M borel (?D (Suc i)))"
      by (rule distr_PiM_reindex) (auto intro: prob_space.prob_space_distr[OF P])
    also have "\<dots> = increment_law ts"
      unfolding increment_law_def by (rule PiM_cong) (use var in simp_all)
    finally show ?thesis .
  qed
  have psm: "partial_sums ?n \<in> PiM {..<?n} ?B \<rightarrow>\<^sub>M PiM {..<?n} ?B"
    using measurable_partial_sums[of ts] by (simp only: measurable_cong_sets[OF sets_increment_law refl])
  have ae: "AE w in ?M. (\<lambda>i\<in>{..<?n}. ?X (ts ! i) w) = partial_sums ?n (\<lambda>i\<in>{..<?n}. ?E i w)"
    using init_0
  proof eventually_elim
    case (elim w)
    have "(\<Sum>j\<le>i. ?E j w) = ?X (ts ! i) w" if "i < ?n" for i
    proof -
      have "(\<Sum>j\<le>i. ?E j w) = (\<Sum>k = Suc 0..Suc i. ?D k w)"
        by (subst sum.atLeast_Suc_atMost_Suc_shift) (simp add: atMost_atLeast0)
      also have "\<dots> = ?X (?l ! Suc i) w - ?X (?l ! 0) w"
        by (rule sum_telescope''[of 0 "Suc i" "\<lambda>k. ?X (?l ! k) w"]) simp
      finally show ?thesis using elim by simp
    qed
    then show ?case by (auto simp: fun_eq_iff partial_sums_def)
  qed
  have "distr ?M (PiM {..<?n} ?B) (\<lambda>w. \<lambda>i\<in>{..<?n}. ?X (ts ! i) w) =
      distr ?M (PiM {..<?n} ?B) (partial_sums ?n \<circ> (\<lambda>w. \<lambda>i\<in>{..<?n}. ?E i w))"
  proof (rule distr_cong_AE[OF refl refl])
    show "AE w in ?M. (\<lambda>i\<in>{..<?n}. ?X (ts ! i) w) = (partial_sums ?n \<circ> (\<lambda>w. \<lambda>i\<in>{..<?n}. ?E i w)) w"
      using ae by simp
    show "(\<lambda>w. \<lambda>i\<in>{..<?n}. ?X (ts ! i) w) \<in> ?M \<rightarrow>\<^sub>M PiM {..<?n} ?B"
      by (rule measurable_PiM_single') (auto split: if_splits)
    show "partial_sums ?n \<circ> (\<lambda>w. \<lambda>i\<in>{..<?n}. ?E i w) \<in> ?M \<rightarrow>\<^sub>M PiM {..<?n} ?B"
      by (rule measurable_comp[OF Em psm])
  qed
  also have "\<dots> = distr (increment_law ts) (PiM {..<?n} ?B) (partial_sums ?n)"
    by (simp only: distr_distr[OF psm Em, symmetric] law_E)
  also have "\<dots> = gaussian_finite_law ts" by (simp add: gaussian_finite_law_def)
  finally show ?thesis .
qed

lemma joint_law:
  assumes target: "sets (proc_target W) = sets borel"
    and finite: "finite T" and subset: "T \<subseteq> {0..}"
  shows "distr (proc_source W) (PiM T (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>T. process W t w) = gaussian_set_law T"
proof (cases "T = {}")
  case True
  have P: "prob_space (distr (proc_source W) (PiM T (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>T. process W t w))"
    by (rule prob_space.prob_space_distr[OF proc_source.prob_space_axioms], rule measurable_PiM_single')
      (auto simp: True)
  have Q: "prob_space (gaussian_set_law T)" by (rule prob_space_gaussian_set_law[OF finite])
  show ?thesis
  proof (rule measure_eqI)
    show "sets (distr (proc_source W) (PiM T (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>T. process W t w)) = sets (gaussian_set_law T)"
      by (simp add: sets_gaussian_set_law)
    fix A assume "A \<in> sets (distr (proc_source W) (PiM T (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>T. process W t w))"
    then have "A = {} \<or> A = {\<lambda>k. undefined}" by (simp add: True sets_PiM_empty)
    moreover have "space (distr (proc_source W) (PiM T (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>T. process W t w)) = {\<lambda>k. undefined}"
      "space (gaussian_set_law T) = {\<lambda>k. undefined}"
      using sets_eq_imp_space_eq[OF sets_gaussian_set_law[of T]] by (simp_all add: True space_PiM_empty)
    ultimately show "emeasure (distr (proc_source W) (PiM T (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>T. process W t w)) A =
        emeasure (gaussian_set_law T) A"
      using prob_space.emeasure_space_1[OF P] prob_space.emeasure_space_1[OF Q] by auto
  qed
next
  case False
  let ?ts = "ordered_times T"
  let ?I = "{..<length ?ts}"
  let ?F = "\<lambda>w. \<lambda>i\<in>?I. process W (?ts ! i) w"
  let ?H = "\<lambda>w. \<lambda>t\<in>T. process W t w"
  have sorted: "sorted ?ts" and distinct: "distinct ?ts" and times: "set ?ts = T"
    using ordered_times_finite[OF finite] by auto
  have nonnegative: "\<forall>t\<in>set ?ts. 0 \<le> t" using times subset by auto
  have ne: "?ts \<noteq> []" using times False by auto
  have Xm: "process W t \<in> borel_measurable (proc_source W)" for t
    using stochastic_process_measurable[of W t] by (simp only: measurable_cong_sets[OF refl target])
  have F_meas: "?F \<in> proc_source W \<rightarrow>\<^sub>M PiM ?I (\<lambda>_. borel)"
    by (rule measurable_PiM_single') (auto simp: Xm split: if_splits)
  have set_meas: "set_coordinates T \<in> PiM ?I (\<lambda>_. borel) \<rightarrow>\<^sub>M PiM T (\<lambda>_. borel)"
    by (rule measurable_set_coordinates[OF finite])
  have mapping: "?H = set_coordinates T \<circ> ?F"
    using time_index_unique[OF finite] by (auto simp: fun_eq_iff set_coordinates_def)
  have "distr (proc_source W) (PiM T (\<lambda>_. borel)) ?H =
      distr (distr (proc_source W) (PiM ?I (\<lambda>_. borel)) ?F) (PiM T (\<lambda>_. borel)) (set_coordinates T)"
    by (simp only: mapping distr_distr[OF set_meas F_meas, symmetric])
  also have "\<dots> = gaussian_set_law T"
    using ordered_list_joint_law[OF target sorted distinct nonnegative ne]
    by (simp only: gaussian_set_law_def)
  finally show ?thesis .
qed

text \<open>The increments after a fixed time form a Brownian motion.\<close>

definition shifted :: "real \<Rightarrow> (real, 'a, real) stochastic_process" where
  "shifted s = prob_space.process_of (proc_source W) borel {0..}
     (\<lambda>t w. process W (s + t) w - process W s w) 0"

lemma
  assumes target: "sets (proc_target W) = sets borel"
  shows shifted_source: "proc_source (shifted s) = proc_source W"
    and shifted_target: "proc_target (shifted s) = borel"
    and shifted_process: "0 \<le> t \<Longrightarrow> process (shifted s) t = (\<lambda>w. process W (s + t) w - process W s w)"
proof -
  have Xm: "process W t \<in> borel_measurable (proc_source W)" for t
    using stochastic_process_measurable[of W t] by (simp only: measurable_cong_sets[OF refl target])
  have m: "\<forall>t\<in>{0..}. (\<lambda>w. process W (s + t) w - process W s w) \<in> proc_source W \<rightarrow>\<^sub>M borel"
    using Xm by (auto intro!: borel_measurable_diff)
  show "proc_source (shifted s) = proc_source W" "proc_target (shifted s) = borel"
    unfolding shifted_def
    by (simp_all add: prob_space.source_process_of[OF proc_source.prob_space_axioms m]
        prob_space.target_process_of[OF proc_source.prob_space_axioms m])
  show "process (shifted s) t = (\<lambda>w. process W (s + t) w - process W s w)" if "0 \<le> t"
    unfolding shifted_def using that
    by (simp add: prob_space.process_process_of[OF proc_source.prob_space_axioms m])
qed

theorem shifted_brownian_motion:
  assumes target: "sets (proc_target W) = sets borel" and s: "0 \<le> s"
  shows "brownian_motion (shifted s)"
proof (intro brownian_motion.intro)
  note src = shifted_source[OF target] and tgt = shifted_target[OF target]
    and pr = shifted_process[OF target]
  show "proc_index (shifted s) = {0..}" by (simp add: shifted_def)
  show "AE w in proc_source (shifted s). process (shifted s) 0 w = 0"
    by (simp add: pr)
  show "indep_increments (shifted s)"
  proof (rule indep_incrementsI)
    fix l :: "real list"
    assume l: "set l \<subseteq> proc_index (shifted s)" "sorted l" "2 \<le> length l"
    let ?l = "map (\<lambda>t. s + t) l"
    have l0: "set l \<subseteq> {0..}" using l(1) by (simp add: shifted_def)
    have grid: "set ?l \<subseteq> proc_index W \<and> sorted ?l \<and> 2 \<le> length ?l"
      using l l0 s by (auto simp: index sorted_map elim: sorted_wrt_mono_rel[rotated])
    have nth0: "0 \<le> l ! k" if "k < length l" for k using l0 nth_mem[OF that] by auto
    have ind: "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
        (\<lambda>k v. process W (?l ! k) v - process W (?l ! (k - 1)) v) {1..<length l}"
      using indep_incrementsE[OF indep_increments grid]
      unfolding prob_space.indep_vars_def2[OF proc_source.prob_space_axioms]
      by (simp add: measurable_cong_sets[OF refl target] target)
    show "prob_space.indep_vars (proc_source (shifted s)) (\<lambda>_. proc_target (shifted s))
        (\<lambda>k v. process (shifted s) (l ! k) v - process (shifted s) (l ! (k - 1)) v) {1..<length l}"
      unfolding src tgt
      by (rule prob_space.indep_vars_cong[OF proc_source.prob_space_axioms, THEN iffD2, OF refl _ refl ind])
        (auto simp: pr nth0)
  qed
  show "distr (proc_source (shifted s)) borel (\<lambda>w. process (shifted s) t w - process (shifted s) u w) =
      centered_normal (t - u)" if "0 \<le> u" "u \<le> t" for u t
    using normal_increments[of "s + u" "s + t"] that s by (simp add: src pr)
  show "AE w in proc_source (shifted s). continuous_on {0..} (\<lambda>t. process (shifted s) t w)"
    unfolding src using AE_continuous
  proof eventually_elim
    case (elim w)
    have "continuous_on {0..} (\<lambda>t. process W (s + t) w)"
      by (rule continuous_on_compose2[OF elim, of "{0..}" "\<lambda>t. s + t"]) (use s in \<open>auto intro!: continuous_intros\<close>)
    then have "continuous_on {0..} (\<lambda>t. process W (s + t) w - process W s w)"
      by (intro continuous_on_diff continuous_on_const)
    then show ?case by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: pr)
  qed
qed

lemma shifted_joint_law:
  assumes target: "sets (proc_target W) = sets borel" and s: "0 \<le> s"
    and finite: "finite T" and subset: "T \<subseteq> {0..}"
  shows "distr (proc_source W) (PiM T (\<lambda>_. borel))
    (\<lambda>w. \<lambda>t\<in>T. process W (s + t) w - process W s w) = gaussian_set_law T"
proof -
  interpret S: brownian_motion "shifted s" by (rule shifted_brownian_motion[OF target s])
  have "distr (proc_source (shifted s)) (PiM T (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>T. process (shifted s) t w) =
      gaussian_set_law T"
    by (rule S.joint_law[OF _ finite subset]) (simp add: shifted_target[OF target])
  moreover have "(\<lambda>w. \<lambda>t\<in>T. process (shifted s) t w) = (\<lambda>w. \<lambda>t\<in>T. process W (s + t) w - process W s w)"
    using subset by (auto simp: fun_eq_iff shifted_process[OF target])
  ultimately show ?thesis by (simp add: shifted_source[OF target])
qed

end

subsection \<open>Independence under an image measure\<close>

lemma indep_vars_distr_iff:
  assumes P: "prob_space M" and f: "f \<in> M \<rightarrow>\<^sub>M N"
    and X: "\<And>i. i \<in> I \<Longrightarrow> X i \<in> N \<rightarrow>\<^sub>M M' i" and I: "I \<noteq> {}"
  shows "prob_space.indep_vars (distr M N f) M' X I \<longleftrightarrow> prob_space.indep_vars M M' (\<lambda>i x. X i (f x)) I"
proof -
  have Q: "prob_space (distr M N f)" by (rule prob_space.prob_space_distr[OF P f])
  have T: "(\<lambda>x. \<lambda>i\<in>I. X i x) \<in> N \<rightarrow>\<^sub>M PiM I M'" by (rule measurable_restrict) (use X in auto)
  have Xf: "(\<lambda>x. X i (f x)) \<in> M \<rightarrow>\<^sub>M M' i" if "i \<in> I" for i
    using measurable_comp[OF f X[OF that]] by (simp add: comp_def)
  have tup: "distr (distr M N f) (PiM I M') (\<lambda>x. \<lambda>i\<in>I. X i x) = distr M (PiM I M') (\<lambda>x. \<lambda>i\<in>I. X i (f x))"
    using distr_distr[OF T f] by (simp add: comp_def)
  have mar: "PiM I (\<lambda>i. distr (distr M N f) (M' i) (X i)) = PiM I (\<lambda>i. distr M (M' i) (\<lambda>x. X i (f x)))"
    by (rule PiM_cong[OF refl]) (simp add: distr_distr[OF X f] comp_def)
  have X': "X i \<in> distr M N f \<rightarrow>\<^sub>M M' i" if "i \<in> I" for i using X[OF that] by simp
  show ?thesis
    using prob_space.indep_vars_iff_distr_eq_PiM'[OF Q I X'] prob_space.indep_vars_iff_distr_eq_PiM'[OF P I Xf]
    by (simp only: tup mar)
qed

subsection \<open>Continuous paths\<close>

text \<open>The path space: continuous functions on the nonnegative reals that start at
  zero, undefined at negative times, with the trace of the product sigma-algebra.\<close>

definition wiener_paths :: "(real \<Rightarrow> real) set" where
  "wiener_paths = {w \<in> extensional {0..}. continuous_on {0..} w \<and> w 0 = 0}"

definition wiener_space :: "(real \<Rightarrow> real) measure" where
  "wiener_space = restrict_space (PiM {0..} (\<lambda>_. borel)) wiener_paths"

lemma wiener_paths_subset: "wiener_paths \<subseteq> space (PiM {0..} (\<lambda>_. borel :: real measure))"
  by (auto simp: wiener_paths_def space_PiM PiE_def)

lemma space_wiener_space: "space wiener_space = wiener_paths"
  using wiener_paths_subset by (auto simp: wiener_space_def space_restrict_space)

lemma sets_wiener_space:
  "sets wiener_space = (\<lambda>A. wiener_paths \<inter> A) ` sets (PiM {0..} (\<lambda>_. borel))"
  using wiener_paths_subset
  by (auto simp: wiener_space_def sets_restrict_space Int_absorb2 Int_assoc)

lemma wiener_paths_undefined: "w \<in> wiener_paths \<Longrightarrow> t < 0 \<Longrightarrow> w t = undefined"
  by (auto simp: wiener_paths_def extensional_def)

lemma wiener_space_coordinate [measurable]: "(\<lambda>w. w t) \<in> borel_measurable wiener_space"
proof (cases "0 \<le> t")
  case True
  then show ?thesis unfolding wiener_space_def
    by (intro measurable_restrict_space1 measurable_component_singleton) simp
next
  case False
  then show ?thesis
    by (subst measurable_cong[where g="\<lambda>_. undefined"])
       (auto simp: space_wiener_space wiener_paths_undefined)
qed

lemma measurable_wiener_spaceI:
  assumes "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>x. f x t) \<in> borel_measurable N"
    and "\<And>x. x \<in> space N \<Longrightarrow> f x \<in> wiener_paths"
  shows "f \<in> N \<rightarrow>\<^sub>M wiener_space"
  unfolding wiener_space_def
proof (rule measurable_restrict_space2)
  show "f \<in> space N \<rightarrow> wiener_paths" using assms(2) by auto
  show "f \<in> N \<rightarrow>\<^sub>M PiM {0..} (\<lambda>_. borel)"
    by (rule measurable_PiM_single') (use assms wiener_paths_subset in \<open>auto simp: space_PiM\<close>)
qed

text \<open>Evaluation of a path at a measurable nonnegative time is measurable: approximate
  the time from below on dyadic grids and use continuity.\<close>

lemma measurable_wiener_eval:
  assumes w: "w \<in> M \<rightarrow>\<^sub>M wiener_space" and f: "f \<in> borel_measurable M"
    and f0: "\<And>x. x \<in> space M \<Longrightarrow> 0 \<le> f x"
  shows "(\<lambda>x. w x (f x)) \<in> borel_measurable M"
proof (rule borel_measurable_LIMSEQ_metric)
  define a where "a n x = real_of_int \<lfloor>2 ^ n * f x\<rfloor> / 2 ^ n" for n :: nat and x
  show "(\<lambda>x. w x (a n x)) \<in> borel_measurable M" for n
  proof -
    have fl: "(\<lambda>x. \<lfloor>2 ^ n * f x\<rfloor>) \<in> M \<rightarrow>\<^sub>M count_space UNIV"
      by (rule measurable_compose[OF _ measurable_real_floor]) (use f in measurable)
    have "(\<lambda>x. (\<lambda>k::int. \<lambda>x. w x (real_of_int k / 2 ^ n)) \<lfloor>2 ^ n * f x\<rfloor> x) \<in> borel_measurable M"
      by (rule measurable_compose_countable[OF _ fl]) (rule measurable_compose[OF w wiener_space_coordinate])
    then show ?thesis by (simp add: a_def)
  qed
  fix x assume x: "x \<in> space M"
  have wx: "w x \<in> wiener_paths" using measurable_space[OF w x] by (simp add: space_wiener_space)
  have lo: "f x - inverse (2 ^ n) \<le> a n x" and hi: "a n x \<le> f x" for n
  proof -
    have p: "(0::real) < 2 ^ n" by simp
    have l1: "2 ^ n * f x - 1 \<le> real_of_int \<lfloor>2 ^ n * f x\<rfloor>" and l2: "real_of_int \<lfloor>2 ^ n * f x\<rfloor> \<le> 2 ^ n * f x"
      by linarith+
    show "f x - inverse (2 ^ n) \<le> a n x"
      using divide_right_mono[OF l1, of "2 ^ n"] p by (simp add: a_def diff_divide_distrib inverse_eq_divide)
    show "a n x \<le> f x"
      using divide_right_mono[OF l2, of "2 ^ n"] p by (simp add: a_def)
  qed
  have lim: "(\<lambda>n. a n x) \<longlonglongrightarrow> f x"
  proof (rule tendsto_sandwich[OF _ _ _ tendsto_const])
    show "\<forall>\<^sub>F n in sequentially. f x - inverse (2 ^ n) \<le> a n x" using lo by simp
    show "\<forall>\<^sub>F n in sequentially. a n x \<le> f x" using hi by simp
    show "(\<lambda>n. f x - inverse (2 ^ n)) \<longlonglongrightarrow> f x"
      using tendsto_diff[OF tendsto_const LIMSEQ_inverse_realpow_zero[of "2::real"]] by simp
  qed
  have nn: "0 \<le> a n x" for n using f0[OF x] by (simp add: a_def)
  show "(\<lambda>n. w x (a n x)) \<longlonglongrightarrow> w x (f x)"
    by (rule continuous_on_tendsto_compose[OF _ lim]) (use wx f0[OF x] nn in \<open>auto simp: wiener_paths_def\<close>)
qed

subsection \<open>Wiener measure\<close>

definition wiener_path :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real" where
  "wiener_path w = (\<lambda>t\<in>{0..}. process brownian_process t w - process brownian_process 0 w)"

definition wiener :: "(real \<Rightarrow> real) measure" where
  "wiener = distr (proc_source brownian_process) wiener_space wiener_path"

lemma brownian_process_target: "sets (proc_target brownian_process) = sets borel"
  using compatible_target[OF modificationD(1)[OF brownian_process_modification]]
  by (simp add: gaussian_process_target)

lemma brownian_process_measurable [measurable]:
  "process brownian_process t \<in> borel_measurable (proc_source brownian_process)"
  using stochastic_process_measurable[of brownian_process t]
  by (simp only: measurable_cong_sets[OF refl brownian_process_target])

lemma wiener_path_paths: "wiener_path w \<in> wiener_paths"
proof -
  have "continuous_on {0..} (\<lambda>t. process brownian_process t w)"
    using brownian_process_local_holder local_holder_imp_continuous by blast
  then have "continuous_on {0..} (\<lambda>t. process brownian_process t w - process brownian_process 0 w)"
    by (intro continuous_on_diff continuous_on_const)
  then have "continuous_on {0..} (wiener_path w)"
    by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: wiener_path_def)
  then show ?thesis by (auto simp: wiener_paths_def wiener_path_def)
qed

lemma measurable_wiener_path: "wiener_path \<in> proc_source brownian_process \<rightarrow>\<^sub>M wiener_space"
  by (rule measurable_wiener_spaceI) (auto simp: wiener_path_paths, simp add: wiener_path_def)

lemma prob_space_wiener: "prob_space wiener"
  unfolding wiener_def
  by (rule prob_space.prob_space_distr[OF proc_source.prob_space_axioms measurable_wiener_path])

lemma sets_wiener [simp, measurable_cong]: "sets wiener = sets wiener_space"
  by (simp add: wiener_def)

lemma space_wiener: "space wiener = wiener_paths"
  by (simp add: wiener_def space_wiener_space)

text \<open>Measures on the path space are determined by their finite-dimensional laws.\<close>

lemma wiener_space_eqI:
  assumes sP: "sets P = sets wiener_space" and sQ: "sets Q = sets wiener_space"
    and fin: "finite_measure P"
    and fd: "\<And>J. finite J \<Longrightarrow> J \<subseteq> {0..} \<Longrightarrow>
      distr P (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J) = distr Q (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J)"
  shows "P = Q"
proof -
  let ?I = "{0..} :: real set"
  let ?B = "\<lambda>_. borel :: real measure"
  have spP: "space P = wiener_paths" and spQ: "space Q = wiener_paths"
    using sets_eq_imp_space_eq[OF sP] sets_eq_imp_space_eq[OF sQ] by (simp_all add: space_wiener_space)
  have idw: "(\<lambda>w. w) \<in> wiener_space \<rightarrow>\<^sub>M PiM ?I ?B"
    unfolding wiener_space_def by (rule measurable_restrict_space1) simp
  have idP: "(\<lambda>w. w) \<in> P \<rightarrow>\<^sub>M PiM ?I ?B" and idQ: "(\<lambda>w. w) \<in> Q \<rightarrow>\<^sub>M PiM ?I ?B"
    using idw by (simp_all only: measurable_cong_sets[OF sP refl] measurable_cong_sets[OF sQ refl])
  have eq: "distr P (PiM ?I ?B) (\<lambda>w. w) = distr Q (PiM ?I ?B) (\<lambda>w. w)"
  proof (rule measure_eqI_PiM_infinite)
    show "finite_measure (distr P (PiM ?I ?B) (\<lambda>w. w))"
      by (rule finite_measure.finite_measure_distr[OF fin idP])
    fix A J assume J: "finite J" "J \<subseteq> ?I" and A: "\<And>i. i \<in> J \<Longrightarrow> A i \<in> sets (?B i)"
    have r: "(\<lambda>w. restrict w J) \<in> wiener_space \<rightarrow>\<^sub>M PiM J ?B"
      by (rule measurable_compose[OF idw measurable_restrict_subset[OF J(2)]])
    have rP: "(\<lambda>w. restrict w J) \<in> P \<rightarrow>\<^sub>M PiM J ?B" and rQ: "(\<lambda>w. restrict w J) \<in> Q \<rightarrow>\<^sub>M PiM J ?B"
      using r by (simp_all only: measurable_cong_sets[OF sP refl] measurable_cong_sets[OF sQ refl])
    have ev: "PiE J A \<in> sets (PiM J ?B)" by (rule sets_PiM_I_finite[OF J(1)]) (use A in auto)
    have pre: "prod_emb ?I ?B J (PiE J A) \<inter> wiener_paths = (\<lambda>w. restrict w J) -` PiE J A \<inter> wiener_paths"
      using wiener_paths_subset by (auto simp: prod_emb_def space_PiM)
    have emb: "prod_emb ?I ?B J (PiE J A) \<in> sets (PiM ?I ?B)"
      by (rule sets_PiM_I[OF J(1) J(2)]) (use A in auto)
    have "emeasure (distr P (PiM ?I ?B) (\<lambda>w. w)) (prod_emb ?I ?B J (PiE J A)) =
        emeasure (distr P (PiM J ?B) (\<lambda>w. restrict w J)) (PiE J A)"
      using emeasure_distr[OF idP emb] emeasure_distr[OF rP ev] pre by (simp add: spP)
    also have "\<dots> = emeasure (distr Q (PiM J ?B) (\<lambda>w. restrict w J)) (PiE J A)" by (simp add: fd J)
    also have "\<dots> = emeasure (distr Q (PiM ?I ?B) (\<lambda>w. w)) (prod_emb ?I ?B J (PiE J A))"
      using emeasure_distr[OF idQ emb] emeasure_distr[OF rQ ev] pre by (simp add: spQ)
    finally show "emeasure (distr P (PiM ?I ?B) (\<lambda>w. w)) (prod_emb ?I ?B J (PiE J A)) =
        emeasure (distr Q (PiM ?I ?B) (\<lambda>w. w)) (prod_emb ?I ?B J (PiE J A))" .
  qed simp_all
  show ?thesis
  proof (rule measure_eqI)
    show "sets P = sets Q" using sP sQ by simp
    fix X assume "X \<in> sets P"
    then obtain A where A: "A \<in> sets (PiM ?I ?B)" and X: "X = wiener_paths \<inter> A"
      using sP sets_wiener_space by auto
    have "emeasure P X = emeasure (distr P (PiM ?I ?B) (\<lambda>w. w)) A"
      using emeasure_distr[OF idP A] X by (simp add: spP Int_commute vimage_def)
    also have "\<dots> = emeasure (distr Q (PiM ?I ?B) (\<lambda>w. w)) A" by (simp add: eq)
    also have "\<dots> = emeasure Q X"
      using emeasure_distr[OF idQ A] X by (simp add: spQ Int_commute vimage_def)
    finally show "emeasure P X = emeasure Q X" .
  qed
qed

lemma wiener_finite_law:
  assumes J: "finite J" "J \<subseteq> {0..}"
  shows "distr wiener (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J) = gaussian_set_law J"
proof -
  have r: "(\<lambda>w. restrict w J) \<in> wiener_space \<rightarrow>\<^sub>M PiM J (\<lambda>_. borel)"
    by (rule measurable_PiM_single') (auto simp: space_wiener_space wiener_paths_def extensional_def)
  have "distr wiener (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J) =
      distr (proc_source brownian_process) (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict (wiener_path w) J)"
    unfolding wiener_def using distr_distr[OF r measurable_wiener_path] by (simp add: comp_def)
  also have "\<dots> = distr (proc_source brownian_process) (PiM J (\<lambda>_. borel)) (\<lambda>w. \<lambda>t\<in>J. process brownian_process t w)"
  proof (rule distr_cong_AE[OF refl refl])
    show "AE w in proc_source brownian_process. restrict (wiener_path w) J = (\<lambda>t\<in>J. process brownian_process t w)"
      using brownian_process_starts_at_zero
      by eventually_elim (use J in \<open>auto simp: fun_eq_iff wiener_path_def\<close>)
  qed (auto intro!: measurable_PiM_single' simp: wiener_path_def split: if_splits)
  also have "\<dots> = gaussian_set_law J" by (rule brownian_process_joint_law[OF J])
  finally show ?thesis .
qed

subsection \<open>The coordinate process\<close>

definition wiener_process :: "(real, real \<Rightarrow> real, real) stochastic_process" where
  "wiener_process = prob_space.process_of wiener borel {0..} (\<lambda>t w. w t) 0"

lemma
  shows wiener_process_source: "proc_source wiener_process = wiener"
    and wiener_process_target: "proc_target wiener_process = borel"
    and wiener_process_index: "proc_index wiener_process = {0..}"
    and wiener_process_apply: "0 \<le> t \<Longrightarrow> process wiener_process t w = w t"
proof -
  have m: "\<forall>t\<in>{0..}. (\<lambda>w. w t) \<in> wiener \<rightarrow>\<^sub>M borel" by simp
  show "proc_source wiener_process = wiener" "proc_target wiener_process = borel"
    unfolding wiener_process_def
    by (simp_all add: prob_space.source_process_of[OF prob_space_wiener m]
        prob_space.target_process_of[OF prob_space_wiener m])
  show "proc_index wiener_process = {0..}"
    unfolding wiener_process_def by (simp add: prob_space.index_process_of[OF prob_space_wiener])
  show "process wiener_process t w = w t" if "0 \<le> t"
    unfolding wiener_process_def using that
    by (simp add: prob_space.process_process_of[OF prob_space_wiener m])
qed

theorem wiener_brownian_motion: "brownian_motion wiener_process"
proof (intro brownian_motion.intro)
  let ?B = "process brownian_process"
  show "proc_index wiener_process = {0..}" by (rule wiener_process_index)
  show "AE w in proc_source wiener_process. process wiener_process 0 w = 0"
    by (rule AE_I2) (simp add: wiener_process_source wiener_process_apply space_wiener wiener_paths_def)
  show "indep_increments wiener_process"
  proof (rule indep_incrementsI)
    fix l :: "real list"
    assume l: "set l \<subseteq> proc_index wiener_process" "sorted l" "2 \<le> length l"
    have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by (auto simp: wiener_process_index)
    have ne: "{1..<length l} \<noteq> {}" using l(3) by auto
    have ind: "prob_space.indep_vars (proc_source brownian_process) (\<lambda>_. borel)
        (\<lambda>k v. ?B (l ! k) v - ?B (l ! (k - 1)) v) {1..<length l}"
      using indep_incrementsE[OF brownian_process_indep_increments, of l] l
      unfolding prob_space.indep_vars_def2[OF proc_source.prob_space_axioms]
      by (simp add: measurable_cong_sets[OF refl brownian_process_target] brownian_process_target
          constructed_brownian_motion.index wiener_process_index)
    have "prob_space.indep_vars wiener (\<lambda>_. borel) (\<lambda>k v. v (l ! k) - v (l ! (k - 1))) {1..<length l}"
      unfolding wiener_def
    proof (subst indep_vars_distr_iff[OF proc_source.prob_space_axioms measurable_wiener_path _ ne])
      show "prob_space.indep_vars (proc_source brownian_process) (\<lambda>_. borel)
          (\<lambda>k x. wiener_path x (l ! k) - wiener_path x (l ! (k - 1))) {1..<length l}"
        by (rule prob_space.indep_vars_cong[OF proc_source.prob_space_axioms, THEN iffD2, OF refl _ refl ind])
          (auto simp: wiener_path_def l0)
    qed simp
    then show "prob_space.indep_vars (proc_source wiener_process) (\<lambda>_. proc_target wiener_process)
        (\<lambda>k v. process wiener_process (l ! k) v - process wiener_process (l ! (k - 1)) v) {1..<length l}"
      unfolding wiener_process_source wiener_process_target
      by (rule prob_space.indep_vars_cong[OF prob_space_wiener, THEN iffD2, OF refl _ refl, rotated])
        (auto simp: wiener_process_apply l0)
  qed
  show "distr (proc_source wiener_process) borel
      (\<lambda>w. process wiener_process t w - process wiener_process s w) = centered_normal (t - s)"
    if "0 \<le> s" "s \<le> t" for s t
  proof -
    have d: "(\<lambda>w. w t - w s) \<in> wiener_space \<rightarrow>\<^sub>M borel" by measurable
    have "distr wiener borel (\<lambda>w. w t - w s) = distr (proc_source brownian_process) borel (\<lambda>w. ?B t w - ?B s w)"
      unfolding wiener_def using distr_distr[OF d measurable_wiener_path] that
      by (simp add: comp_def wiener_path_def)
    also have "\<dots> = centered_normal (t - s)" by (rule brownian_process_increment_law[OF that])
    finally show ?thesis using that by (simp add: wiener_process_source wiener_process_apply cong: distr_cong)
  qed
  show "AE w in proc_source wiener_process. continuous_on {0..} (\<lambda>t. process wiener_process t w)"
  proof (rule AE_I2)
    fix w assume "w \<in> space (proc_source wiener_process)"
    then have "continuous_on {0..} w" by (simp add: wiener_process_source space_wiener wiener_paths_def)
    then show "continuous_on {0..} (\<lambda>t. process wiener_process t w)"
      by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: wiener_process_apply)
  qed
qed

interpretation wiener_bm: brownian_motion wiener_process by (rule wiener_brownian_motion)

subsection \<open>The shift\<close>

text \<open>The shift restarts the path at time @{term s}: on paths it is
  @{text "w(s + .) - w s"}. It keeps @{term "w 0"} and the values at negative times,
  so that it is a semigroup on every function, and negative times act as time zero.\<close>

definition wiener_shift :: "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real" where
  "wiener_shift s w = (\<lambda>t. if 0 \<le> t then w 0 + (w (max 0 s + t) - w (max 0 s)) else w t)"

lemma wiener_shift_0 [simp]: "wiener_shift 0 w = w"
  by (simp add: wiener_shift_def fun_eq_iff)

lemma wiener_shift_add:
  assumes "0 \<le> s" "0 \<le> t"
  shows "wiener_shift t (wiener_shift s w) = wiener_shift (s + t) w"
  using assms by (simp add: wiener_shift_def fun_eq_iff add.assoc max_def)

lemma wiener_shift_apply:
  "w \<in> wiener_paths \<Longrightarrow> 0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> wiener_shift s w t = w (s + t) - w s"
  by (simp add: wiener_shift_def wiener_paths_def)

lemma wiener_shift_paths:
  assumes w: "w \<in> wiener_paths"
  shows "wiener_shift s w \<in> wiener_paths"
proof -
  let ?s = "max 0 s"
  have c: "continuous_on {0..} w" and w0: "w 0 = 0" and e: "w \<in> extensional {0..}"
    using w by (auto simp: wiener_paths_def)
  have "continuous_on {0..} (\<lambda>t. w (?s + t))"
    by (rule continuous_on_compose2[OF c, of "{0..}" "\<lambda>t. ?s + t"]) (auto intro!: continuous_intros)
  then have "continuous_on {0..} (\<lambda>t. w 0 + (w (?s + t) - w ?s))"
    by (intro continuous_on_add continuous_on_diff continuous_on_const)
  then have "continuous_on {0..} (wiener_shift s w)"
    by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: wiener_shift_def)
  then show ?thesis using e w0 by (auto simp: wiener_paths_def wiener_shift_def extensional_def)
qed

lemma measurable_wiener_shift_joint:
  "(\<lambda>p. wiener_shift (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M wiener_space \<rightarrow>\<^sub>M wiener_space"
proof (rule measurable_wiener_spaceI)
  have snd: "snd \<in> (borel :: real measure) \<Otimes>\<^sub>M wiener_space \<rightarrow>\<^sub>M wiener_space" by simp
  fix t :: real assume t: "0 \<le> t"
  have e1: "(\<lambda>p. snd p (max 0 (fst p) + t)) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M wiener_space)"
    by (rule measurable_wiener_eval[OF snd]) (use t in auto)
  have e2: "(\<lambda>p. snd p (max 0 (fst p))) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M wiener_space)"
    by (rule measurable_wiener_eval[OF snd]) auto
  have e0: "(\<lambda>p. snd p 0) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M wiener_space)"
    by (rule measurable_compose[OF snd wiener_space_coordinate])
  show "(\<lambda>p. wiener_shift (fst p) (snd p) t) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M wiener_space)"
    using t e0 e1 e2 by (simp add: wiener_shift_def)
next
  fix p assume "p \<in> space ((borel :: real measure) \<Otimes>\<^sub>M wiener_space)"
  then show "wiener_shift (fst p) (snd p) \<in> wiener_paths"
    by (auto simp: space_pair_measure space_wiener_space intro: wiener_shift_paths)
qed

lemma measurable_wiener_shift [measurable]: "wiener_shift s \<in> wiener_space \<rightarrow>\<^sub>M wiener_space"
  using measurable_Pair_compose_split[OF measurable_wiener_shift_joint[unfolded split_beta'[symmetric]],
      of "\<lambda>_. s" wiener_space "\<lambda>w. w"]
  by simp

theorem wiener_shift_preserving:
  assumes s: "0 \<le> s"
  shows "distr wiener wiener_space (wiener_shift s) = wiener"
proof (rule wiener_space_eqI)
  show "finite_measure (distr wiener wiener_space (wiener_shift s))"
    by (rule prob_space.finite_measure[OF prob_space.prob_space_distr[OF prob_space_wiener]]) simp
  fix J :: "real set" assume J: "finite J" "J \<subseteq> {0..}"
  have r: "(\<lambda>w. restrict w J) \<in> wiener_space \<rightarrow>\<^sub>M PiM J (\<lambda>_. borel)"
    by (rule measurable_PiM_single') (auto simp: space_wiener_space wiener_paths_def extensional_def)
  have sh: "wiener_shift s \<in> wiener \<rightarrow>\<^sub>M wiener_space" by simp
  have "distr (distr wiener wiener_space (wiener_shift s)) (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J) =
      distr wiener (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict (wiener_shift s w) J)"
    using distr_distr[OF r sh] by (simp add: comp_def)
  also have "\<dots> = distr (proc_source wiener_process) (PiM J (\<lambda>_. borel))
      (\<lambda>w. \<lambda>t\<in>J. process wiener_process (s + t) w - process wiener_process s w)"
    unfolding wiener_process_source
    by (rule distr_cong) (use J s in \<open>auto simp: fun_eq_iff space_wiener wiener_shift_apply wiener_process_apply\<close>)
  also have "\<dots> = gaussian_set_law J"
    by (rule wiener_bm.shifted_joint_law[OF _ s J]) (simp add: wiener_process_target)
  also have "\<dots> = distr wiener (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J)"
    by (rule wiener_finite_law[OF J, symmetric])
  finally show "distr (distr wiener wiener_space (wiener_shift s)) (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J) =
      distr wiener (PiM J (\<lambda>_. borel)) (\<lambda>w. restrict w J)" .
qed simp_all

end
