theory Euclidean_Brownian_Motion
  imports Brownian_Motion
begin

section \<open>Brownian motion in finite-dimensional Euclidean space\<close>

text \<open>The construction uses one independent copy of the real Brownian motion for
  every coordinate.  The dimension type is finite but otherwise arbitrary.\<close>

definition euclidean_brownian_source ::
    "('d::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "euclidean_brownian_source = PiM UNIV (\<lambda>_. proc_source brownian_process)"

lemma prob_space_euclidean_brownian_source:
  "prob_space (euclidean_brownian_source :: ('d::finite \<Rightarrow> real \<Rightarrow> real) measure)"
  unfolding euclidean_brownian_source_def
  by (rule prob_space_PiM) (simp add: proc_source.prob_space_axioms)

interpretation euclidean_source: prob_space
  "euclidean_brownian_source :: ('d::finite \<Rightarrow> real \<Rightarrow> real) measure"
  by (rule prob_space_euclidean_brownian_source)

definition euclidean_brownian_path ::
    "real \<Rightarrow> ('d::finite \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real^'d" where
  "euclidean_brownian_path t w = (\<chi> i. process brownian_process t (w i))"

lemma euclidean_brownian_path_measurable [measurable]:
  "euclidean_brownian_path t \<in>
    borel_measurable (euclidean_brownian_source ::
      ('d::finite \<Rightarrow> real \<Rightarrow> real) measure)"
  unfolding euclidean_brownian_path_def euclidean_brownian_source_def
  by measurable

definition euclidean_brownian_process ::
    "(real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process" where
  "euclidean_brownian_process =
    euclidean_source.process_of borel {0..} euclidean_brownian_path 0"

lemma euclidean_brownian_process_index [simp]:
  "proc_index (euclidean_brownian_process ::
    (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) = {0..}"
  unfolding euclidean_brownian_process_def by simp

lemma euclidean_brownian_process_source [simp]:
  "proc_source (euclidean_brownian_process ::
    (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) =
    euclidean_brownian_source"
  unfolding euclidean_brownian_process_def
  by (rule euclidean_source.source_process_of) (auto simp: euclidean_brownian_path_measurable)

lemma euclidean_brownian_process_target [simp]:
  "proc_target (euclidean_brownian_process ::
    (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) = borel"
  unfolding euclidean_brownian_process_def
  by (rule euclidean_source.target_process_of) (auto simp: euclidean_brownian_path_measurable)

lemma euclidean_brownian_process_apply [simp]:
  assumes "0 \<le> t"
  shows "process (euclidean_brownian_process ::
      (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) t w =
    (\<chi> i. process brownian_process t (w i))"
  unfolding euclidean_brownian_process_def euclidean_brownian_path_def
  by (rule euclidean_source.process_of_apply) (use assms in
      \<open>auto simp: euclidean_brownian_path_measurable\<close>)

subsection \<open>Centred Euclidean normal distributions\<close>

definition euclidean_centered_normal ::
    "real \<Rightarrow> (real^'d::finite) measure" where
  "euclidean_centered_normal v =
    distr (PiM UNIV (\<lambda>_::'d. centered_normal v)) borel (\<lambda>x. \<chi> i. x i)"

lemma prob_space_euclidean_centered_normal:
  assumes "0 \<le> v"
  shows "prob_space (euclidean_centered_normal v :: (real^'d::finite) measure)"
  unfolding euclidean_centered_normal_def
  apply (rule prob_space.prob_space_distr)
   apply (rule prob_space_PiM)
   apply (simp add: prob_space_centered_normal)
  by measurable

lemma sets_euclidean_centered_normal [simp]:
  "sets (euclidean_centered_normal v :: (real^'d::finite) measure) = sets borel"
  unfolding euclidean_centered_normal_def by simp

lemma euclidean_centered_normal_coordinate:
  assumes "0 \<le> v"
  shows "distr (euclidean_centered_normal v :: (real^'d::finite) measure) borel
      (\<lambda>x. x $ i) = centered_normal v"
proof -
  let ?M = "PiM UNIV (\<lambda>_::'d. centered_normal v)"
  have ps: "prob_space ?M"
    by (rule prob_space_PiM) (simp add: prob_space_centered_normal)
  have comp: "distr ?M borel (\<lambda>x. x i) = centered_normal v"
    by (rule distr_PiM_component) (use assms in
        \<open>auto simp: prob_space_centered_normal\<close>)
  have "distr (euclidean_centered_normal v :: (real^'d) measure) borel (\<lambda>x. x $ i) =
      distr ?M borel ((\<lambda>x. x $ i) \<circ> (\<lambda>x. \<chi> i. x i))"
    unfolding euclidean_centered_normal_def
    by (rule distr_distr[symmetric]) (use ps in \<open>measurable\<close>)+
  also have "... = centered_normal v"
    using comp by (simp add: comp_def)
  finally show ?thesis .
qed

lemma euclidean_centered_normal_independent_coordinates:
  assumes "0 \<le> v"
  shows "prob_space.indep_vars (euclidean_centered_normal v ::
      (real^'d::finite) measure) (\<lambda>_. borel) (\<lambda>i x. x $ i) UNIV"
proof -
  let ?N = "PiM UNIV (\<lambda>_::'d. centered_normal v)"
  let ?V = "\<lambda>x. \<chi> i. x i :: real^'d"
  have psN: "prob_space ?N"
    by (rule prob_space_PiM) (simp add: prob_space_centered_normal)
  have psE: "prob_space (euclidean_centered_normal v :: (real^'d) measure)"
    by (rule prob_space_euclidean_centered_normal[OF assms])
  have rv: "(\<lambda>x. restrict (\<lambda>i. x $ i) UNIV) \<in>
      measurable (euclidean_centered_normal v :: (real^'d) measure)
        (PiM UNIV (\<lambda>_::'d. borel))"
    by measurable
  have joint: "distr (euclidean_centered_normal v :: (real^'d) measure)
      (PiM UNIV (\<lambda>_::'d. borel))
      (\<lambda>x. restrict (\<lambda>i. x $ i) UNIV) = ?N"
  proof -
    have "distr (euclidean_centered_normal v :: (real^'d) measure)
        (PiM UNIV (\<lambda>_::'d. borel))
        (\<lambda>x. restrict (\<lambda>i. x $ i) UNIV) =
      distr ?N (PiM UNIV (\<lambda>_::'d. borel))
        ((\<lambda>x. restrict (\<lambda>i. x $ i) UNIV) \<circ> ?V)"
      unfolding euclidean_centered_normal_def
      by (rule distr_distr[symmetric]) (use psN in \<open>measurable\<close>)+
    also have "... = ?N"
      by (rule distr_cong) (auto simp: space_PiM fun_eq_iff)
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule psE.indep_vars_iff_distr_eq_PiM'[THEN iffD2])
    show "UNIV \<noteq> ({}::'d set)" by simp
    show "\<And>i. i \<in> UNIV \<Longrightarrow>
      (\<lambda>x::real^'d. x $ i) \<in> borel_measurable (euclidean_centered_normal v)"
      by measurable
    show "distr (euclidean_centered_normal v :: (real^'d) measure)
        (PiM UNIV (\<lambda>_::'d. borel))
        (\<lambda>x. restrict (\<lambda>i. x $ i) UNIV) =
      PiM UNIV (\<lambda>i. distr (euclidean_centered_normal v) borel
        (\<lambda>x. x $ i))"
      unfolding joint
      by (rule PiM_cong) (auto simp: euclidean_centered_normal_coordinate[OF assms])
  qed
qed

lemma euclidean_centered_normal_zero:
  "euclidean_centered_normal 0 = return borel (0 :: real^'d::finite)"
  unfolding euclidean_centered_normal_def centered_normal_zero
  by (subst PiM_return[where x="\<lambda>_. 0"]) (auto simp: distr_return)

subsection \<open>The Brownian-motion specification\<close>

locale euclidean_brownian_motion =
  fixes W :: "(real, 'a, real^'d::finite) stochastic_process"
  assumes index: "proc_index W = {0..}"
    and init_0: "AE w in proc_source W. process W 0 w = 0"
    and indep_increments: "indep_increments W"
    and normal_increments: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow>
      distr (proc_source W) borel
        (\<lambda>w. process W t w - process W s w) =
      euclidean_centered_normal (t - s)"
    and AE_continuous: "AE w in proc_source W.
      continuous_on {0..} (\<lambda>t. process W t w)"

subsection \<open>Basic Brownian properties\<close>

lemma euclidean_brownian_process_starts_at_zero:
  "AE w in proc_source (euclidean_brownian_process ::
      (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process).
    process euclidean_brownian_process 0 w = 0"
proof -
  have coordinate: "AE w in (euclidean_brownian_source ::
      ('d \<Rightarrow> real \<Rightarrow> real) measure).
      process brownian_process 0 (w i) = 0" for i
    unfolding euclidean_brownian_source_def
    by (rule AE_PiM_component) (auto simp: proc_source.prob_space_axioms
        brownian_process_starts_at_zero)
  have "AE w in (euclidean_brownian_source ::
      ('d \<Rightarrow> real \<Rightarrow> real) measure).
      \<forall>i. process brownian_process 0 (w i) = 0"
    by (rule eventually_ball_finite) (simp_all add: coordinate)
  then show ?thesis by eventually_elim (simp add: vec_eq_iff)
qed

lemma euclidean_brownian_increment_product_law:
  fixes s t :: real
  assumes s: "0 \<le> s" and st: "s \<le> t"
  defines "X \<equiv> \<lambda>(_::'d::finite) p.
    process brownian_process t p - process brownian_process s p"
  shows "distr (euclidean_brownian_source ::
      ('d \<Rightarrow> real \<Rightarrow> real) measure)
      (PiM UNIV (\<lambda>_::'d. centered_normal (t - s)))
      (\<lambda>w. restrict (\<lambda>i. X i (w i)) UNIV) =
    PiM UNIV (\<lambda>_::'d. centered_normal (t - s))"
proof -
  let ?S = "\<lambda>_::'d. proc_source brownian_process"
  let ?N = "\<lambda>_::'d. centered_normal (t - s)"
  have source: "product_prob_space ?S"
    by (rule product_prob_spaceI) (simp add: proc_source.prob_space_axioms)
  have target: "product_prob_space ?N"
    by (rule product_prob_spaceI) (simp add: prob_space_centered_normal)
  have meas: "X i \<in> measurable (?S i) (?N i)" for i
  proof -
    have "X i \<in> borel_measurable (proc_source brownian_process)"
      unfolding X_def by measurable
    then show ?thesis
      by (simp only: measurable_cong_sets[OF refl sets_centered_normal])
  qed
  have law: "distr (?S i) (?N i) (X i) = ?N i" for i
  proof -
    have "distr (proc_source brownian_process) borel (X i) =
        centered_normal (t - s)"
      unfolding X_def by (rule brownian_process_increment_law[OF s st])
    then show ?thesis by (simp add: distr_cong)
  qed
  have "distr (PiM UNIV ?S) (PiM UNIV ?N)
      (compose UNIV (\<lambda>i x. X i x)) =
    PiM UNIV (\<lambda>i. distr (?S i) (?N i) (X i))"
    by (rule distr_PiM_finite_prob_space[OF finite_UNIV source target meas])
  also have "... = PiM UNIV ?N"
    by (rule PiM_cong) (simp_all add: law)
  finally show ?thesis
    unfolding euclidean_brownian_source_def compose_def by simp
qed

lemma euclidean_brownian_process_increment_law:
  assumes s: "0 \<le> s" and st: "s \<le> t"
  shows "distr (proc_source (euclidean_brownian_process ::
      (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process)) borel
      (\<lambda>w. process euclidean_brownian_process t w -
        process euclidean_brownian_process s w) =
    euclidean_centered_normal (t - s)"
proof -
  let ?S = "euclidean_brownian_source :: ('d \<Rightarrow> real \<Rightarrow> real) measure"
  let ?N = "PiM UNIV (\<lambda>_::'d. centered_normal (t - s))"
  let ?I = "\<lambda>w i. process brownian_process t (w i) -
    process brownian_process s (w i)"
  let ?V = "\<lambda>x. \<chi> i. x i :: real^'d"
  have ps: "prob_space ?S" by (rule prob_space_euclidean_brownian_source)
  have nps: "prob_space ?N"
    by (rule prob_space_PiM) (simp add: prob_space_centered_normal)
  have Imeas: "(\<lambda>w. restrict (?I w) UNIV) \<in> measurable ?S ?N"
  proof (rule measurable_PiM_single)
    show "(\<lambda>w. restrict (?I w) UNIV) \<in> space ?S \<rightarrow> extensional UNIV"
      by (simp add: extensional_def)
    show "(\<lambda>w. restrict (?I w) UNIV i) \<in>
      measurable ?S (centered_normal (t - s))" for i
      unfolding euclidean_brownian_source_def
      apply measurable
      by (simp only: measurable_cong_sets[OF refl sets_centered_normal])
  qed
  have Vmeas: "?V \<in> borel_measurable ?N" by measurable
  have inc: "distr ?S ?N (\<lambda>w. restrict (?I w) UNIV) = ?N"
    by (rule euclidean_brownian_increment_product_law[OF s st, unfolded Let_def])
  have "distr ?S borel (\<lambda>w. ?V (restrict (?I w) UNIV)) =
      distr (distr ?S ?N (\<lambda>w. restrict (?I w) UNIV)) borel ?V"
    by (rule distr_distr[symmetric, OF Imeas Vmeas])
  also have "... = euclidean_centered_normal (t - s)"
    unfolding euclidean_centered_normal_def inc by simp
  finally show ?thesis using s st
    by (simp add: fun_eq_iff vec_eq_iff)
qed

lemma euclidean_brownian_process_local_holder:
  "local_holder_on (1/8) {0..}
    (\<lambda>t. process (euclidean_brownian_process ::
      (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) t w)"
proof -
  let ?g = "(1/8 :: real)"
  have scalar: "local_holder_on ?g {0..}
      (\<lambda>t. process brownian_process t (w i))" for i
    by (rule brownian_process_local_holder)
  have data: "\<exists>e C. 0 < e \<and> 0 \<le> C \<and>
      (\<forall>r\<in>{0..}. \<forall>s\<in>{0..}.
        dist s t < e \<and> dist r t < e \<longrightarrow>
        dist (process brownian_process r (w i))
          (process brownian_process s (w i)) \<le> C * dist r s powr ?g)"
    if "t \<in> {0..}" for i t
    using scalar that unfolding local_holder_on_def by blast
  show ?thesis
  proof (unfold local_holder_on_def, intro conjI ballI)
    show "?g \<in> {0<..1}" by simp
    fix t assume t: "t \<in> {0..}"
    obtain e C where e: "\<And>i. 0 < e i" and C: "\<And>i. 0 \<le> C i"
      and bound: "\<And>i r s. r \<in> {0..} \<Longrightarrow> s \<in> {0..} \<Longrightarrow>
        dist s t < e i \<Longrightarrow> dist r t < e i \<Longrightarrow>
        dist (process brownian_process r (w i))
          (process brownian_process s (w i)) \<le> C i * dist r s powr ?g"
      using data[OF t] by metis
    let ?e = "Min (e ` (UNIV::'d set))"
    let ?C = "\<Sum>i::'d. C i"
    have epos: "0 < ?e"
      by (rule Min_gr_iff[THEN iffD2]) (auto simp: e)
    have e_le: "?e \<le> e i" for i
      by (rule Min_le) auto
    have Cnonneg: "0 \<le> ?C" by (simp add: sum_nonneg C)
    show "\<exists>e>0. \<exists>K\<ge>0. \<forall>r\<in>{0..}. \<forall>s\<in>{0..}.
        dist s t < e \<and> dist r t < e \<longrightarrow>
        dist (process euclidean_brownian_process r w)
          (process euclidean_brownian_process s w) \<le> K * dist r s powr ?g"
    proof (intro exI conjI ballI impI)
      show "0 < ?e" by (rule epos)
      show "0 \<le> ?C" by (rule Cnonneg)
      fix r s assume r: "r \<in> {0..}" and s: "s \<in> {0..}"
        and near: "dist s t < ?e \<and> dist r t < ?e"
      have component: "dist (process brownian_process r (w i))
          (process brownian_process s (w i)) \<le>
          C i * dist r s powr ?g" for i
        by (rule bound[OF r s]) (use near e_le[of i] in linarith)+
      have "dist (process euclidean_brownian_process r w)
          (process euclidean_brownian_process s w) \<le>
          (\<Sum>i::'d. dist (process brownian_process r (w i))
            (process brownian_process s (w i)))"
        using r s unfolding dist_vec_def
        by (simp add: L2_set_le_sum)
      also have "... \<le> (\<Sum>i::'d. C i * dist r s powr ?g)"
        by (rule sum_mono) (rule component)
      also have "... = ?C * dist r s powr ?g"
        by (simp add: sum_distrib_right)
      finally show "dist (process euclidean_brownian_process r w)
          (process euclidean_brownian_process s w) \<le>
          ?C * dist r s powr ?g" .
    qed
  qed
qed

lemma euclidean_brownian_process_continuous:
  "continuous_on {0..}
    (\<lambda>t. process (euclidean_brownian_process ::
      (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) t w)"
  using euclidean_brownian_process_local_holder local_holder_imp_continuous by blast

end
