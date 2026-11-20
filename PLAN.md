# Proof plan (solo)

Each milestone is complete only when its stated lemmas have proofs without `sorry`
and the `Brownian_Motion` session builds. Keep degenerate time intervals
separate from positive-variance density arguments.

1. **Normal laws** (`Gaussian_Increments.thy`): probability space, Borel sets,
   integrability of every natural-number moment, mean zero and fourth moment
   `3 * v^2` are proved for nonnegative variance. Still needed: the
   sum-of-independent-normals result, especially when one variance is zero.
2. **Finite ordered times** (`Gaussian_Finite_Dimensional.thy`): both
   `increment_law ts` and its partial-sum pushforward are proved probability
   measures. The partial-sum map is proved measurable (and uses `undefined`
   off the finite index set, as required by Isabelle's `PiM` space).
   The initial coordinate law, successive coordinate-increment laws,
   empty-list law and time-zero almost-sure property are proved. Still needed:
   independence of the raw product coordinates and restriction of both the
   increment law and joint partial-sum law to any initial segment are proved
   (including an explicit final-time deletion corollary). Still needed: transfer independence to
   increments under the partial-sum law and consistency for deleting an
   intermediate time; the latter requires merging two independent normals.
3. **Restriction/consistency**: for an ordered nonnegative list, delete a
   time and prove the restricted joint law agrees with the shorter list.
   The central case merges adjacent independent normals; the final-time
   deletion discards an increment. Then move from lists to finite subsets of
   nonnegative real times, as required by `projective_family`.
4. **Process** (`Gaussian_Process.thy`): interpret Isabelle's projective
   family, obtain the path-space measure, and construct an AFP
   `stochastic_process` with `proc_index X = {0..}` and `proc_target X = borel`.
   Prove `X 0 = 0` almost surely and independent normal increments.
5. **Continuous modification** (`Brownian_Motion.thy`): prove the fourth
   increment moment `3 * |t-s|^2`; apply `Kolmogorov_Chentsov` with
   `a = 4`, `b = 1`, `C = 3`, and `0 < gamma < 1/4`. Transfer the
   finite-dimensional laws and independent increments to the modification.

Note: `normal_density` takes standard deviation (`sqrt v`), not variance.
AFP `distributions X T` is a product of marginal laws and must not be used
as the joint finite-dimensional law.
