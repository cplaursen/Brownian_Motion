# Proof plan (solo)

Each milestone is complete only when its stated lemmas have proofs without `sorry`
and the `Brownian_Motion` session builds. Keep degenerate time intervals
separate from positive-variance density arguments.

1. **Normal laws** (`Gaussian_Increments.thy`): probability space, Borel sets,
   integrability of every natural-number moment, mean zero and fourth moment
   `3 * v^2` are proved for nonnegative variance. The sum of two independent
   centered normals has summed variance, including either zero-variance case
   (given measurable coordinate maps and their laws).
2. **Finite ordered times** (`Gaussian_Finite_Dimensional.thy`): both
   `increment_law ts` and its partial-sum pushforward are proved probability
   measures. The partial-sum map is proved measurable (and uses `undefined`
   off the finite index set, as required by Isabelle's `PiM` space).
   The initial coordinate law, successive coordinate-increment laws,
   empty-list law and time-zero almost-sure property are proved. Joint
   independence of successive coordinate increments under the partial-sum law
   is proved for nonempty lists. Both laws restrict consistently to any initial
   segment, including final-time deletion. Single-time deletion of the
   actual joint law is proved for every position in a sorted nonnegative
   list: adjacent normals are merged (including zero variance), the resulting
   increments are jointly independent, and the path law is reconstructed
   from those increments.
3. **Restriction/consistency**: single-time deletion of ordered nonnegative
   lists is proved. Still needed: lift from lists to arbitrary finite subsets
   of nonnegative real times, as required by `projective_family`.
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
