# Proof plan (solo)

## Proved

1. **Centered normal laws** (`Gaussian_Increments.thy`): `centered_normal v`
   is a probability measure with Borel sets. For `v >= 0`, every natural-number
   moment is integrable, its mean is zero, and its fourth moment (including the
   `nn_integral` form) is `3 * v^2`. The sum of two independent centered normals
   has the summed variance, even if either variance is zero, under the stated
   measurability and marginal-law assumptions.
2. **Finite ordered-time laws** (`Gaussian_Finite_Dimensional.thy`): the product
   increment law and its measurable partial-sum pushforward are probability
   measures. We have the initial-coordinate law, successive coordinate-
   increment laws, the empty-list law, time-zero almost-sure property, and
   **joint independence** of successive increments for nonempty lists. The
   increments and partial-sum coordinates invert one another on their finite
   index set; values off that set are `undefined` as required by `PiM`.
3. **Consistency for lists** (`Gaussian_Finite_Dimensional.thy`): initial-
   segment restriction is proved. For any sorted nonnegative time list and
   any valid deletion index, `gaussian_finite_law_delete_time_any` proves
   equality of the *joint* restricted path law and the law of the shorter
   list. An interior deletion merges two adjacent increments; their summed
   normal law (including zero variance) and joint independence from the
   unaffected increments are proved. Final-time deletion uses the prefix law.

## Left to prove (in dependency order)

4. **Finite time sets / projective consistency** (`Gaussian_Process.thy`):
   define laws indexed by finite subsets of `{0..} :: real set` via sorted
   distinct lists and coordinate reindexing. Show they are probability laws
   with the correct product sigma-algebras. Lift list deletion to restriction
   along *arbitrary finite-set inclusions* (iterating single-time deletions),
   with the correct measurable coordinate projections. Interpret the
   `projective_family` locale and construct the path-space measure.
5. **Gaussian process** (`Gaussian_Process.thy`): package coordinate maps as an
   AFP `stochastic_process` indexed by `{0..}` with target `borel`. Transfer
   finite-dimensional **joint** laws to its coordinates; prove `B 0 = 0`
   almost surely and the appropriate independent normal-increment statements.
   These claims are not yet process-level theorems.
6. **Continuous Brownian modification** (`Brownian_Motion.thy`): derive the
   process increment fourth moment `3 * |t-s|^2`. Apply
   `Kolmogorov_Chentsov` with `a = 4`, `b = 1`, `C = 3`, and
   `0 < gamma < 1/4`; transfer the initial value, joint laws and independent
   increments to the locally Hölder-continuous modification.

## Verification and cautions

- AutoCorrode IC2 (server `brownian`, parent session `Kolmogorov_Chentsov`)
  has successfully checked `Brownian_Motion.thy` and all its imports after
  the list-deletion proof; `Gaussian_Finite_Dimensional.thy` has zero
  `sorry`/`oops`. This is a source check, **not** a fresh full session build;
  the last reported full build predates the recent list-consistency proofs.
  Do not mark the overall construction complete before the `Brownian_Motion`
  session builds without `sorry` or new axioms. Use IC2 for proof iteration.
- Keep zero-variance intervals separate from positive-variance density
  arguments. `normal_density` takes standard deviation (`sqrt v`), not
  variance. AFP `distributions X T` is a product of marginal laws: it is
  **not** the joint finite-dimensional law.

Note: `normal_density` takes standard deviation (`sqrt v`), not variance.
AFP `distributions X T` is a product of marginal laws and must not be used
as the joint finite-dimensional law.
