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

4. **Finite time sets and extension** (`Gaussian_Process.thy`):
   `gaussian_set_law` reindexes the sorted, distinct time list to a finite
   subset of `{0..} :: real set`. Its probability-space and product-sigma-
   algebra properties, one-time deletion and consistency under *all* finite-
   set inclusions are proved. `projective_family` and `polish_projective`
   are interpreted. The Polish projective limit `gaussian_path_law` is a
   probability measure with the prescribed finite-dimensional **joint** laws.
5. **Process and increment laws** (`Gaussian_Process.thy`):
   `gaussian_process` is an AFP `stochastic_process` with source
   `gaussian_path_law`, index `{0..}`, target `borel` and coordinate maps
   `w ↦ w t` on the index set. Its finite-dimensional joint laws are
   `gaussian_set_law`, including the ordered-list `gaussian_finite_law` for
   strictly increasing times. It starts at zero almost surely. For
   `0 ≤ s ≤ t`, `B t - B s` has `centered_normal (t - s)` law, including
   the degenerate case. Successive increments on any strictly increasing
   nonnegative list are **jointly independent** (not just pairwise).
   The named AFP `indep_increments` property has not yet been established:
   its definition also quantifies over non-strict sorted lists with repeats.

## Left to prove (in dependency order)

6. **AFP independence predicate** (`Gaussian_Process.thy`): extend joint
   independence to non-strict sorted lists containing duplicate times; the
   resulting zero increments are deterministic. Prove the AFP predicate
   `indep_increments gaussian_process` using `indep_incrementsI`.
7. **Continuous Brownian modification** (`Brownian_Motion.thy`): derive the
   process increment fourth moment `3 * |t-s|^2`. Apply
   `Kolmogorov_Chentsov` with `a = 4`, `b = 1`, `C = 3`, and
   `0 < gamma < 1/4`; transfer the initial value, joint laws and independent
   increments to the locally Hölder-continuous modification.

## Verification and cautions

- AutoCorrode IC2 (server `brownian`, parent session `Kolmogorov_Chentsov`)
  has successfully checked `Brownian_Motion.thy` and all its imports after
  the finite-set and process-packaging proofs. This is a source check,
  **not** a fresh full session build; the last reported full build predates
  these recent results.
  Do not mark the overall construction complete before the `Brownian_Motion`
  session builds without `sorry` or new axioms. Use IC2 for proof iteration.
- Keep zero-variance intervals separate from positive-variance density
  arguments. `normal_density` takes standard deviation (`sqrt v`), not
  variance. AFP `distributions X T` is a product of marginal laws: it is
  **not** the joint finite-dimensional law.

Note: `normal_density` takes standard deviation (`sqrt v`), not variance.
AFP `distributions X T` is a product of marginal laws and must not be used
as the joint finite-dimensional law.
