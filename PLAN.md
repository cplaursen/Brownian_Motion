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
   The named AFP predicate `indep_increments gaussian_process` is also proved
   for sorted lists with repetitions: repeated times yield deterministic zero
   increments, while nonzero increments are reindexed from the distinct list.

6. **Continuous Brownian modification** (`Brownian_Motion.thy`): the process
   increment fourth moment is `3 * |t-s|^2`. The Kolmogorov–Chentsov locale
   applies with `a = 4`, `b = 1`, `C = 3`, and `0 < gamma < 1/4`.
   `brownian_continuous_modification` constructs a locally Hölder-continuous
   modification with AFP independent increments, almost-sure initial value
   zero, and `centered_normal (t-s)` laws for every `0 ≤ s ≤ t`.

7. **Named process and scale invariance** (`Brownian_Motion.thy`):
   `brownian_process` chooses a modification with Holder exponent `1/8`.
   It has the Gaussian finite-set **joint** laws, independent normal
   increments, and almost-sure initial value zero. For every `c > 0`,
   the rescaled process `B(c*t)/sqrt c` has the same finite-dimensional
   laws. The stronger `brownian_process_full_scale_invariance` proves
   equality of the entire path-space pushforward measures, not just the
   finite marginals. The normal-scaling lemma handles zero variance
   separately from the positive-variance density argument.

## Left to prove

- No outstanding mathematical proof obligations for the construction or
  scaling theorem. AFP entry packaging and PDF document now build under
  Isabelle2026; supply the author-approved metadata in the submission form.

## Verification and cautions

- AutoCorrode IC2 (server `brownian`, parent session `Kolmogorov_Chentsov`)
  checked `Brownian_Motion.thy` and its imports after the named process and
  path-space scaling proofs. Full `Brownian_Motion` session builds succeeded
  with Isabelle2025-2 and again with Isabelle2026 and the matching
  `mirror-afp-2026` checkout (commit `795031b`). The AFP PDF-document build
  succeeded after fixing one markup underscore, and the Isabelle2026
  `afp_mandatory` linter reported no findings. IC2 is a source check, not
  a session build; use it for proof iteration.
- Keep zero-variance intervals separate from positive-variance density
  arguments. `normal_density` takes standard deviation (`sqrt v`), not
  variance. AFP `distributions X T` is a product of marginal laws: it is
  **not** the joint finite-dimensional law.

Note: `normal_density` takes standard deviation (`sqrt v`), not variance.
AFP `distributions X T` is a product of marginal laws and must not be used
as the joint finite-dimensional law.
