# Plan: Brownian motion in finite-dimensional Euclidean space

## Strategy

Construct Brownian motion in `real^'d`, for `'d::finite`, as a finite product of independent copies of the existing one-dimensional `brownian_process`. Define the vector process coordinatewise. This reuses the completed one-dimensional construction instead of rebuilding its Gaussian finite-dimensional laws and continuity proof.

Implement the extension in a new theory, `Euclidean_Brownian_Motion.thy`, importing `Brownian_Motion.thy`. Leave the one-dimensional construction intact.

## 1. Vector process and probability space

A sample point assigns one one-dimensional sample to every coordinate:

```text
ω : 'd ⇒ (real ⇒ real)
```

Equip this space with the finite product measure whose factor at each coordinate is `proc_source brownian_process`. Define

```text
B t ω = (χ i. process brownian_process t (ω i)) : real^'d.
```

Prove that the product source is a probability space, each coordinate evaluation is measurable, and `B t` is measurable for every indexed time. Construct a `stochastic_process` with index `{0..}` and target `borel :: (real^'d) measure`.

## 2. Centred vector normal law

For nonnegative variance `v`, define `euclidean_centered_normal v` as the distribution of a finite vector of independent scalar variables, each with law `centered_normal v`. The product-measure coordinates are functions; map them to `real^'d` using vector construction.

Establish:

- It is a probability measure with Borel sets on `real^'d`.
- Its coordinates are jointly independent and each has law `centered_normal v`.
- At `v = 0`, it is the point mass at the zero vector.

The intended increment law is

```text
0 ≤ s ⟹ s ≤ t ⟹
  distr (proc_source B) borel (λw. process B t w - process B s w)
    = euclidean_centered_normal (t - s).
```

Optionally identify its covariance with `v` times the identity later; that calculation need not block the main construction.

## 3. Brownian properties

### Start at zero

Apply `brownian_process_starts_at_zero` to each copy. Since `'d` is finite, all coordinates are zero simultaneously almost surely; hence `B 0 = 0` almost surely.

### Normal increments

Use `brownian_process_increment_law` for each coordinate. The finite product source makes increments in distinct coordinates independent, yielding the vector normal increment law, including the degenerate `s = t` case.

### Jointly independent vector increments

For every finite sorted list of times, combine:

1. joint independence of successive scalar increments *within* each copy (`brownian_process_indep_increments`), and
2. independence of the different copies supplied by the product measure.

First obtain joint independence of the family indexed by `(coordinate, interval)`. Regroup it by interval to obtain independence of the vector-valued successive increments required by AFP's `indep_increments`. Repeated time points give zero increments and must also be covered.

This is the principal technical step. Isolate the finite-product/regrouping argument in reusable lemmas rather than proving only pairwise independence or hiding it in the final theorem.

### Continuous and locally Hölder paths

Each selected one-dimensional copy has locally Hölder-continuous paths of exponent `1/8`, by `brownian_process_local_holder`. Finite coordinatewise continuity implies continuity of the vector path. On each local time neighbourhood, combine the finitely many coordinate Hölder bounds into a bound for the Euclidean norm. State the stronger **all-paths** local Hölder property as a separate lemma; it implies the almost-sure continuity required by the definition.

No second Kolmogorov–Chentsov argument is needed for this product construction.

## 4. Public definition

Introduce an `euclidean_brownian_motion` locale, parallel to the one-dimensional `brownian_motion` locale. Specify the index `{0..}`, almost-sure start at the zero vector, jointly independent increments, the `euclidean_centered_normal (t-s)` increment law, and almost-sure continuous paths. Interpret the locale for the constructed process using the results above. Keep its stronger all-paths Hölder property as an additional theorem, not an extra requirement in the locale.

## 5. Scaling and joint distributions

Prove finite-dimensional Gaussian joint laws for the vector process using the existing scalar joint laws and independence across copies. For `c > 0`, apply scalar Brownian scale invariance coordinatewise and transport it through the finite product and vector constructor. State both finite-dimensional invariance and equality of the full vector path-space laws:

```text
(t ↦ B (c * t) / sqrt c) ≡d (t ↦ B t).
```

As in the one-dimensional development, specify the path-space measure and measurability explicitly; do not infer full path-space equality from equality at individual times alone.

## 6. Integration and verification

- Add `Euclidean_Brownian_Motion.thy` to `ROOT` after `Brownian_Motion.thy`.
- Add a short explanatory section for the proof document. Update the AFP abstract only if the entry is to advertise the higher-dimensional result.
- Run the full Isabelle session build, AFP PDF build, and mandatory AFP lint check before producing an updated submission archive.

**Main risk:** proving joint independence after regrouping the finite family of scalar increments. All-paths continuity and scaling should largely reuse the established one-dimensional results once the finite product maps and their measurability are in place.
