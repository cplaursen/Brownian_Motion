# Brownian motion: theorems and mathematical construction

This guide follows the four theory files in dependency order. Time is indexed
by \(\mathbb R_{\geq 0}\). The resulting named process is `brownian_process`;
write \(B_t(\omega)\) for `process brownian_process t ω`. Its underlying
probability measure is `proc_source brownian_process`.

## Reading the Isabelle statements

| Isabelle | Pen-and-paper meaning |
| --- | --- |
| `centered_normal v` | \(N(0,v)\), **variance** \(v\) (for \(v\geq0\)); `centered_normal 0` is the point mass \(\delta_0\). |
| `distr M N f` | Pushforward \(f_*M\), regarded as a measure on the measurable space `N`. |
| `PiM T (λ_. borel)` | Product Borel measurable space of real-valued functions indexed by \(T\). |
| `restrict w T` | Restriction of a function \(w\) to \(T\); Isabelle uses `undefined` off \(T\). |
| `AE w in M. P w` | \(P(\omega)\) holds \(M\)-almost surely. |
| `prob_space.indep_vars M ... X I` | The whole indexed family \((X_i)_{i\in I}\) is **jointly**, not merely pairwise, independent. |
| `local_holder_on γ {0..} (λt. B t w)` | For this sample \(w\), the path is locally Hölder continuous on nonnegative times with exponent \(\gamma\). |

In particular, a *joint law* below is a pushforward of the source measure by
an entire coordinate vector. The AFP operation `distributions X T` forms a
product of **marginal** laws and is not a substitute for that joint law.

## 1. `Gaussian_Increments.thy`: one-dimensional normal laws

**Definition.** For \(v>0\), `centered_normal v` is the normal-density
measure with mean zero and *standard deviation* \(\sqrt v\). For \(v\leq0\)
it is `return borel 0`; that nonpositive branch makes the definition total.
The probabilistic statements use \(v\geq0\). `prob_space_centered_normal`
and `sets_centered_normal` establish that it is a probability measure on the
Borel reals.

**Moments.** For \(v\geq0\), `integrable_centered_normal_moment` covers every
natural-number moment; the key special case is
`centered_normal_fourth_moment`:

```isabelle
(∫x. x^4 ∂centered_normal v) = 3 * v^2
```

In mathematics, if \(Z\sim N(0,v)\), then \(\mathbb E[Z^4]=3v^2\).
`centered_normal_fourth_nn_integral` supplies the corresponding nonnegative
(`ennreal`) integral, which is what Kolmogorov–Chentsov will consume.
`centered_normal_mean` gives \(\mathbb E[Z]=0\).

**Adding and scaling.** `centered_normal_add` says that, on a probability
space, measurable, independent \(X\sim N(0,v)\) and \(Y\sim N(0,w)\) satisfy

\[
                 X+Y\sim N(0,v+w)\qquad(v,w\geq0).
\]

`centered_normal_scale` gives, for \(c>0\) and \(v\geq0\),

```isabelle
distr (centered_normal (c * v)) borel (λx. x / sqrt c)
  = centered_normal v
```

Thus \(Z\sim N(0,cv)\) implies \(Z/\sqrt c\sim N(0,v)\). Both arguments
handle \(v=0\) separately: a positive-standard-deviation density cannot
represent a point mass.

## 2. `Gaussian_Finite_Dimensional.thy`: ordered lists of times

Take a list \(t_0,\ldots,t_{n-1}\) of sorted, nonnegative times. Let
\(D_0\) be the increment from time zero to \(t_0\), and, for \(i>0\), let
\(D_i\) be the increment from \(t_{i-1}\) to \(t_i\). Their variances are

\[
 v_0=t_0,\qquad v_i=t_i-t_{i-1}\quad(1\leq i<n).
\]

These are `increment_variance ts i`. `increment_law ts` is the **product**
\(\bigotimes_{i<n}N(0,v_i)\) on the increment vector, so the \(D_i\) are
independent by construction. `partial_sums n` maps that vector to the values
\(S_i=\sum_{j\leq i}D_j\); the finite-dimensional position law is

```isabelle
gaussian_finite_law ts =
  distr (increment_law ts) (PiM {..<length ts} (λ_. borel))
    (partial_sums (length ts))
```

`prob_space_gaussian_finite_law` establishes that this is a probability law,
including the empty-list case. `coordinate_increments` recovers \(D_0=S_0\)
and \(D_i=S_i-S_{i-1}\). The two inverse lemmas
`coordinate_increments_partial_sums` and
`partial_sums_coordinate_increments` say these operations invert one another
**on the finite index set**. Consequently:

- `gaussian_finite_law_initial` and `gaussian_finite_law_increment` identify
  the one-dimensional normal laws;
- `gaussian_finite_law_independent_increments` proves **joint** independence
  of the successive coordinate increments (and the Borel-target variant is
  `gaussian_finite_law_independent_borel_increments`).

**Projective consistency for lists.** `gaussian_finite_law_prefix` proves
that forgetting a final segment leaves the law defined by the remaining
prefix. The stronger `gaussian_finite_law_delete_time_any` proves that, for
*any* valid deletion position \(j\), when `ts` is sorted and nonnegative,

```isabelle
distr (gaussian_finite_law ts)
  (PiM {..<length (delete_time ts j)} (λ_. borel))
  (delete_coordinate (length ts) j)
  = gaussian_finite_law (delete_time ts j)
```

At an interior deletion, two neighboring increments merge: their variances
add, and the merged increment remains independent of all unaffected ones.
This uses `centered_normal_add` (including zero-length intervals) and a
joint-independence proof; equality of individual marginals would not suffice.

**Scaling the finite law.** `increment_law_scale` scales each independent
normal coordinate. `gaussian_finite_law_scale` then commutes scaling with
partial summation: for \(c>0\), sorted nonnegative `ts`, the law of
\((S_{ct_i}/\sqrt c)_{i<n}\) constructed at the scaled time list
`map (λt. c * t) ts` equals `gaussian_finite_law ts`.

## 3. `Gaussian_Process.thy`: finite time sets and the path measure

A finite **set** of times \(T\subseteq\mathbb R_{\geq0}\) has a canonical
sorted list `ordered_times T`. `set_coordinates T` moves between list
indices and time indices, giving the measure `gaussian_set_law T` on
functions \(T\to\mathbb R\). `gaussian_set_law_ordered_list` verifies that
recovering the coordinates in sorted order reproduces
`gaussian_finite_law` (for a sorted, distinct list).

The central consistency theorem is `gaussian_set_law_consistent`:

```isabelle
J ⊆ H ⟹ finite H ⟹ H ⊆ {0..} ⟹
  gaussian_set_law J =
    distr (gaussian_set_law H) (PiM J (λ_. borel))
      (λw. restrict w J)
```

In mathematics, the law prescribed on \(J\) is exactly the marginal of the
law on \(H\), for **every finite-set inclusion** \(J\subseteq H\). The proof
iterates the one-time list-deletion theorem; it is not merely prefix
consistency.

These measures interpret AFP's `projective_family` and
`polish_projective` locales. `gaussian_path_law` is their projective limit,
a probability measure on the Borel cylinder sigma-algebra of functions
indexed by \(\mathbb R_{\geq0}\). `gaussian_limit_marginal` states that every
finite restriction of this path law equals `gaussian_set_law J`.

`gaussian_process` packages its coordinate projections as an AFP
`stochastic_process`. In the notation \(X_t(\omega)\), its source is
`gaussian_path_law` and, at nonnegative \(t\), \(X_t(\omega)=\omega(t)\).
`gaussian_process_joint_law` is the process-level finite-set law:

```isabelle
finite J ⟹ J ⊆ {0..} ⟹
  distr (proc_source gaussian_process)
    (PiM J (λ_. proc_target gaussian_process))
    (λw. λt∈J. process gaussian_process t w)
    = gaussian_set_law J
```

`gaussian_process_ordered_list_joint` recovers the ordered-list law. From it,
`gaussian_process_increment_law` proves, for \(0\leq s\leq t\),
\(X_t-X_s\sim N(0,t-s)\), including \(s=t\).
`gaussian_process_indep_increments` establishes the AFP predicate for
**all sorted lists**, even those with repetitions: a repeated time yields an
identically zero increment; the nonzero ones correspond to distinct,
independent increments. `gaussian_process_starts_at_zero` proves
\(X_0=0\) almost surely.

At this stage **continuity of \(X\)'s paths has not been asserted**. That is
why the next theory takes a modification.

## 4. `Brownian_Motion.thy`: continuous modification and scaling

**Fourth-moment criterion.** `gaussian_process_fourth_increment_moment`
transfers the normal fourth moment to \(X\): for \(s,t\geq0\),

\[
       \mathbb E\bigl[|X_t-X_s|^4\bigr]=3|t-s|^2.
\]

The formal statement uses a nonnegative integral and `ennreal`.
`gaussian_process_KC_bound` packages it as the AFP
Kolmogorov–Chentsov estimate, with \(a=4\), \(b=1\), \(C=3\).
`gaussian_process_Kolmogorov_Chentsov` interprets the locale for every
\(0<\gamma<1/4\).

`brownian_continuous_modification` then proves that **for each such
\(\gamma\)** there exists a modification \(B\) of \(X\) whose paths are
locally Hölder continuous with exponent \(\gamma\), which starts at zero
almost surely and has independent normal increments. Here *modification*
means \(B_t=X_t\) almost surely **for each fixed time** \(t\); it does not
claim the two processes agree outside one common null set at every time.

`brownian_process` chooses one of these modifications with
\(\gamma=1/8\) using `SOME`. Its key named results are:

| Isabelle theorem | Mathematical assertion |
| --- | --- |
| `brownian_process_local_holder` | Every sample path of the chosen process is locally \(1/8\)-Hölder on nonnegative times. |
| `brownian_process_starts_at_zero` | \(B_0=0\) almost surely. |
| `brownian_process_indep_increments` | Successive increments over every sorted list of nonnegative times are jointly independent. |
| `brownian_process_increment_law` | \(B_t-B_s\sim N(0,t-s)\) whenever \(0\leq s\leq t\). |
| `brownian_process_joint_law` | For each finite \(T\subseteq\mathbb R_{\geq0}\), \((B_t)_{t\in T}\) has law `gaussian_set_law T`. |

The joint-law result is **not** obtained from AFP `distributions`: for a
finite \(T\), modification gives simultaneous almost-sure agreement at its
finitely many times, hence equality of the actual vector pushforward laws.

**Brownian scale invariance.** `brownian_process_scale_invariance` first
shows equality of *all finite-dimensional distributions* for every \(c>0\):

\[
      (B_{ct}/\sqrt c)_{t\in T}\ \overset{d}{=}\ (B_t)_{t\in T}
      \quad\text{for every finite }T\subseteq\mathbb R_{\geq0}.
\]

`brownian_process_path_scale_invariance` strengthens this to equality with
`gaussian_path_law` on the **whole function space**, using uniqueness of
measures from their finite-cylinder values. The final theorem,
`brownian_process_full_scale_invariance`, directly compares the two
pushforwards:

```isabelle
0 < c ⟹
  distr (proc_source brownian_process)
    (PiM {0..} (λ_. borel))
    (λw. λt∈{0..}. process brownian_process (c*t) w / sqrt c)
  = distr (proc_source brownian_process)
    (PiM {0..} (λ_. borel))
    (λw. λt∈{0..}. process brownian_process t w)
```

This is equality **in distribution of the entire indexed paths on the
product/cylinder sigma-algebra**, not a claim that \(B_{ct}/\sqrt c=B_t\) for
each sample path.

## Dependency map

```text
independent N(0, variance) increments + addition/scaling/fourth moments
    ↓  Gaussian_Increments.thy
finite product law ──partial sums──▶ ordered-time joint laws
    ↓  Gaussian_Finite_Dimensional.thy: arbitrary single-time deletion
consistent laws on every finite set of nonnegative times
    ↓  Gaussian_Process.thy: Polish projective limit
Gaussian coordinate process with independent normal increments
    ↓  Brownian_Motion.thy: fourth moment + Kolmogorov–Chentsov
locally Hölder-continuous Brownian modification
    ↓  finite joint-law transfer + uniqueness on cylinder sets
named brownian_process with full path-space scale invariance
```

All these statements were checked in the `Brownian_Motion` session with
Isabelle2026 and the matching AFP `Kolmogorov_Chentsov` entry. The AFP proof
document, with the complete formal statements and proofs, is generated from
`document/root.tex`.
