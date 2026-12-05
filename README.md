# Brownian motion in Isabelle/HOL

A construction of Brownian motion from consistent Gaussian finite-dimensional
laws and the AFP Kolmogorov-Chentsov theorem. There are **no new axioms or
`sorry` proofs**. The projective-limit Gaussian process has the prescribed
joint laws, starts at zero almost surely, and has independent normal
increments. `brownian_continuous_modification` proves existence of a locally
Hölder-continuous modification preserving those Brownian properties. The
named `brownian_process` has those properties and the same Gaussian joint
laws; its Brownian scale invariance holds as an equality of path-space laws.
See [`THEOREM_OVERVIEW.md`](THEOREM_OVERVIEW.md) for a theorem-by-theorem
Isabelle/pen-and-paper guide, or `PLAN.md` for the proof inventory.

## Toolchain

- Isabelle2026: `~/fv/toolchains/isabelle/Isabelle2026`
- Isabelle2026 AFP `mirror-afp-2026` sparse checkout:
  `~/fv/toolchains/afp-2026`, commit
  `795031bada92b295d6127dc0fff7540b84f3a742`
- Earlier Isabelle2025-2: `~/fv/toolchains/isabelle/Isabelle2025-2`
- Earlier AFP `mirror-afp-2025-1` checkout: `~/fv/toolchains/afp`, commit
  `e7a42314394372a8b3ba724204eccfb4b7500f7f`
- AutoCorrode IC2: `~/fv/src/autocorrode`, commit
  `200f1acf2d264f2dedee33792b986ebe73c224a3`
- Python environment for I/R: `~/fv/toolchains/ir-venv`
- AFP infrastructure component: `hugo-0.152.0` (install with
  `isabelle components hugo-0.152.0` if Isabelle reports it missing).

## Build

For Isabelle2026, run from this directory:

```sh
ISA="$HOME/fv/toolchains/isabelle/Isabelle2026/bin/isabelle"
"$ISA" build -b -j 2 -o threads=4 \
  -d "$HOME/fv/toolchains/afp-2026/thys/Kolmogorov_Chentsov" \
  -d "$PWD" Brownian_Motion
```

This full build succeeded, including the 2026 HOL-Analysis, HOL-Probability,
AFP `Kolmogorov_Chentsov`, and `Brownian_Motion` sessions. Isabelle2026 and
the matching AFP checkout were installed alongside the earlier versions.
The 2025-2 AFP parent build is recorded in
`~/fv/toolchains/kolmogorov-chentsov-build.log`.

## AFP submission

The `ROOT` file declares one AFP session with a 600-second timeout and a
proof document in `document/root.tex`, with sources in `document/root.bib`.
The [AFP-required PDF build](https://isa-afp.org/submission/) succeeds:

```sh
ISA="$HOME/fv/toolchains/isabelle/Isabelle2026/bin/isabelle"
"$ISA" build -v -o browser_info -o 'document=pdf' \
  -o 'document_variants=document:outline=/proof,/ML' \
  -d "$HOME/fv/toolchains/afp-2026/thys/Kolmogorov_Chentsov" -D "$PWD"
"$ISA" lint -o lint_bundles=afp_mandatory \
  -d "$HOME/fv/toolchains/afp-2026/thys/Kolmogorov_Chentsov" -D "$PWD"
```

The resulting PDF is at
`~/.isabelle/Isabelle2026/browser_info/AFP/Brownian_Motion/document.pdf`.
Both commands succeeded; the AFP mandatory linter emitted no findings.
Use the abstract in `document/root.tex` for the submission form. Confirm the
listed authors and their preferred affiliation/contact information before
submitting. A minimal submission archive is available at
`../Brownian_Motion-afp.zip` (eight files: `ROOT`, five theories, and two
document sources); it also passed an isolated Isabelle2026 PDF build after
extraction. The Git history and local build notes in `PLAN.md` are not part
of that archive.

The following IC2 instructions are for the earlier **Isabelle2025-2**
installation; the Isabelle2026 verification above used a full session build.
Use the IC2 server named `brownian` with the **parent** session
`Kolmogorov_Chentsov`, so it checks the project theories from source. Using a
`Brownian_Motion` heap instead can silently leave those theories in the
background and report success without rechecking edits. To restart, when no
checks or REPLs are active:

```sh
ISA="$HOME/fv/toolchains/isabelle/Isabelle2025-2/bin/isabelle"
"$ISA" ic2 server stop -n brownian
PATH="$HOME/fv/toolchains/ir-venv/bin:$PATH" \
  "$ISA" ic2 server start --daemon -N -n brownian -l Kolmogorov_Chentsov -d "$PWD" -o threads=4
"$ISA" ic2 check -n brownian "$PWD/Brownian_Motion.thy" --command-timeout 10
"$ISA" ic2 check status -n brownian
```

This is stock I/R: **do not use concurrent sledgehammer calls**. Raw
`isabelle ic2 check` submission is not a proof-success exit code; inspect
`isabelle ic2 check status -n brownian` for the final result.

## Theory order

1. `Gaussian_Increments.thy`: a centred normal law indexed by **variance**;
   the existing `normal_density` is indexed by **standard deviation**.
2. `Gaussian_Finite_Dimensional.thy`: independent increment laws and the
   partial-sum pushforward on a finite list of times.
3. `Gaussian_Process.thy`: finite-subset indexing, projective consistency,
   extension to a process and its independent increments.
4. `Brownian_Motion.thy`: fourth-moment estimate, KC, and preservation of
   finite-dimensional properties under modification.
5. `Euclidean_Brownian_Motion.thy`: independent-coordinate construction in
   arbitrary finite dimension, with continuous paths and independent centred
   multivariate-normal increments.
6. `Wiener_Shift.thy`: canonical Wiener space (continuous paths starting at 0),
   finite-dimensional laws of any Brownian motion, and the path shift
   `w ↦ w(s+·) − w s`: semigroup, jointly measurable, measure preserving.

The AFP `indep_increments` predicate is proved even for sorted time lists
with repetitions. The fourth-moment bound and Kolmogorov–Chentsov yield a
continuous Brownian modification. The named process satisfies full
path-space scale invariance `B(c*t)/sqrt c ≡d B(t)` for all `c > 0`.
