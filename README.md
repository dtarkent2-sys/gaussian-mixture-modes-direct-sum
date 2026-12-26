# Direct-Sum Closure and Higher-Dimensional Lower Bounds for Modes of Equal-Weight Gaussian Mixtures

**David Tarkenton** · December 2026

[Read the paper (PDF, 24 pages)](paper.pdf) · [Zenodo](https://zenodo.org/records/25646915) · [Lean statements](Challenge.lean) · [Proofs](Main.lean)

Preprint DOI [10.5281/zenodo.25646915](https://doi.org/10.5281/zenodo.25646915)

The PDF preserves the December 2026 text. The finite examples it calls “records” are lower bounds. No claim of optimality or priority is intended.

Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` · [Code license (Apache-2.0)](LICENSE)

How many distinct peaks can a mixture of Gaussian densities have in dimension $d$?
This repository formalizes two closure rules that preserve *certified* modes
(a mode with an explicit ball on which the density is strongly concave and the
point is the strict maximum), together with three planar seeds and their
consequences.

- **Direct sum.** $m_1$ certified modes in dimension $d_1$ with $k_1$ components
  and $m_2$ in dimension $d_2$ with $k_2$ components combine into $m_1m_2$
  certified modes in dimension $d_1+d_2$ with $k_1+k_2$ components.
- **Lift.** Appending a standard Gaussian factor turns $m$ certified modes in
  dimension $d$ into $m$ certified modes in dimension $d+1$ with the same
  component count.

From the three certified planar seeds ($k=2$ with 3 modes, $k=3$ with 7 modes,
$k=5$ with 20 modes) the formal statements give, for every $r\ge1$:

| Dimension | Components | Guaranteed modes |
|---:|---:|---:|
| $2r$ | $3r$ | $7^r$ |
| $2r+1$ | $3r$ | $7^r$ |
| $2r$ | $5r$ | $20^r$ |

together with the finite lower bounds $(d,k,m)=(3,5,20)$, $(4,5,21)$, $(4,6,49)$ and
$(4,10,400)$: in each case the formal statement shows that at least $m$ modes
are attained in dimension $d$ with $k$ equal-weight components. No claim is made
that these improve the best known bounds in the equal-weight setting.

## Statements to inspect

Start with [Challenge.lean](Challenge.lean). It imports only Mathlib and
contains the definitions of the certified-mode predicates and the twelve
theorem signatures, with proofs replaced by `sorry`. The module `Main` proves
the twelve statements selected by [Comparator](comparator.json); the proof
modules live under [Lemmas/](Lemmas).

The twelve formal statements are Theorem 1.1(a)-(l) of the paper: direct-sum
closure, dimension lifting, the three planar seeds, two infinite families, and
the four finite lower bounds. All Lean sources use Lean's module system.
`Main.lean` and its supporting proof modules under [Lemmas/](Lemmas) contain no
`sorry`; the only `sorry` bodies in the repository are the twelve deliberate
placeholders in [Challenge.lean](Challenge.lean), which state the theorems for
Comparator and are proved in `Main`.

## Scope and sources

These are existential lower bounds for equal-weight mixtures with positive
definite precision matrices. They give no exact maximum and no upper bound.
The comparison with the conjectured count, the numerical bounds of Nguyen and
the historical discussion are informal additions outside the formal statements.

The question of the maximal number of modes of a Gaussian mixture goes back to
the conjecture of Sturmfels recorded by
[Améndola, Engström and Haase](https://arxiv.org/abs/1702.05066v3);
[Pang](https://arxiv.org/abs/2612.22240) proves unconditional dimension growth
and a binomial lower bound in every dimension, and
[Kabata, Matsumoto and Okuno](https://arxiv.org/abs/2608.01776v2) previously
gave an explicit seven-mode planar example for three components. David
Tarkenton's preprint *Triple concurrence and the failure of the planar Gaussian
mixture mode conjecture* (2026) gives a five-component pentagonal construction
with twenty modes. The $k=3$ and $k=5$ seeds here are independent certified
constructions achieving the same counts. The proofs here do not assume any of
these papers. The contributions of this formalization are the direct-sum and
lift closure rules with explicit certificates, the certified-ball treatment of
the three planar seeds, and the derived infinite families and finite lower
bounds, all machine-checked in Lean. Their novelty is unknown: no literature
comparison establishing priority for the closure rules or their consequences
has been carried out, in particular against prior dimension-lifting and
product constructions, so no originality claim is made.

## Reproduce the checks

Use the pinned toolchain on Linux with the Lean checker executables on `PATH`
and Bubblewrap available for Comparator. From the repository root run

```sh
lake exe cache get
lake build
lake comparator --paranoid
```

The twelve deliberate `sorry` bodies in `Challenge.lean` are expected. `Main.lean`
and its supporting modules under `Lemmas/` have none. Each proved theorem uses only `propext`,
`Classical.choice` and `Quot.sound`. Local replay passed with NanoDa, Lean
paranoid, lean4lean, con-leche, con-ron and Lean default.
See [VERIFICATION.md](VERIFICATION.md) for the local results.

## Production and review

David Tarkenton is the sole human author and responsible maintainer. Codex
prepared the candidate prefix-bound construction that seeded the campaign; the
candidate was independently audited, formalized and revised using Hermes
Agent and Proof Finder (an AI proof campaign with an adversarial AI manuscript
referee). No independent human peer review is claimed. See
[formalization.yaml](formalization.yaml) for attribution, sources and scope.

The [Apache-2.0 license](LICENSE) covers the Lean project.

See [manuscript terms](LICENSE-paper.md) for the preprint. The code license is unchanged.
