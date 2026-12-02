# Morphisms Surjective on PID Points Need Not Be Surjective on Dedekind Domains (MathOverflow 315258)

Complete, self-contained Lean 4 disproof of
[MathOverflow question 315258](https://mathoverflow.net/questions/315258) (*"Morphism that is
surjective on PID points is surjective on every Dedekind domain?"*, posed by Zhiyu on November 13,
2018; edited February 24, 2020), together with a standalone AMS LaTeX paper.

## Main Results

Let $k$ be a field and let $f = (f_0, \dots, f_{m-1}) : \mathbb{A}^n_k \to \mathbb{A}^m_k$ be a
morphism of affine spaces (`f : Fin m → MvPolynomial (Fin n) k`), inducing
$f_R : R^n \to R^m$ (`Mathoverflow315258.affineMap f`) on every commutative $k$-algebra $R$. Zhiyu
asked whether, over an algebraically closed field $k$, surjectivity of $f_R$ for every principal
ideal domain (PID) $R$ over $k$ implies surjectivity of $f_R$ for every Dedekind domain $R$ over
$k$. We resolve this question in the negative and prove the complete target-dimension dichotomy
over every field $k$ of arbitrary characteristic:

1. **`Mathoverflow315258.mathoverflow_315258`**: Over an algebraically closed field $k$
   (specifically $\overline{\mathbb{Q}}$), surjectivity of $f : \mathbb{A}^n_k \to \mathbb{A}^m_k$
   on all PIDs over $k$ does not imply surjectivity on all Dedekind domains over $k$.
2. **`Mathoverflow315258.sharp_counterexample_every_field`**: Over every field $k$ (of any
   characteristic) and for every $m \ge 2$ and $n \ge m + 3$, extending
   $f_{5,2}(x_0, x_1, x_2, x_3, x_4) = \bigl(x_0 x_1 (x_1 x_3 + x_2 x_4),\, x_0 x_2 (x_1 x_3 + x_2 x_4)\bigr)$
   by coordinate projections yields a morphism $\mathbb{A}^n_k \to \mathbb{A}^m_k$ surjective on
   every PID over $k$ yet omitting the non-principal maximal ideal pair $(X, Y)$ in the affine
   elliptic Dedekind domain $k[X, Y] / (Y^2 - X^3 + X)$ ($\mathrm{char}(k) \ne 2$) or
   $k[X, Y] / (Y^2 + Y - X^3)$ ($\mathrm{char}(k) = 2$).
3. **`Mathoverflow315258.bezout_detector_surjective_iff`**: Over every field $k$, the quadratic
   morphism $g(x_0, x_1, x_2, x_3, x_4) = (x_0 x_1, x_0 x_2, x_1 x_3 + x_2 x_4) :
   \mathbb{A}^5_k \to \mathbb{A}^3_k$ is surjective on an integral domain $R$ over $k$ if and only
   if every two-generated ideal of $R$ is principal, and on a Noetherian domain (in particular, any
   Dedekind domain) $R$ over $k$ if and only if $R$ is a PID.
4. **`Mathoverflow315258.target_dim_le_one_surjective`**: Conversely, for $m \le 1$ over any field
   $k$, surjectivity on PID points yields a polynomial section over $k[T]$ and implies surjectivity
   on every commutative $k$-algebra $R$ (as observed by Will Sawin in the comments on the problem).

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and
only four Mathlib imports (`Mathlib.Algebra.MvPolynomial.Eval`,
`Mathlib.FieldTheory.IsAlgClosed.Basic`, `Mathlib.RingTheory.DedekindDomain.Basic`, and
`Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure`).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (57 lines).
- `Solution.lean` — re-exports `Mathoverflow315258` for mechanical verification by `lake comparator`.
- `Mathoverflow315258.lean` — complete self-contained Lean 4 formalization (1,401 lines).
- `paper/mathoverflow_315258.tex`, `paper/mathoverflow_315258.pdf` — standalone 6-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (4 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
