module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

namespace Mathoverflow315258

/-- The map on `R`-points induced by a morphism of affine spaces given by a tuple of multivariate
polynomials over `k`. -/
noncomputable def affineMap {k : Type} [CommSemiring k] {n m : Type} {R : Type}
    [CommSemiring R] [Algebra k R] (f : m → MvPolynomial n k) :
    (n → R) → (m → R) :=
  fun x i => MvPolynomial.aeval x (f i)

theorem target_dim_le_one_surjective (k : Type) [Field k] {n m : ℕ} (hm : m ≤ 1)
    (f : Fin m → MvPolynomial (Fin n) k)
    (hPID : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
      Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R)))
    (R : Type) [CommRing R] [Algebra k R] :
    Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R)) := by
  sorry

theorem bezout_detector_surjective_iff (k : Type) [Field k] :
    ∃ f : Fin 3 → MvPolynomial (Fin 5) k,
      (∀ (R : Type) [CommRing R] [IsDomain R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin 5 → R) → (Fin 3 → R)) ↔
          ∀ a b : R, (Ideal.span ({a, b} : Set R)).IsPrincipal) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin 5 → R) → (Fin 3 → R)) ↔
          IsPrincipalIdealRing R) := by
  sorry

theorem sharp_counterexample_every_field (k : Type) [Field k] {n m : ℕ}
    (hm : 2 ≤ m) (hn : m + 3 ≤ n) :
    ∃ f : Fin m → MvPolynomial (Fin n) k,
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R))) ∧
      ∃ (R : Type) (hR : CommRing R) (_ : @IsDomain R hR.toSemiring)
        (_ : @IsDedekindDomain R hR) (hAlg : @Algebra k R _ hR.toSemiring),
        ¬ Function.Surjective (@affineMap k _ (Fin n) (Fin m) R hR.toCommSemiring hAlg f) := by
  sorry

theorem mathoverflow_315258 :
    ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] (n m : ℕ)
      (f : Fin m → MvPolynomial (Fin n) k),
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R))) →
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsDedekindDomain R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R)))) := by
  sorry

end Mathoverflow315258

end
