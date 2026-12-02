module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Morphisms Surjective on PID Points Need Not Be Surjective on Dedekind Domains

This file resolves MathOverflow question 315258 (posed by Zhiyu, November 13, 2018), which asks
whether a morphism `f : A^n -> A^m` of affine spaces over an algebraically closed field `k` whose
induced map on `R`-points is surjective for every principal ideal domain `R` over `k` must also
be surjective on `R`-points for every Dedekind domain `R` over `k`.

We answer the question in the negative and establish the sharp target-dimension dichotomy over
every field `k` (of arbitrary characteristic, not necessarily algebraically closed):

1. For `m <= 1`, surjectivity on `k[T]`-points yields a polynomial section and hence implies
   surjectivity on `R`-points for every commutative `k`-algebra `R` (as observed in a comment on
   the question by Will Sawin) (`Mathoverflow315258.target_dim_le_one_surjective`).
2. For `m = 3` and `n = 5`, the morphism `(x_0 x_1, x_0 x_2, x_1 x_3 + x_2 x_4)` is surjective on
   `R`-points of an integral domain `R` over `k` if and only if every two-generated ideal of `R`
   is principal, and hence on a Noetherian integral domain (in particular, any Dedekind domain)
   `R` over `k` if and only if `R` is a principal ideal domain
   (`Mathoverflow315258.bezout_detector_surjective_iff`).
3. For every `m >= 2` and `n >= m + 3`, extending the morphism `A^5 -> A^2` given by
   `(x_0 x_1 (x_1 x_3 + x_2 x_4), x_0 x_2 (x_1 x_3 + x_2 x_4))` by coordinate projections gives a
   morphism surjective on `R`-points for every principal ideal domain `R` over `k`, yet failing to
   hit a non-principal maximal ideal pair in a smooth affine elliptic Dedekind domain over `k`
   (`Y^2 = X^3 - X` when `char(k) != 2`, and `Y^2 + Y = X^3` when `char(k) = 2`)
   (`Mathoverflow315258.sharp_counterexample_every_field`,
   and `Mathoverflow315258.mathoverflow_315258`).
-/

namespace MO315258Impl

open Polynomial

/-! ## Section 1: Affine elliptic Dedekind domain in characteristic not equal to 2 -/

section OddChar

/-- The coordinate ring `k[X][Y] / (Y^2 - (X^3 - X))`, represented as pairs `(a, b)` standing for
`a(X) + b(X) Y`. -/
private structure OddCurve (k : Type) [Field k] where
  a : Polynomial k
  b : Polynomial k

namespace OddCurve

variable {k : Type} [Field k]

private lemma ext {u v : OddCurve k} (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u; cases v; simp_all

/-- The cubic polynomial `X^3 - X` over `k`. -/
private noncomputable def cubic (k : Type) [Field k] : Polynomial k :=
  X ^ 3 - X

private lemma cubic_ne_zero : (cubic k) ≠ 0 := by
  intro h
  have hc : (cubic k).coeff 3 = 0 := by rw [h, coeff_zero]
  simp [cubic, coeff_X_pow, coeff_X] at hc

private lemma natDegree_cubic : (cubic k).natDegree = 3 := by
  unfold cubic
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 3
  · rw [natDegree_X, natDegree_X_pow]
    omega

private lemma squarefree_cubic (h2 : (2 : k) ≠ 0) : Squarefree (cubic k) := by
  rw [squarefree_iff_no_irreducibles cubic_ne_zero]
  intro p hp ⟨q, hq⟩
  have hderiv : derivative (cubic k) = 3 * X ^ 2 - 1 := by
    rw [cubic, derivative_sub, derivative_X_pow, derivative_X]
    simp [map_ofNat]
  have hdvd_cub : p ∣ cubic k := ⟨p * q, by rw [hq, mul_assoc]⟩
  have hdvd_der : p ∣ (3 : Polynomial k) * X ^ 2 - 1 := by
    rw [← hderiv, hq, derivative_mul, derivative_mul]
    have hmul : (derivative p * p + p * derivative p) * q + p * p * derivative q =
        p * (2 * derivative p * q + p * derivative q) := by ring
    exact ⟨2 * derivative p * q + p * derivative q, hmul⟩
  have hdvd_2X : p ∣ C (-2 : k) * X := by
    have hlin : C (-2 : k) * X = 3 * cubic k - X * (3 * X ^ 2 - 1) := by
      simp only [cubic, map_neg, map_ofNat]
      ring
    rw [hlin]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd_cub _) (dvd_mul_of_dvd_right hdvd_der _)
  have hu_neg2 : IsUnit (C (-2 : k)) :=
    IsUnit.map C (IsUnit.mk0 (-2 : k) (neg_ne_zero.mpr h2))
  have hdvd_X : p ∣ X := (hu_neg2.dvd_mul_left).mp hdvd_2X
  have hdvd_neg1 : p ∣ (-1 : Polynomial k) := by
    have hlin : (-1 : Polynomial k) = (3 * X ^ 2 - 1) - (3 * X) * X := by ring
    rw [hlin]
    exact dvd_sub hdvd_der (dvd_mul_of_dvd_right hdvd_X _)
  exact hp.not_isUnit (isUnit_of_dvd_unit hdvd_neg1 (isUnit_one.neg))

private noncomputable instance instCommRing : CommRing (OddCurve k) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add u v := ⟨u.a + v.a, u.b + v.b⟩
  neg u := ⟨-u.a, -u.b⟩
  sub u v := ⟨u.a - v.a, u.b - v.b⟩
  nsmul n u := ⟨n • u.a, n • u.b⟩
  zsmul n u := ⟨n • u.a, n • u.b⟩
  mul u v := ⟨u.a * v.a + cubic k * (u.b * v.b), u.a * v.b + u.b * v.a⟩
  add_assoc u v w := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add u := ext (zero_add _) (zero_add _)
  add_zero u := ext (add_zero _) (add_zero _)
  nsmul_zero u := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n u := ext (succ_nsmul _ _) (succ_nsmul _ _)
  add_comm u v := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg u v := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' u := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n u := ext (SubNegMonoid.zsmul_succ' n u.a) (SubNegMonoid.zsmul_succ' n u.b)
  zsmul_neg' n u := ext (SubNegMonoid.zsmul_neg' n u.a) (SubNegMonoid.zsmul_neg' n u.b)
  neg_add_cancel u := ext (neg_add_cancel _) (neg_add_cancel _)
  left_distrib u v w :=
    ext (show u.a * (v.a + w.a) + cubic k * (u.b * (v.b + w.b)) =
        u.a * v.a + cubic k * (u.b * v.b) + (u.a * w.a + cubic k * (u.b * w.b)) by ring)
      (show u.a * (v.b + w.b) + u.b * (v.a + w.a) =
        u.a * v.b + u.b * v.a + (u.a * w.b + u.b * w.a) by ring)
  right_distrib u v w :=
    ext (show (u.a + v.a) * w.a + cubic k * ((u.b + v.b) * w.b) =
        u.a * w.a + cubic k * (u.b * w.b) + (v.a * w.a + cubic k * (v.b * w.b)) by ring)
      (show (u.a + v.a) * w.b + (u.b + v.b) * w.a =
        u.a * w.b + u.b * w.a + (v.a * w.b + v.b * w.a) by ring)
  zero_mul u :=
    ext (show 0 * u.a + cubic k * (0 * u.b) = 0 by ring) (show 0 * u.b + 0 * u.a = 0 by ring)
  mul_zero u :=
    ext (show u.a * 0 + cubic k * (u.b * 0) = 0 by ring) (show u.a * 0 + u.b * 0 = 0 by ring)
  mul_assoc u v w :=
    ext (show (u.a * v.a + cubic k * (u.b * v.b)) * w.a +
          cubic k * ((u.a * v.b + u.b * v.a) * w.b) =
        u.a * (v.a * w.a + cubic k * (v.b * w.b)) +
          cubic k * (u.b * (v.a * w.b + v.b * w.a)) by ring)
      (show (u.a * v.a + cubic k * (u.b * v.b)) * w.b + (u.a * v.b + u.b * v.a) * w.a =
        u.a * (v.a * w.b + v.b * w.a) + u.b * (v.a * w.a + cubic k * (v.b * w.b)) by ring)
  one_mul u :=
    ext (show 1 * u.a + cubic k * (0 * u.b) = u.a by ring) (show 1 * u.b + 0 * u.a = u.b by ring)
  mul_one u :=
    ext (show u.a * 1 + cubic k * (u.b * 0) = u.a by ring) (show u.a * 0 + u.b * 1 = u.b by ring)
  mul_comm u v :=
    ext (show u.a * v.a + cubic k * (u.b * v.b) = v.a * u.a + cubic k * (v.b * u.b) by ring)
      (show u.a * v.b + u.b * v.a = v.a * u.b + v.b * u.a by ring)

private lemma zero_a : (0 : OddCurve k).a = 0 := rfl
private lemma zero_b : (0 : OddCurve k).b = 0 := rfl
private lemma one_a : (1 : OddCurve k).a = 1 := rfl
private lemma one_b : (1 : OddCurve k).b = 0 := rfl
private lemma add_a (u v : OddCurve k) : (u + v).a = u.a + v.a := rfl
private lemma add_b (u v : OddCurve k) : (u + v).b = u.b + v.b := rfl
private lemma mul_a (u v : OddCurve k) :
    (u * v).a = u.a * v.a + cubic k * (u.b * v.b) := rfl
private lemma mul_b (u v : OddCurve k) :
    (u * v).b = u.a * v.b + u.b * v.a := rfl

private noncomputable def ofPoly : Polynomial k →+* OddCurve k where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_mul' p q := ext (by simp [mul_a]) (by simp [mul_b])

private lemma ofPoly_injective : Function.Injective (ofPoly (k := k)) := by
  intro p q h
  exact congr_arg OddCurve.a h

private noncomputable instance instAlgebraPoly : Algebra (Polynomial k) (OddCurve k) :=
  RingHom.toAlgebra ofPoly

private lemma algebraMap_poly_apply (p : Polynomial k) :
    algebraMap (Polynomial k) (OddCurve k) p = ⟨p, 0⟩ := rfl

private lemma smul_poly_def (p : Polynomial k) (u : OddCurve k) :
    p • u = ⟨p * u.a, p * u.b⟩ := by
  rw [Algebra.smul_def, algebraMap_poly_apply]
  exact ext (by simp [mul_a]) (by simp [mul_b])

private noncomputable instance instAlgebraField : Algebra k (OddCurve k) :=
  RingHom.toAlgebra (ofPoly.comp C)

/-- The Galois involution `(a, b) |-> (a, -b)` of `OddCurve k` over `k[X]`. -/
private noncomputable def conj : OddCurve k →+* OddCurve k where
  toFun u := ⟨u.a, -u.b⟩
  map_one' := ext rfl neg_zero
  map_zero' := ext rfl neg_zero
  map_add' u v := ext (add_a u v) (by rw [add_b, add_b, neg_add])
  map_mul' u v := ext (by simp only [mul_a]; ring) (by simp only [mul_b]; ring)

private lemma conj_ofPoly (p : Polynomial k) :
    conj (algebraMap (Polynomial k) (OddCurve k) p) =
      algebraMap (Polynomial k) (OddCurve k) p :=
  ext rfl neg_zero

/-- The norm `a^2 - (X^3 - X) b^2` from `OddCurve k` to `k[X]`. -/
private noncomputable def norm (u : OddCurve k) : Polynomial k :=
  u.a ^ 2 - cubic k * u.b ^ 2

private lemma add_conj (u : OddCurve k) :
    u + conj u = algebraMap (Polynomial k) (OddCurve k) (C 2 * u.a) :=
  ext (by simp only [add_a, conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      algebraMap_poly_apply, map_ofNat]; ring)
    (by simp [add_b, conj, algebraMap_poly_apply])

private lemma mul_conj (u : OddCurve k) :
    u * conj u = algebraMap (Polynomial k) (OddCurve k) (norm u) :=
  ext (by simp only [mul_a, conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      norm, algebraMap_poly_apply]; ring)
    (by simp only [mul_b, conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      algebraMap_poly_apply]; ring)

private lemma norm_mul (u v : OddCurve k) : norm (u * v) = norm u * norm v := by
  simp only [norm, mul_a, mul_b]
  ring

private lemma three_le_natDegree_norm {u : OddCurve k} (hb : u.b ≠ 0) :
    3 ≤ (norm u).natDegree ∧ norm u ≠ 0 := by
  have hcb_ne : cubic k * u.b ^ 2 ≠ 0 := mul_ne_zero cubic_ne_zero (pow_ne_zero 2 hb)
  have hcb_deg : (cubic k * u.b ^ 2).natDegree = 2 * u.b.natDegree + 3 := by
    rw [natDegree_mul cubic_ne_zero (pow_ne_zero 2 hb), natDegree_cubic, natDegree_pow]
    omega
  by_cases ha : u.a = 0
  · have hn : norm u = -(cubic k * u.b ^ 2) := by simp [norm, ha]
    rw [hn, natDegree_neg, hcb_deg]
    exact ⟨by omega, neg_ne_zero.mpr hcb_ne⟩
  · have ha_deg : (u.a ^ 2).natDegree = 2 * u.a.natDegree := natDegree_pow u.a 2
    have hne_deg : (u.a ^ 2).natDegree ≠ (cubic k * u.b ^ 2).natDegree := by
      rw [ha_deg, hcb_deg]; omega
    have hdeg : (norm u).natDegree = max (2 * u.a.natDegree) (2 * u.b.natDegree + 3) := by
      unfold norm
      rcases lt_or_gt_of_ne hne_deg with hlt | hgt
      · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hcb_deg]
        rw [ha_deg, hcb_deg] at hlt; omega
      · rw [natDegree_sub_eq_left_of_natDegree_lt hgt, ha_deg]
        rw [ha_deg, hcb_deg] at hgt; omega
    refine ⟨by rw [hdeg]; omega, fun h0 => ?_⟩
    rw [h0, natDegree_zero] at hdeg
    omega

private lemma norm_ne_zero {u : OddCurve k} (hu : u ≠ 0) : norm u ≠ 0 := by
  by_cases hb : u.b = 0
  · have ha : u.a ≠ 0 := fun ha => hu (ext ha hb)
    simp [norm, hb, pow_ne_zero 2 ha]
  · exact (three_le_natDegree_norm hb).2

private instance instNontrivial : Nontrivial (OddCurve k) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congr_arg OddCurve.a h)⟩⟩

private instance instNoZeroDivisors : NoZeroDivisors (OddCurve k) where
  eq_zero_or_eq_zero_of_mul_eq_zero {u v} huv := by
    by_contra h
    have hu : u ≠ 0 := fun h0 => h (Or.inl h0)
    have hv : v ≠ 0 := fun h0 => h (Or.inr h0)
    have hn : norm (u * v) ≠ 0 := by
      rw [norm_mul]
      exact mul_ne_zero (norm_ne_zero hu) (norm_ne_zero hv)
    apply hn
    rw [huv]
    simp [norm, zero_a, zero_b]

private instance instIsDomain : IsDomain (OddCurve k) :=
  NoZeroDivisors.to_isDomain _

private instance instModuleFinite : Module.Finite (Polynomial k) (OddCurve k) := by
  refine ⟨Submodule.fg_def.mpr ⟨{(1 : OddCurve k), ⟨0, 1⟩}, Set.toFinite _, ?_⟩⟩
  rw [eq_top_iff]
  intro u _
  have hu : u = u.a • (1 : OddCurve k) + u.b • (⟨0, 1⟩ : OddCurve k) :=
    ext (by simp [smul_poly_def, add_a, one_a]) (by simp [smul_poly_def, add_b, one_b])
  rw [hu]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private instance instAlgebraIsIntegral : Algebra.IsIntegral (Polynomial k) (OddCurve k) :=
  Algebra.IsIntegral.of_finite (Polynomial k) (OddCurve k)

private instance instIsNoetherianRing : IsNoetherianRing (OddCurve k) := by
  rw [isNoetherianRing_iff]
  exact isNoetherian_of_tower (Polynomial k) (inferInstance : IsNoetherian (Polynomial k) _)

private instance instDimensionLEOne : Ring.DimensionLEOne (OddCurve k) :=
  Ring.DimensionLEOne.of_isIntegral (Polynomial k) (OddCurve k)

private lemma dvd_of_isIntegral_div {p d : Polynomial k} (hd : d ≠ 0)
    (hint : IsIntegral (Polynomial k)
      (algebraMap (OddCurve k) (FractionRing (OddCurve k))
          (algebraMap (Polynomial k) (OddCurve k) p) *
        (algebraMap (OddCurve k) (FractionRing (OddCurve k))
          (algebraMap (Polynomial k) (OddCurve k) d))⁻¹)) :
    d ∣ p := by
  have hinj : Function.Injective
      ((algebraMap (OddCurve k) (FractionRing (OddCurve k))).comp
        (algebraMap (Polynomial k) (OddCurve k))) :=
    (IsFractionRing.injective (OddCurve k) (FractionRing (OddCurve k))).comp ofPoly_injective
  let liftF : FractionRing (Polynomial k) →+* FractionRing (OddCurve k) :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial k))
      (g := (algebraMap (OddCurve k) (FractionRing (OddCurve k))).comp
        (algebraMap (Polynomial k) (OddCurve k)))
      (fun y => isUnit_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero y.2 (hinj (by simpa using h0))))
  have hlift_inj : Function.Injective liftF := liftF.injective
  have hlift_alg : ∀ q : Polynomial k,
      liftF (algebraMap (Polynomial k) (FractionRing (Polynomial k)) q) =
        algebraMap (OddCurve k) (FractionRing (OddCurve k))
          (algebraMap (Polynomial k) (OddCurve k) q) :=
    fun q => IsLocalization.lift_eq _ q
  set qF : FractionRing (Polynomial k) :=
    algebraMap (Polynomial k) (FractionRing (Polynomial k)) p *
      (algebraMap (Polynomial k) (FractionRing (Polynomial k)) d)⁻¹
  have hmap : liftF qF =
      algebraMap (OddCurve k) (FractionRing (OddCurve k))
          (algebraMap (Polynomial k) (OddCurve k) p) *
        (algebraMap (OddCurve k) (FractionRing (OddCurve k))
          (algebraMap (Polynomial k) (OddCurve k) d))⁻¹ := by
    simp only [qF, map_mul, map_inv₀, hlift_alg]
  obtain ⟨P, hPmon, hPev⟩ := hint
  have hqF_int : IsIntegral (Polynomial k) qF := by
    refine ⟨P, hPmon, hlift_inj ?_⟩
    rw [map_zero, Polynomial.eval₂_def, Polynomial.sum_def, map_sum]
    rw [← hPev, ← hmap, Polynomial.eval₂_def, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hlift_alg]
    rfl
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqF_int
  have hdF : algebraMap (Polynomial k) (FractionRing (Polynomial k)) d ≠ 0 := fun h0 =>
    hd (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
      (by simpa using h0))
  have hmul : algebraMap (Polynomial k) (FractionRing (Polynomial k)) (d * r) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) p := by
    rw [map_mul, hr]
    dsimp [qF]
    rw [mul_comm, inv_mul_cancel_right₀ hdF]
  exact ⟨r, (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) hmul).symm⟩

private lemma isDedekindDomain (h2 : (2 : k) ≠ 0) : IsDedekindDomain (OddCurve k) := by
  rw [isDedekindDomain_iff (OddCurve k) (FractionRing (OddCurve k))]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro z hz
  have hzA : IsIntegral (Polynomial k) z :=
    isIntegral_trans (R := Polynomial k) (A := OddCurve k) z hz
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (OddCurve k)) z
  dsimp only at hs
  have hs_ne : (s : OddCurve k) ≠ 0 := nonZeroDivisors.ne_zero s.2
  set w : OddCurve k := x * conj (s : OddCurve k)
  set d : Polynomial k := norm (s : OddCurve k)
  have hd_ne : d ≠ 0 := norm_ne_zero hs_ne
  let iR := algebraMap (OddCurve k) (FractionRing (OddCurve k))
  let iA : Polynomial k →+* FractionRing (OddCurve k) :=
    iR.comp (algebraMap (Polynomial k) (OddCurve k))
  have hdF_ne : iA d ≠ 0 := fun h0 =>
    hd_ne (ofPoly_injective (IsFractionRing.injective (OddCurve k) (FractionRing (OddCurve k))
      (h0.trans (map_zero iA).symm)))
  have hz_eq : z = iR w * (iA d)⁻¹ := by
    have h1 : z * iR (s : OddCurve k) = iR x := by
      rw [← hs, mul_comm]
      exact IsLocalization.mk'_spec' (FractionRing (OddCurve k)) x s
    have h2' : z * iA d = iR w := by
      have hm : iA d = iR (s : OddCurve k) * iR (conj (s : OddCurve k)) := by
        simp only [iA, RingHom.comp_apply, d, ← mul_conj, map_mul]
      rw [hm, ← mul_assoc, h1, ← map_mul]
    rw [← h2', mul_inv_cancel_right₀ hdF_ne]
  have hconj_inj : Function.Injective (conj (k := k)) := by
    have hcc : ∀ u : OddCurve k, conj (conj u) = u := fun u => ext rfl (neg_neg u.b)
    intro u v h
    rw [← hcc u, ← hcc v, h]
  let conjF : FractionRing (OddCurve k) →+* FractionRing (OddCurve k) :=
    IsLocalization.lift (M := nonZeroDivisors (OddCurve k)) (g := iR.comp conj)
      (fun y => isUnit_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero y.2 (hconj_inj
          (IsFractionRing.injective (OddCurve k) (FractionRing (OddCurve k))
            (by simpa [iR] using h0)))))
  have hconjF_iR : ∀ u : OddCurve k, conjF (iR u) = iR (conj u) :=
    fun u => IsLocalization.lift_eq _ u
  have hconjF_iA : ∀ q : Polynomial k, conjF (iA q) = iA q := by
    intro q
    simp only [iA, RingHom.comp_apply, hconjF_iR, conj_ofPoly]
  have hconjz_int : IsIntegral (Polynomial k) (conjF z) := by
    obtain ⟨P, hPmon, hPev⟩ := hzA
    refine ⟨P, hPmon, ?_⟩
    have hmap : conjF (Polynomial.eval₂ iA z P) = Polynomial.eval₂ iA (conjF z) P := by
      simp only [Polynomial.eval₂_def, Polynomial.sum_def, map_sum, map_mul, map_pow, hconjF_iA]
    change Polynomial.eval₂ iA (conjF z) P = 0
    rw [← hmap]
    change conjF (Polynomial.eval₂ (algebraMap (Polynomial k) _) z P) = 0
    rw [hPev, map_zero]
  have hconjz_eq : conjF z = iR (conj w) * (iA d)⁻¹ := by
    rw [hz_eq, map_mul, map_inv₀, hconjF_iR, hconjF_iA]
  have htr_int : IsIntegral (Polynomial k) (iA (C 2 * w.a) * (iA d)⁻¹) := by
    have hsum : z + conjF z = iA (C 2 * w.a) * (iA d)⁻¹ := by
      rw [hconjz_eq, hz_eq, ← add_mul, ← map_add, add_conj]
      rfl
    rw [← hsum]
    exact hzA.add hconjz_int
  have hdvd_2wa : d ∣ C 2 * w.a := dvd_of_isIntegral_div hd_ne htr_int
  have hu2 : IsUnit (C (2 : k)) := IsUnit.map C (IsUnit.mk0 (2 : k) h2)
  obtain ⟨p, hp⟩ := hu2.dvd_mul_left.mp hdvd_2wa
  have hnm_int : IsIntegral (Polynomial k) (iA (norm w) * (iA (d ^ 2))⁻¹) := by
    have hprod : z * conjF z = iA (norm w) * (iA (d ^ 2))⁻¹ := by
      rw [hconjz_eq, hz_eq, mul_mul_mul_comm, ← map_mul, mul_conj, ← mul_inv, ← map_mul, sq]
      rfl
    rw [← hprod]
    exact hzA.mul hconjz_int
  have hdvd_nm : d ^ 2 ∣ norm w := dvd_of_isIntegral_div (pow_ne_zero 2 hd_ne) hnm_int
  have hdvd_cb : d ^ 2 ∣ cubic k * w.b ^ 2 := by
    have hrel : cubic k * w.b ^ 2 = d ^ 2 * p ^ 2 - norm w := by
      dsimp [norm]; rw [hp]; ring
    rw [hrel]
    exact dvd_sub (dvd_mul_right _ _) hdvd_nm
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.span ({d, w.b} : Set (Polynomial k)))
  change Ideal.span ({d, w.b} : Set (Polynomial k)) = Ideal.span ({g} : Set (Polynomial k)) at hg
  have hgd : g ∣ d := Ideal.mem_span_singleton.mp (by rw [← hg]; exact Ideal.subset_span (by simp))
  have hgb : g ∣ w.b :=
    Ideal.mem_span_singleton.mp (by rw [← hg]; exact Ideal.subset_span (by simp))
  obtain ⟨d₁, hd₁⟩ := hgd
  obtain ⟨b₁, hb₁⟩ := hgb
  have hg_ne : g ≠ 0 := fun h0 => hd_ne (by rw [hd₁, h0, zero_mul])
  have hg_mem : g ∈ Ideal.span ({d, w.b} : Set (Polynomial k)) := by
    rw [hg]; exact Ideal.mem_span_singleton_self g
  obtain ⟨s₁, t₁, hst⟩ := Ideal.mem_span_pair.mp hg_mem
  have hcop : IsCoprime d₁ b₁ := by
    refine ⟨s₁, t₁, mul_left_cancel₀ hg_ne ?_⟩
    calc
      g * (s₁ * d₁ + t₁ * b₁) = s₁ * (g * d₁) + t₁ * (g * b₁) := by ring
      _ = s₁ * d + t₁ * w.b := by rw [← hd₁, ← hb₁]
      _ = g * 1 := by rw [hst, mul_one]
  have hd₁_dvd : d₁ ^ 2 ∣ cubic k * b₁ ^ 2 := by
    obtain ⟨c, hc⟩ := hdvd_cb
    refine ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hg_ne) ?_⟩
    calc
      g ^ 2 * (cubic k * b₁ ^ 2) = cubic k * (g * b₁) ^ 2 := by ring
      _ = cubic k * w.b ^ 2 := by rw [← hb₁]
      _ = d ^ 2 * c := hc
      _ = (g * d₁) ^ 2 * c := by rw [hd₁]
      _ = g ^ 2 * (d₁ ^ 2 * c) := by ring
  have hd₁_cub : d₁ ^ 2 ∣ cubic k :=
    (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right hd₁_dvd
  have hd₁_unit : IsUnit d₁ := (squarefree_cubic h2) d₁ (by simpa [sq] using hd₁_cub)
  obtain ⟨u₁, hu₁⟩ := hd₁_unit
  have hdb : d ∣ w.b := ⟨↑u₁⁻¹ * b₁, by
    rw [hb₁, hd₁, ← hu₁, mul_assoc, ← mul_assoc (u₁ : Polynomial k), Units.mul_inv, one_mul]⟩
  obtain ⟨q, hq⟩ := hdb
  refine ⟨⟨p, q⟩, ?_⟩
  have hw_eq : w = algebraMap (Polynomial k) (OddCurve k) d * ⟨p, q⟩ :=
    ext (by simp [algebraMap_poly_apply, mul_a, hp]) (by simp [algebraMap_poly_apply, mul_b, hq])
  rw [hz_eq, hw_eq, map_mul]
  change iR ⟨p, q⟩ = iA d * iR ⟨p, q⟩ * (iA d)⁻¹
  rw [mul_comm (iA d), mul_inv_cancel_right₀ hdF_ne]

/-- Evaluation at `(0, 0)` on `OddCurve k`. -/
private noncomputable def evZero : OddCurve k →+* k where
  toFun u := u.a.eval 0
  map_one' := eval_one
  map_zero' := eval_zero
  map_add' _ _ := eval_add
  map_mul' u v := by
    simp only [mul_a, cubic, eval_add, eval_mul, eval_sub, eval_pow, eval_X]
    ring

private lemma maxIdeal_nonprincipal :
    ∃ a b : OddCurve k,
      (Ideal.span ({a, b} : Set (OddCurve k))).IsMaximal ∧
        ¬ (Ideal.span ({a, b} : Set (OddCurve k))).IsPrincipal := by
  refine ⟨⟨X, 0⟩, ⟨0, 1⟩, ?_, ?_⟩
  · have hsurj : Function.Surjective (evZero (k := k)) :=
      fun c => ⟨⟨C c, 0⟩, by simp [evZero]⟩
    have hker : RingHom.ker (evZero (k := k)) =
        Ideal.span ({(⟨X, 0⟩ : OddCurve k), ⟨0, 1⟩} : Set (OddCurve k)) := by
      apply le_antisymm
      · intro u hu
        have hrt : u.a.IsRoot 0 := by simpa [evZero] using hu
        have hdvd : X ∣ u.a := by simpa using dvd_iff_isRoot.mpr hrt
        obtain ⟨q, hq⟩ := hdvd
        have hu_eq : u = (⟨q, 0⟩ : OddCurve k) * ⟨X, 0⟩ + (⟨u.b, 0⟩ : OddCurve k) * ⟨0, 1⟩ :=
          ext (by simp [add_a, mul_a, hq, mul_comm]) (by simp [add_b, mul_b])
        rw [hu_eq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · simp [RingHom.mem_ker, evZero]
        · rcases Set.mem_singleton_iff.mp hu with rfl
          simp [RingHom.mem_ker, evZero]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective evZero hsurj
  · rintro ⟨g, hg⟩
    change Ideal.span ({(⟨X, 0⟩ : OddCurve k), ⟨0, 1⟩} : Set (OddCurve k)) =
      Ideal.span ({g} : Set (OddCurve k)) at hg
    have hgx : (⟨X, 0⟩ : OddCurve k) ∈ Ideal.span ({g} : Set (OddCurve k)) := by
      rw [← hg]; exact Ideal.subset_span (by simp)
    have hgy : (⟨0, 1⟩ : OddCurve k) ∈ Ideal.span ({g} : Set (OddCurve k)) := by
      rw [← hg]; exact Ideal.subset_span (by simp)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hgx
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hgy
    have hx_ne : (⟨X, 0⟩ : OddCurve k) ≠ 0 := fun h => X_ne_zero (congr_arg OddCurve.a h)
    have hg_ne : g ≠ 0 := fun h => hx_ne (by rw [hr, h, zero_mul])
    have hr_ne : r ≠ 0 := fun h => hx_ne (by rw [hr, h, mul_zero])
    have hnorm_eq : norm g * norm r = X ^ 2 := by
      rw [← norm_mul, ← hr]
      simp [norm]
    have hdeg_le : (norm g).natDegree ≤ 2 := by
      have h1 : (norm g * norm r).natDegree = 2 := by rw [hnorm_eq, natDegree_X_pow]
      rw [natDegree_mul (norm_ne_zero hg_ne) (norm_ne_zero hr_ne)] at h1
      omega
    have hgb : g.b = 0 := by
      by_contra hne
      have h3 := (three_le_natDegree_norm hne).1
      omega
    have hunit_a : g.a * s.b = 1 := by
      have hb := congr_arg OddCurve.b hs
      simpa [mul_b, hgb] using hb.symm
    have h1_mem : (1 : OddCurve k) ∈
        Ideal.span ({(⟨X, 0⟩ : OddCurve k), ⟨0, 1⟩} : Set (OddCurve k)) := by
      rw [hg, Ideal.mem_span_singleton]
      exact ⟨⟨s.b, 0⟩, ext (by simp [one_a, mul_a, hgb, hunit_a]) (by simp [one_b, mul_b, hgb])⟩
    have hev : evZero (1 : OddCurve k) = 0 := by
      have hle : Ideal.span ({(⟨X, 0⟩ : OddCurve k), ⟨0, 1⟩} : Set (OddCurve k)) ≤
          RingHom.ker (evZero (k := k)) := by
        rw [Ideal.span_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · simp [RingHom.mem_ker, evZero]
        · rcases Set.mem_singleton_iff.mp hu with rfl
          simp [RingHom.mem_ker, evZero]
      exact hle h1_mem
    simp only [map_one] at hev
    exact one_ne_zero hev

end OddCurve

end OddChar

/-! ## Section 2: Affine elliptic Dedekind domain in characteristic 2 -/

section EvenChar

/-- The coordinate ring `k[X][Y] / (Y^2 + Y - X^3)`, represented as pairs `(a, b)` standing for
`a(X) + b(X) Y`. -/
private structure EvenCurve (k : Type) [Field k] where
  a : Polynomial k
  b : Polynomial k

namespace EvenCurve

variable {k : Type} [Field k]

private lemma ext {u v : EvenCurve k} (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u; cases v; simp_all

private noncomputable instance instCommRing : CommRing (EvenCurve k) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add u v := ⟨u.a + v.a, u.b + v.b⟩
  neg u := ⟨-u.a, -u.b⟩
  sub u v := ⟨u.a - v.a, u.b - v.b⟩
  nsmul n u := ⟨n • u.a, n • u.b⟩
  zsmul n u := ⟨n • u.a, n • u.b⟩
  mul u v := ⟨u.a * v.a + X ^ 3 * (u.b * v.b), u.a * v.b + u.b * v.a - u.b * v.b⟩
  add_assoc u v w := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add u := ext (zero_add _) (zero_add _)
  add_zero u := ext (add_zero _) (add_zero _)
  nsmul_zero u := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n u := ext (succ_nsmul _ _) (succ_nsmul _ _)
  add_comm u v := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg u v := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' u := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n u := ext (SubNegMonoid.zsmul_succ' n u.a) (SubNegMonoid.zsmul_succ' n u.b)
  zsmul_neg' n u := ext (SubNegMonoid.zsmul_neg' n u.a) (SubNegMonoid.zsmul_neg' n u.b)
  neg_add_cancel u := ext (neg_add_cancel _) (neg_add_cancel _)
  left_distrib u v w :=
    ext (show u.a * (v.a + w.a) + X ^ 3 * (u.b * (v.b + w.b)) =
        u.a * v.a + X ^ 3 * (u.b * v.b) + (u.a * w.a + X ^ 3 * (u.b * w.b)) by ring)
      (show u.a * (v.b + w.b) + u.b * (v.a + w.a) - u.b * (v.b + w.b) =
        u.a * v.b + u.b * v.a - u.b * v.b + (u.a * w.b + u.b * w.a - u.b * w.b) by ring)
  right_distrib u v w :=
    ext (show (u.a + v.a) * w.a + X ^ 3 * ((u.b + v.b) * w.b) =
        u.a * w.a + X ^ 3 * (u.b * w.b) + (v.a * w.a + X ^ 3 * (v.b * w.b)) by ring)
      (show (u.a + v.a) * w.b + (u.b + v.b) * w.a - (u.b + v.b) * w.b =
        u.a * w.b + u.b * w.a - u.b * w.b + (v.a * w.b + v.b * w.a - v.b * w.b) by ring)
  zero_mul u :=
    ext (show 0 * u.a + X ^ 3 * (0 * u.b) = 0 by ring)
      (show 0 * u.b + 0 * u.a - 0 * u.b = 0 by ring)
  mul_zero u :=
    ext (show u.a * 0 + X ^ 3 * (u.b * 0) = 0 by ring)
      (show u.a * 0 + u.b * 0 - u.b * 0 = 0 by ring)
  mul_assoc u v w :=
    ext (show (u.a * v.a + X ^ 3 * (u.b * v.b)) * w.a +
          X ^ 3 * ((u.a * v.b + u.b * v.a - u.b * v.b) * w.b) =
        u.a * (v.a * w.a + X ^ 3 * (v.b * w.b)) +
          X ^ 3 * (u.b * (v.a * w.b + v.b * w.a - v.b * w.b)) by ring)
      (show (u.a * v.a + X ^ 3 * (u.b * v.b)) * w.b +
          (u.a * v.b + u.b * v.a - u.b * v.b) * w.a -
          (u.a * v.b + u.b * v.a - u.b * v.b) * w.b =
        u.a * (v.a * w.b + v.b * w.a - v.b * w.b) +
          u.b * (v.a * w.a + X ^ 3 * (v.b * w.b)) -
          u.b * (v.a * w.b + v.b * w.a - v.b * w.b) by ring)
  one_mul u :=
    ext (show 1 * u.a + X ^ 3 * (0 * u.b) = u.a by ring)
      (show 1 * u.b + 0 * u.a - 0 * u.b = u.b by ring)
  mul_one u :=
    ext (show u.a * 1 + X ^ 3 * (u.b * 0) = u.a by ring)
      (show u.a * 0 + u.b * 1 - u.b * 0 = u.b by ring)
  mul_comm u v :=
    ext (show u.a * v.a + X ^ 3 * (u.b * v.b) = v.a * u.a + X ^ 3 * (v.b * u.b) by ring)
      (show u.a * v.b + u.b * v.a - u.b * v.b = v.a * u.b + v.b * u.a - v.b * u.b by ring)

private lemma zero_a : (0 : EvenCurve k).a = 0 := rfl
private lemma zero_b : (0 : EvenCurve k).b = 0 := rfl
private lemma one_a : (1 : EvenCurve k).a = 1 := rfl
private lemma one_b : (1 : EvenCurve k).b = 0 := rfl
private lemma add_a (u v : EvenCurve k) : (u + v).a = u.a + v.a := rfl
private lemma add_b (u v : EvenCurve k) : (u + v).b = u.b + v.b := rfl
private lemma mul_a (u v : EvenCurve k) :
    (u * v).a = u.a * v.a + X ^ 3 * (u.b * v.b) := rfl
private lemma mul_b (u v : EvenCurve k) :
    (u * v).b = u.a * v.b + u.b * v.a - u.b * v.b := rfl

private noncomputable def ofPoly : Polynomial k →+* EvenCurve k where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_mul' p q := ext (by simp [mul_a]) (by simp [mul_b])

private lemma ofPoly_injective : Function.Injective (ofPoly (k := k)) := by
  intro p q h
  exact congr_arg EvenCurve.a h

private noncomputable instance instAlgebraPoly : Algebra (Polynomial k) (EvenCurve k) :=
  RingHom.toAlgebra ofPoly

private lemma algebraMap_poly_apply (p : Polynomial k) :
    algebraMap (Polynomial k) (EvenCurve k) p = ⟨p, 0⟩ := rfl

private lemma smul_poly_def (p : Polynomial k) (u : EvenCurve k) :
    p • u = ⟨p * u.a, p * u.b⟩ := by
  rw [Algebra.smul_def, algebraMap_poly_apply]
  exact ext (by simp [mul_a]) (by simp [mul_b])

private noncomputable instance instAlgebraField : Algebra k (EvenCurve k) :=
  RingHom.toAlgebra (ofPoly.comp C)

/-- The Artin-Schreier involution `Y |-> -1 - Y`, i.e. `(a, b) |-> (a - b, -b)`. -/
private noncomputable def conj : EvenCurve k →+* EvenCurve k where
  toFun u := ⟨u.a - u.b, -u.b⟩
  map_one' := ext (sub_zero _) neg_zero
  map_zero' := ext (sub_zero _) neg_zero
  map_add' u v := ext (by simp only [add_a, add_b]; ring) (by rw [add_b, add_b, neg_add])
  map_mul' u v := ext (by simp only [mul_a, mul_b]; ring) (by simp only [mul_b]; ring)

private lemma conj_ofPoly (p : Polynomial k) :
    conj (algebraMap (Polynomial k) (EvenCurve k) p) =
      algebraMap (Polynomial k) (EvenCurve k) p :=
  ext (sub_zero _) neg_zero

/-- The norm `a^2 - a b - X^3 b^2` from `EvenCurve k` to `k[X]`. -/
private noncomputable def norm (u : EvenCurve k) : Polynomial k :=
  u.a ^ 2 - u.a * u.b - X ^ 3 * u.b ^ 2

private lemma add_conj (h2 : (2 : k) = 0) (u : EvenCurve k) :
    u + conj u = algebraMap (Polynomial k) (EvenCurve k) (-u.b) := by
  have h2p : (2 : Polynomial k) = 0 := by
    rw [← map_ofNat C 2, h2, map_zero]
  refine ext ?_ (by simp [add_b, conj, algebraMap_poly_apply])
  simp only [add_a, conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, algebraMap_poly_apply]
  have hlin : u.a + (u.a - u.b) = 2 * u.a - u.b := by ring
  rw [hlin, h2p, zero_mul, zero_sub]

private lemma mul_conj (u : EvenCurve k) :
    u * conj u = algebraMap (Polynomial k) (EvenCurve k) (norm u) :=
  ext (by simp only [mul_a, conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      norm, algebraMap_poly_apply]; ring)
    (by simp only [mul_b, conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      algebraMap_poly_apply]; ring)

private lemma norm_mul (u v : EvenCurve k) : norm (u * v) = norm u * norm v := by
  simp only [norm, mul_a, mul_b]
  ring

private lemma three_le_natDegree_norm {u : EvenCurve k} (hb : u.b ≠ 0) :
    3 ≤ (norm u).natDegree ∧ norm u ≠ 0 := by
  have hx3 : (X : Polynomial k) ^ 3 ≠ 0 := pow_ne_zero 3 X_ne_zero
  have hxb_deg : (X ^ 3 * u.b ^ 2).natDegree = 2 * u.b.natDegree + 3 := by
    rw [natDegree_mul hx3 (pow_ne_zero 2 hb), natDegree_X_pow, natDegree_pow]
    omega
  by_cases ha : u.a = 0
  · have hn : norm u = -(X ^ 3 * u.b ^ 2) := by simp [norm, ha]
    rw [hn, natDegree_neg, hxb_deg]
    exact ⟨by omega, neg_ne_zero.mpr (mul_ne_zero hx3 (pow_ne_zero 2 hb))⟩
  · have ha_deg : (u.a ^ 2).natDegree = 2 * u.a.natDegree := natDegree_pow u.a 2
    have hab_deg : (u.a * u.b).natDegree = u.a.natDegree + u.b.natDegree :=
      natDegree_mul ha hb
    have hmain_deg : (u.a ^ 2 - X ^ 3 * u.b ^ 2).natDegree =
        max (2 * u.a.natDegree) (2 * u.b.natDegree + 3) := by
      have hne : (u.a ^ 2).natDegree ≠ (X ^ 3 * u.b ^ 2).natDegree := by
        rw [ha_deg, hxb_deg]; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hxb_deg]
        rw [ha_deg, hxb_deg] at hlt; omega
      · rw [natDegree_sub_eq_left_of_natDegree_lt hgt, ha_deg]
        rw [ha_deg, hxb_deg] at hgt; omega
    have hrew : norm u = (u.a ^ 2 - X ^ 3 * u.b ^ 2) - u.a * u.b := by
      dsimp [norm]; ring
    have hlt : (u.a * u.b).natDegree < (u.a ^ 2 - X ^ 3 * u.b ^ 2).natDegree := by
      rw [hab_deg, hmain_deg]; omega
    have hdeg : (norm u).natDegree = max (2 * u.a.natDegree) (2 * u.b.natDegree + 3) := by
      rw [hrew, natDegree_sub_eq_left_of_natDegree_lt hlt, hmain_deg]
    refine ⟨by rw [hdeg]; omega, fun h0 => ?_⟩
    rw [h0, natDegree_zero] at hdeg
    omega

private lemma norm_ne_zero {u : EvenCurve k} (hu : u ≠ 0) : norm u ≠ 0 := by
  by_cases hb : u.b = 0
  · have ha : u.a ≠ 0 := fun ha => hu (ext ha hb)
    simp [norm, hb, pow_ne_zero 2 ha]
  · exact (three_le_natDegree_norm hb).2

private instance instNontrivial : Nontrivial (EvenCurve k) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congr_arg EvenCurve.a h)⟩⟩

private instance instNoZeroDivisors : NoZeroDivisors (EvenCurve k) where
  eq_zero_or_eq_zero_of_mul_eq_zero {u v} huv := by
    by_contra h
    have hu : u ≠ 0 := fun h0 => h (Or.inl h0)
    have hv : v ≠ 0 := fun h0 => h (Or.inr h0)
    have hn : norm (u * v) ≠ 0 := by
      rw [norm_mul]
      exact mul_ne_zero (norm_ne_zero hu) (norm_ne_zero hv)
    apply hn
    rw [huv]
    simp [norm, zero_a, zero_b]

private instance instIsDomain : IsDomain (EvenCurve k) :=
  NoZeroDivisors.to_isDomain _

private instance instModuleFinite : Module.Finite (Polynomial k) (EvenCurve k) := by
  refine ⟨Submodule.fg_def.mpr ⟨{(1 : EvenCurve k), ⟨0, 1⟩}, Set.toFinite _, ?_⟩⟩
  rw [eq_top_iff]
  intro u _
  have hu : u = u.a • (1 : EvenCurve k) + u.b • (⟨0, 1⟩ : EvenCurve k) :=
    ext (by simp [smul_poly_def, add_a, one_a]) (by simp [smul_poly_def, add_b, one_b])
  rw [hu]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private instance instAlgebraIsIntegral : Algebra.IsIntegral (Polynomial k) (EvenCurve k) :=
  Algebra.IsIntegral.of_finite (Polynomial k) (EvenCurve k)

private instance instIsNoetherianRing : IsNoetherianRing (EvenCurve k) := by
  rw [isNoetherianRing_iff]
  exact isNoetherian_of_tower (Polynomial k) (inferInstance : IsNoetherian (Polynomial k) _)

private instance instDimensionLEOne : Ring.DimensionLEOne (EvenCurve k) :=
  Ring.DimensionLEOne.of_isIntegral (Polynomial k) (EvenCurve k)

private lemma dvd_of_isIntegral_div {p d : Polynomial k} (hd : d ≠ 0)
    (hint : IsIntegral (Polynomial k)
      (algebraMap (EvenCurve k) (FractionRing (EvenCurve k))
          (algebraMap (Polynomial k) (EvenCurve k) p) *
        (algebraMap (EvenCurve k) (FractionRing (EvenCurve k))
          (algebraMap (Polynomial k) (EvenCurve k) d))⁻¹)) :
    d ∣ p := by
  have hinj : Function.Injective
      ((algebraMap (EvenCurve k) (FractionRing (EvenCurve k))).comp
        (algebraMap (Polynomial k) (EvenCurve k))) :=
    (IsFractionRing.injective (EvenCurve k) (FractionRing (EvenCurve k))).comp ofPoly_injective
  let liftF : FractionRing (Polynomial k) →+* FractionRing (EvenCurve k) :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial k))
      (g := (algebraMap (EvenCurve k) (FractionRing (EvenCurve k))).comp
        (algebraMap (Polynomial k) (EvenCurve k)))
      (fun y => isUnit_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero y.2 (hinj (by simpa using h0))))
  have hlift_inj : Function.Injective liftF := liftF.injective
  have hlift_alg : ∀ q : Polynomial k,
      liftF (algebraMap (Polynomial k) (FractionRing (Polynomial k)) q) =
        algebraMap (EvenCurve k) (FractionRing (EvenCurve k))
          (algebraMap (Polynomial k) (EvenCurve k) q) :=
    fun q => IsLocalization.lift_eq _ q
  set qF : FractionRing (Polynomial k) :=
    algebraMap (Polynomial k) (FractionRing (Polynomial k)) p *
      (algebraMap (Polynomial k) (FractionRing (Polynomial k)) d)⁻¹
  have hmap : liftF qF =
      algebraMap (EvenCurve k) (FractionRing (EvenCurve k))
          (algebraMap (Polynomial k) (EvenCurve k) p) *
        (algebraMap (EvenCurve k) (FractionRing (EvenCurve k))
          (algebraMap (Polynomial k) (EvenCurve k) d))⁻¹ := by
    simp only [qF, map_mul, map_inv₀, hlift_alg]
  obtain ⟨P, hPmon, hPev⟩ := hint
  have hqF_int : IsIntegral (Polynomial k) qF := by
    refine ⟨P, hPmon, hlift_inj ?_⟩
    rw [map_zero, Polynomial.eval₂_def, Polynomial.sum_def, map_sum]
    rw [← hPev, ← hmap, Polynomial.eval₂_def, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hlift_alg]
    rfl
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqF_int
  have hdF : algebraMap (Polynomial k) (FractionRing (Polynomial k)) d ≠ 0 := fun h0 =>
    hd (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
      (by simpa using h0))
  have hmul : algebraMap (Polynomial k) (FractionRing (Polynomial k)) (d * r) =
      algebraMap (Polynomial k) (FractionRing (Polynomial k)) p := by
    rw [map_mul, hr]
    dsimp [qF]
    rw [mul_comm, inv_mul_cancel_right₀ hdF]
  exact ⟨r, (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)) hmul).symm⟩

private lemma isDedekindDomain (h2 : (2 : k) = 0) : IsDedekindDomain (EvenCurve k) := by
  rw [isDedekindDomain_iff (EvenCurve k) (FractionRing (EvenCurve k))]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro z hz
  have hzA : IsIntegral (Polynomial k) z :=
    isIntegral_trans (R := Polynomial k) (A := EvenCurve k) z hz
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (EvenCurve k)) z
  dsimp only at hs
  have hs_ne : (s : EvenCurve k) ≠ 0 := nonZeroDivisors.ne_zero s.2
  set w : EvenCurve k := x * conj (s : EvenCurve k)
  set d : Polynomial k := norm (s : EvenCurve k)
  have hd_ne : d ≠ 0 := norm_ne_zero hs_ne
  let iR := algebraMap (EvenCurve k) (FractionRing (EvenCurve k))
  let iA : Polynomial k →+* FractionRing (EvenCurve k) :=
    iR.comp (algebraMap (Polynomial k) (EvenCurve k))
  have hdF_ne : iA d ≠ 0 := fun h0 =>
    hd_ne (ofPoly_injective (IsFractionRing.injective (EvenCurve k) (FractionRing (EvenCurve k))
      (h0.trans (map_zero iA).symm)))
  have hz_eq : z = iR w * (iA d)⁻¹ := by
    have h1 : z * iR (s : EvenCurve k) = iR x := by
      rw [← hs, mul_comm]
      exact IsLocalization.mk'_spec' (FractionRing (EvenCurve k)) x s
    have h2' : z * iA d = iR w := by
      have hm : iA d = iR (s : EvenCurve k) * iR (conj (s : EvenCurve k)) := by
        simp only [iA, RingHom.comp_apply, d, ← mul_conj, map_mul]
      rw [hm, ← mul_assoc, h1, ← map_mul]
    rw [← h2', mul_inv_cancel_right₀ hdF_ne]
  have hconj_inj : Function.Injective (conj (k := k)) := by
    intro u v h
    have h' : (⟨u.a - u.b, -u.b⟩ : EvenCurve k) = ⟨v.a - v.b, -v.b⟩ := h
    have hbn : -u.b = -v.b := congr_arg EvenCurve.b h'
    have hb : u.b = v.b := neg_injective hbn
    have ha : u.a - u.b = v.a - v.b := congr_arg EvenCurve.a h'
    rw [hb] at ha
    exact ext (sub_left_injective ha) hb
  let conjF : FractionRing (EvenCurve k) →+* FractionRing (EvenCurve k) :=
    IsLocalization.lift (M := nonZeroDivisors (EvenCurve k)) (g := iR.comp conj)
      (fun y => isUnit_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero y.2 (hconj_inj
          (IsFractionRing.injective (EvenCurve k) (FractionRing (EvenCurve k))
            (by simpa [iR] using h0)))))
  have hconjF_iR : ∀ u : EvenCurve k, conjF (iR u) = iR (conj u) :=
    fun u => IsLocalization.lift_eq _ u
  have hconjF_iA : ∀ q : Polynomial k, conjF (iA q) = iA q := by
    intro q
    simp only [iA, RingHom.comp_apply, hconjF_iR, conj_ofPoly]
  have hconjz_int : IsIntegral (Polynomial k) (conjF z) := by
    obtain ⟨P, hPmon, hPev⟩ := hzA
    refine ⟨P, hPmon, ?_⟩
    have hmap : conjF (Polynomial.eval₂ iA z P) = Polynomial.eval₂ iA (conjF z) P := by
      simp only [Polynomial.eval₂_def, Polynomial.sum_def, map_sum, map_mul, map_pow, hconjF_iA]
    change Polynomial.eval₂ iA (conjF z) P = 0
    rw [← hmap]
    change conjF (Polynomial.eval₂ (algebraMap (Polynomial k) _) z P) = 0
    rw [hPev, map_zero]
  have hconjz_eq : conjF z = iR (conj w) * (iA d)⁻¹ := by
    rw [hz_eq, map_mul, map_inv₀, hconjF_iR, hconjF_iA]
  have htr_int : IsIntegral (Polynomial k) (iA (-w.b) * (iA d)⁻¹) := by
    have hsum : z + conjF z = iA (-w.b) * (iA d)⁻¹ := by
      rw [hconjz_eq, hz_eq, ← add_mul, ← map_add, add_conj h2]
      rfl
    rw [← hsum]
    exact hzA.add hconjz_int
  obtain ⟨q, hq⟩ := dvd_neg.mp (dvd_of_isIntegral_div hd_ne htr_int)
  have hnm_int : IsIntegral (Polynomial k) (iA (norm w) * (iA (d ^ 2))⁻¹) := by
    have hprod : z * conjF z = iA (norm w) * (iA (d ^ 2))⁻¹ := by
      rw [hconjz_eq, hz_eq, mul_mul_mul_comm, ← map_mul, mul_conj, ← mul_inv, ← map_mul, sq]
      rfl
    rw [← hprod]
    exact hzA.mul hconjz_int
  obtain ⟨r, hr⟩ := dvd_of_isIntegral_div (pow_ne_zero 2 hd_ne) hnm_int
  have hwa_int : IsIntegral (Polynomial k) (iA w.a * (iA d)⁻¹) := by
    refine ⟨X ^ 2 - C q * X - C (r + X ^ 3 * q ^ 2), ?_, ?_⟩
    · have hdeg1 : (C q * X + C (r + X ^ 3 * q ^ 2)).natDegree <
          (X ^ 2 : Polynomial (Polynomial k)).natDegree := by
        rw [natDegree_X_pow]
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
        · by_cases hq0 : q = 0
          · simp [hq0]
          · rw [natDegree_mul (C_ne_zero.mpr hq0) X_ne_zero, natDegree_C, natDegree_X]; omega
        · rw [natDegree_C]; omega
      have hrew : (X ^ 2 - C q * X - C (r + X ^ 3 * q ^ 2) : Polynomial (Polynomial k)) =
          X ^ 2 - (C q * X + C (r + X ^ 3 * q ^ 2)) := by ring
      rw [hrew]
      exact (monic_X_pow 2).sub_of_left (degree_lt_degree hdeg1)
    · simp only [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C]
      have hpoly : w.a ^ 2 - q * (w.a * d) - (r + X ^ 3 * q ^ 2) * d ^ 2 = 0 := by
        have h1 : w.a ^ 2 - w.a * (d * q) - X ^ 3 * (d * q) ^ 2 = d ^ 2 * r := by
          rw [← hq]; exact hr
        linear_combination h1
      have hmul : (iA w.a * (iA d)⁻¹) ^ 2 - iA q * (iA w.a * (iA d)⁻¹) -
          iA (r + X ^ 3 * q ^ 2) =
            iA (w.a ^ 2 - q * (w.a * d) - (r + X ^ 3 * q ^ 2) * d ^ 2) * ((iA d)⁻¹) ^ 2 := by
        simp only [map_sub, map_add, map_mul, map_pow]
        field_simp [hdF_ne]
      change (iA w.a * (iA d)⁻¹) ^ 2 - iA q * (iA w.a * (iA d)⁻¹) -
          iA (r + X ^ 3 * q ^ 2) = 0
      rw [hmul, hpoly, map_zero, zero_mul]
  obtain ⟨p, hp⟩ := dvd_of_isIntegral_div hd_ne hwa_int
  refine ⟨⟨p, q⟩, ?_⟩
  have hw_eq : w = algebraMap (Polynomial k) (EvenCurve k) d * ⟨p, q⟩ :=
    ext (by simp [algebraMap_poly_apply, mul_a, hp]) (by simp [algebraMap_poly_apply, mul_b, hq])
  rw [hz_eq, hw_eq, map_mul]
  change iR ⟨p, q⟩ = iA d * iR ⟨p, q⟩ * (iA d)⁻¹
  rw [mul_comm (iA d), mul_inv_cancel_right₀ hdF_ne]

/-- Evaluation at `(0, 0)` on `EvenCurve k`. -/
private noncomputable def evZero : EvenCurve k →+* k where
  toFun u := u.a.eval 0
  map_one' := eval_one
  map_zero' := eval_zero
  map_add' _ _ := eval_add
  map_mul' u v := by
    simp only [mul_a, eval_add, eval_mul, eval_pow, eval_X]
    ring

private lemma maxIdeal_nonprincipal :
    ∃ a b : EvenCurve k,
      (Ideal.span ({a, b} : Set (EvenCurve k))).IsMaximal ∧
        ¬ (Ideal.span ({a, b} : Set (EvenCurve k))).IsPrincipal := by
  refine ⟨⟨X, 0⟩, ⟨0, 1⟩, ?_, ?_⟩
  · have hsurj : Function.Surjective (evZero (k := k)) :=
      fun c => ⟨⟨C c, 0⟩, by simp [evZero]⟩
    have hker : RingHom.ker (evZero (k := k)) =
        Ideal.span ({(⟨X, 0⟩ : EvenCurve k), ⟨0, 1⟩} : Set (EvenCurve k)) := by
      apply le_antisymm
      · intro u hu
        have hrt : u.a.IsRoot 0 := by simpa [evZero] using hu
        have hdvd : X ∣ u.a := by simpa using dvd_iff_isRoot.mpr hrt
        obtain ⟨q, hq⟩ := hdvd
        have hu_eq : u = (⟨q, 0⟩ : EvenCurve k) * ⟨X, 0⟩ + (⟨u.b, 0⟩ : EvenCurve k) * ⟨0, 1⟩ :=
          ext (by simp [add_a, mul_a, hq, mul_comm]) (by simp [add_b, mul_b])
        rw [hu_eq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · simp [RingHom.mem_ker, evZero]
        · rcases Set.mem_singleton_iff.mp hu with rfl
          simp [RingHom.mem_ker, evZero]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective evZero hsurj
  · rintro ⟨g, hg⟩
    change Ideal.span ({(⟨X, 0⟩ : EvenCurve k), ⟨0, 1⟩} : Set (EvenCurve k)) =
      Ideal.span ({g} : Set (EvenCurve k)) at hg
    have hgx : (⟨X, 0⟩ : EvenCurve k) ∈ Ideal.span ({g} : Set (EvenCurve k)) := by
      rw [← hg]; exact Ideal.subset_span (by simp)
    have hgy : (⟨0, 1⟩ : EvenCurve k) ∈ Ideal.span ({g} : Set (EvenCurve k)) := by
      rw [← hg]; exact Ideal.subset_span (by simp)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hgx
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hgy
    have hx_ne : (⟨X, 0⟩ : EvenCurve k) ≠ 0 := fun h => X_ne_zero (congr_arg EvenCurve.a h)
    have hg_ne : g ≠ 0 := fun h => hx_ne (by rw [hr, h, zero_mul])
    have hr_ne : r ≠ 0 := fun h => hx_ne (by rw [hr, h, mul_zero])
    have hnorm_eq : norm g * norm r = X ^ 2 := by
      rw [← norm_mul, ← hr]
      simp [norm]
    have hdeg_le : (norm g).natDegree ≤ 2 := by
      have h1 : (norm g * norm r).natDegree = 2 := by rw [hnorm_eq, natDegree_X_pow]
      rw [natDegree_mul (norm_ne_zero hg_ne) (norm_ne_zero hr_ne)] at h1
      omega
    have hgb : g.b = 0 := by
      by_contra hne
      have h3 := (three_le_natDegree_norm hne).1
      omega
    have hunit_a : g.a * s.b = 1 := by
      have hb := congr_arg EvenCurve.b hs
      simpa [mul_b, hgb] using hb.symm
    have h1_mem : (1 : EvenCurve k) ∈
        Ideal.span ({(⟨X, 0⟩ : EvenCurve k), ⟨0, 1⟩} : Set (EvenCurve k)) := by
      rw [hg, Ideal.mem_span_singleton]
      exact ⟨⟨s.b, 0⟩, ext (by simp [one_a, mul_a, hgb, hunit_a]) (by simp [one_b, mul_b, hgb])⟩
    have hev : evZero (1 : EvenCurve k) = 0 := by
      have hle : Ideal.span ({(⟨X, 0⟩ : EvenCurve k), ⟨0, 1⟩} : Set (EvenCurve k)) ≤
          RingHom.ker (evZero (k := k)) := by
        rw [Ideal.span_le]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · simp [RingHom.mem_ker, evZero]
        · rcases Set.mem_singleton_iff.mp hu with rfl
          simp [RingHom.mem_ker, evZero]
      exact hle h1_mem
    simp only [map_one] at hev
    exact one_ne_zero hev

end EvenCurve

end EvenChar

/-! ## Section 3: Existence of non-PID Dedekind algebras and affine morphisms -/

/-- Every field `k` admits a Dedekind domain `k`-algebra possessing a non-principal two-generated
maximal ideal. -/
private theorem exists_dedekind_nonprincipal_max (k : Type) [Field k] :
    ∃ (R : Type) (hR : CommRing R) (_ : @IsDomain R hR.toSemiring)
      (_ : @IsDedekindDomain R hR) (_ : @Algebra k R _ hR.toSemiring) (a b : R),
      (@Ideal.span R hR.toSemiring ({a, b} : Set R)).IsMaximal ∧
        ¬ (@Ideal.span R hR.toSemiring ({a, b} : Set R)).IsPrincipal := by
  by_cases h2 : (2 : k) = 0
  · obtain ⟨a, b, hmax, hnp⟩ := EvenCurve.maxIdeal_nonprincipal (k := k)
    exact ⟨EvenCurve k, inferInstance, inferInstance, EvenCurve.isDedekindDomain h2,
      inferInstance, a, b, hmax, hnp⟩
  · obtain ⟨a, b, hmax, hnp⟩ := OddCurve.maxIdeal_nonprincipal (k := k)
    exact ⟨OddCurve k, inferInstance, inferInstance, OddCurve.isDedekindDomain h2,
      inferInstance, a, b, hmax, hnp⟩

/-- The Bezout factor identity in an integral domain: whenever `(a, b)` is principal, either
`a = b = 0` or `a = d u`, `b = d v` with `u s + v t = 1`. -/
private lemma bezout_factor {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (hp : (Ideal.span ({a, b} : Set R)).IsPrincipal) :
    (a = 0 ∧ b = 0) ∨ ∃ d u v s t : R, d * u = a ∧ d * v = b ∧ u * s + v * t = 1 := by
  obtain ⟨d, hd⟩ := hp
  change Ideal.span ({a, b} : Set R) = Ideal.span ({d} : Set R) at hd
  have ha : a ∈ Ideal.span ({d} : Set R) := by rw [← hd]; exact Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span ({d} : Set R) := by rw [← hd]; exact Ideal.subset_span (by simp)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hb
  by_cases hd0 : d = 0
  · exact Or.inl ⟨by rw [hu, hd0, zero_mul], by rw [hv, hd0, zero_mul]⟩
  · have hd_mem : d ∈ Ideal.span ({a, b} : Set R) := by
      rw [hd]; exact Ideal.mem_span_singleton_self d
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hd_mem
    refine Or.inr ⟨d, u, v, s, t, hu.symm, hv.symm, mul_left_cancel₀ hd0 ?_⟩
    calc
      d * (u * s + v * t) = s * (d * u) + t * (d * v) := by ring
      _ = s * a + t * b := by rw [← hu, ← hv]
      _ = d * 1 := by rw [hst, mul_one]

/-- The universal Bezout-detecting morphism `A^5 -> A^3`,
`(x_0, x_1, x_2, x_3, x_4) |-> (x_0 x_1, x_0 x_2, x_1 x_3 + x_2 x_4)`. -/
private noncomputable def bezoutPoly (k : Type) [CommSemiring k] :
    Fin 3 → MvPolynomial (Fin 5) k
  | ⟨0, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 1
  | ⟨1, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 2
  | ⟨2, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4

private theorem bezoutPoly_surjective_iff_twoGen (k : Type) [CommSemiring k]
    (R : Type) [CommRing R] [IsDomain R] [Algebra k R] :
    Function.Surjective (fun x : Fin 5 → R => fun i : Fin 3 =>
      MvPolynomial.aeval x (bezoutPoly k i)) ↔
      ∀ a b : R, (Ideal.span ({a, b} : Set R)).IsPrincipal := by
  constructor
  · intro hsurj a b
    let y : Fin 3 → R
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => 1
    obtain ⟨x, hx⟩ := hsurj y
    have h0 : x 0 * x 1 = a := by simpa [bezoutPoly, y] using congr_fun hx 0
    have h1 : x 0 * x 2 = b := by simpa [bezoutPoly, y] using congr_fun hx 1
    have h2 : x 1 * x 3 + x 2 * x 4 = 1 := by simpa [bezoutPoly, y] using congr_fun hx 2
    refine ⟨x 0, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro r hr
      rcases Set.mem_insert_iff.mp hr with rfl | hr
      · exact Ideal.mem_span_singleton.mpr ⟨x 1, h0.symm⟩
      · rcases Set.mem_singleton_iff.mp hr with rfl
        exact Ideal.mem_span_singleton.mpr ⟨x 2, h1.symm⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine Ideal.mem_span_pair.mpr ⟨x 3, x 4, ?_⟩
      calc
        x 3 * a + x 4 * b = x 3 * (x 0 * x 1) + x 4 * (x 0 * x 2) := by rw [h0, h1]
        _ = x 0 * (x 1 * x 3 + x 2 * x 4) := by ring
        _ = x 0 := by rw [h2, mul_one]
  · intro hprinc y
    rcases bezout_factor (hprinc (y 0) (y 1)) with ⟨hy0, hy1⟩ | ⟨d, u, v, s, t, hdu, hdv, huv⟩
    · let x : Fin 5 → R
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => 1
        | ⟨2, _⟩ => 0
        | ⟨3, _⟩ => y 2
        | ⟨4, _⟩ => 0
      refine ⟨x, funext fun i => ?_⟩
      match i with
      | ⟨0, _⟩ => simp [bezoutPoly, x, hy0]
      | ⟨1, _⟩ => simp [bezoutPoly, x, hy1]
      | ⟨2, _⟩ => simp [bezoutPoly, x]
    · let x : Fin 5 → R
        | ⟨0, _⟩ => d
        | ⟨1, _⟩ => u
        | ⟨2, _⟩ => v
        | ⟨3, _⟩ => s * y 2
        | ⟨4, _⟩ => t * y 2
      refine ⟨x, funext fun i => ?_⟩
      match i with
      | ⟨0, _⟩ => simpa [bezoutPoly, x] using hdu
      | ⟨1, _⟩ => simpa [bezoutPoly, x] using hdv
      | ⟨2, _⟩ =>
        simp only [bezoutPoly, map_add, map_mul, MvPolynomial.aeval_X, x]
        calc
          u * (s * y 2) + v * (t * y 2) = (u * s + v * t) * y 2 := by ring
          _ = y 2 := by rw [huv, one_mul]

private lemma twoGen_principal_iff_pid (R : Type) [CommRing R] [IsNoetherianRing R] :
    (∀ a b : R, (Ideal.span ({a, b} : Set R)).IsPrincipal) ↔ IsPrincipalIdealRing R := by
  constructor
  · intro h2
    refine ⟨fun I => ?_⟩
    obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I)
    rw [← hS]
    clear hS
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty, Ideal.span_empty]
      exact ⟨0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨b, hb⟩ := ih
      rw [Finset.coe_insert, Submodule.span_insert, hb, ← Submodule.span_insert]
      exact h2 a b
  · intro h
    exact fun a b => h.principal _

/-- The sharp counterexample morphism `A^n -> A^m` for any `m >= 2` and `n >= m + 3`:
`f_0(x) = x_0 x_1 (x_1 x_3 + x_2 x_4)`, `f_1(x) = x_0 x_2 (x_1 x_3 + x_2 x_4)`, and
`f_i(x) = x_{i + 3}` for `2 <= i < m`. -/
private noncomputable def sharpPoly (k : Type) [CommSemiring k] {n m : ℕ}
    (hm : 2 ≤ m) (hn : m + 3 ≤ n) (i : Fin m) : MvPolynomial (Fin n) k :=
  have h5 : 5 ≤ n := by omega
  let x0 : MvPolynomial (Fin n) k := MvPolynomial.X ⟨0, by omega⟩
  let x1 : MvPolynomial (Fin n) k := MvPolynomial.X ⟨1, by omega⟩
  let x2 : MvPolynomial (Fin n) k := MvPolynomial.X ⟨2, by omega⟩
  let x3 : MvPolynomial (Fin n) k := MvPolynomial.X ⟨3, by omega⟩
  let x4 : MvPolynomial (Fin n) k := MvPolynomial.X ⟨4, by omega⟩
  if i.1 = 0 then x0 * x1 * (x1 * x3 + x2 * x4)
  else if i.1 = 1 then x0 * x2 * (x1 * x3 + x2 * x4)
  else MvPolynomial.X ⟨i.1 + 3, by have := i.2; omega⟩

private lemma sharpPoly_surjective_of_pid (k : Type) [CommSemiring k] {n m : ℕ}
    (hm : 2 ≤ m) (hn : m + 3 ≤ n)
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R] :
    Function.Surjective (fun x : Fin n → R => fun i : Fin m =>
      MvPolynomial.aeval x (sharpPoly k hm hn i)) := by
  intro y
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hpair : ∃ d u v s t : R,
      d * u * (u * s + v * t) = y i0 ∧ d * v * (u * s + v * t) = y i1 := by
    rcases bezout_factor (IsPrincipalIdealRing.principal
      (Ideal.span ({y i0, y i1} : Set R))) with ⟨hy0, hy1⟩ | ⟨d, u, v, s, t, hdu, hdv, huv⟩
    · exact ⟨0, 0, 0, 0, 0, by simp [hy0], by simp [hy1]⟩
    · exact ⟨d, u, v, s, t, by rw [huv, mul_one, hdu], by rw [huv, mul_one, hdv]⟩
  obtain ⟨d, u, v, s, t, h0, h1⟩ := hpair
  let x : Fin n → R := fun j =>
    if j.1 = 0 then d
    else if j.1 = 1 then u
    else if j.1 = 2 then v
    else if j.1 = 3 then s
    else if j.1 = 4 then t
    else if hj : j.1 - 3 < m then y ⟨j.1 - 3, hj⟩
    else 0
  refine ⟨x, funext fun i => ?_⟩
  by_cases hi0 : i.1 = 0
  · have hieq : i = i0 := Fin.ext hi0
    subst hieq
    simpa [sharpPoly, i0, x] using h0
  · by_cases hi1 : i.1 = 1
    · have hieq : i = i1 := Fin.ext hi1
      subst hieq
      have hx0 : x ⟨0, by omega⟩ = d := rfl
      have hx1 : x ⟨1, by omega⟩ = u := rfl
      have hx2 : x ⟨2, by omega⟩ = v := rfl
      have hx3 : x ⟨3, by omega⟩ = s := rfl
      have hx4 : x ⟨4, by omega⟩ = t := rfl
      simp only [sharpPoly, i1, one_ne_zero, ↓reduceIte, map_mul, map_add,
        MvPolynomial.aeval_X, hx0, hx1, hx2, hx3, hx4]
      exact h1
    · simp only [sharpPoly, hi0, hi1, ↓reduceIte, MvPolynomial.aeval_X, x]
      have hn1 : i.1 + 3 ≠ 1 := by omega
      have hn2 : i.1 + 3 ≠ 2 := by omega
      have hn4 : i.1 + 3 ≠ 4 := by omega
      have hsub : i.1 + 3 - 3 = i.1 := by omega
      simp [hi0, hn1, hn2, hn4, hsub, i.2]

private lemma sharpPoly_not_surjective_of_max_nonprincipal (k : Type) [CommSemiring k] {n m : ℕ}
    (hm : 2 ≤ m) (hn : m + 3 ≤ n) (R : Type) [CommRing R] [Algebra k R] {a b : R}
    (hmax : (Ideal.span ({a, b} : Set R)).IsMaximal)
    (hnp : ¬ (Ideal.span ({a, b} : Set R)).IsPrincipal) :
    ¬ Function.Surjective (fun x : Fin n → R => fun i : Fin m =>
      MvPolynomial.aeval x (sharpPoly k hm hn i)) := by
  intro hsurj
  let y : Fin m → R := fun i =>
    if i.1 = 0 then a else if i.1 = 1 then b else 0
  obtain ⟨x, hx⟩ := hsurj y
  have h5 : 5 ≤ n := by omega
  let x0 : R := x ⟨0, by omega⟩
  let x1 : R := x ⟨1, by omega⟩
  let x2 : R := x ⟨2, by omega⟩
  let x3 : R := x ⟨3, by omega⟩
  let x4 : R := x ⟨4, by omega⟩
  set w : R := x1 * x3 + x2 * x4
  set e : R := x0 * w
  have ha : e * x1 = a := by
    have h := congr_fun hx ⟨0, by omega⟩
    simp only [sharpPoly, ↓reduceIte, map_mul, map_add, MvPolynomial.aeval_X, y] at h
    calc
      e * x1 = x0 * x1 * w := by dsimp [e]; ring
      _ = a := h
  have hb : e * x2 = b := by
    have h := congr_fun hx ⟨1, by omega⟩
    simp only [sharpPoly, one_ne_zero, ↓reduceIte, map_mul, map_add, MvPolynomial.aeval_X, y] at h
    calc
      e * x2 = x0 * x2 * w := by dsimp [e]; ring
      _ = b := h
  set M : Ideal R := Ideal.span ({a, b} : Set R)
  have hle : M ≤ Ideal.span ({e} : Set R) := by
    rw [Ideal.span_le]
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact Ideal.mem_span_singleton.mpr ⟨x1, ha.symm⟩
    · rcases Set.mem_singleton_iff.mp hr with rfl
      exact Ideal.mem_span_singleton.mpr ⟨x2, hb.symm⟩
  have htop : Ideal.span ({e} : Set R) = ⊤ := by
    by_contra hne
    exact hnp ⟨e, hmax.eq_of_le hne hle⟩
  have h1e : (1 : R) ∈ Ideal.span ({e} : Set R) := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1e
  have hew_mem : e * w ∈ M := by
    have hew : e * w = x3 * a + x4 * b := by
      rw [← ha, ← hb]; dsimp [e, w]; ring
    rw [hew]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have h1M : (1 : R) ∈ M := by
    have hid : (1 : R) = (x0 * r * r) * (e * w) := by
      calc
        (1 : R) = (e * r) * (e * r) := by rw [← hr, mul_one]
        _ = (x0 * r * r) * (e * w) := by dsimp [e]; ring
    rw [hid]
    exact M.mul_mem_left _ hew_mem
  exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)

private theorem target_le_one (k : Type) [Field k] {n m : ℕ} (hm : m ≤ 1)
    (f : Fin m → MvPolynomial (Fin n) k)
    (hPID : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
      Function.Surjective (fun x : Fin n → R => fun i : Fin m => MvPolynomial.aeval x (f i)))
    (R : Type) [CommRing R] [Algebra k R] :
    Function.Surjective (fun x : Fin n → R => fun i : Fin m => MvPolynomial.aeval x (f i)) := by
  intro y
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨0, funext fun i => Fin.elim0 i⟩
  · have hm1 : m = 1 := by omega
    subst hm1
    obtain ⟨g, hg⟩ := hPID (Polynomial k) (fun _ => Polynomial.X)
    have hg0 : MvPolynomial.aeval g (f 0) = Polynomial.X := congr_fun hg 0
    let x : Fin n → R := fun j => Polynomial.aeval (y 0) (g j)
    refine ⟨x, funext fun i => ?_⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    have hcomp : (Polynomial.aeval (y 0)).comp (MvPolynomial.aeval g) =
        (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] R) :=
      MvPolynomial.algHom_ext fun j => by simp [x]
    calc
      MvPolynomial.aeval x (f 0) = Polynomial.aeval (y 0) (MvPolynomial.aeval g (f 0)) := by
        rw [← hcomp]; rfl
      _ = Polynomial.aeval (y 0) Polynomial.X := by rw [hg0]
      _ = y 0 := Polynomial.aeval_X (y 0)

/-- A concrete small field (`ℚ`) whose algebraic closure lies in `Type`. -/
private theorem exists_algClosed_counterexample :
    ∃ (k : Type) (hk : Field k) (_ : @IsAlgClosed k hk) (n m : ℕ)
      (f : Fin m → @MvPolynomial (Fin n) k hk.toCommSemiring),
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
        [@Algebra k R hk.toCommSemiring _],
        Function.Surjective (fun x : Fin n → R => fun i : Fin m =>
          @MvPolynomial.aeval k R (Fin n) hk.toCommSemiring _ _ x (f i))) ∧
      ∃ (R : Type) (hR : CommRing R) (_ : @IsDomain R hR.toSemiring)
        (_ : @IsDedekindDomain R hR) (hAlg : @Algebra k R hk.toCommSemiring hR.toSemiring),
        ¬ Function.Surjective (fun x : Fin n → R => fun i : Fin m =>
          @MvPolynomial.aeval k R (Fin n) hk.toCommSemiring hR.toCommSemiring hAlg x (f i)) := by
  let K : Type := AlgebraicClosure ℚ
  have hm : (2 : ℕ) ≤ 2 := le_rfl
  have hn : (2 : ℕ) + 3 ≤ 5 := le_rfl
  obtain ⟨R, hR, hDom, hDed, hAlg, a, b, hmax, hnp⟩ := exists_dedekind_nonprincipal_max K
  refine ⟨K, inferInstance, inferInstance, 5, 2, sharpPoly K hm hn,
    fun R _ _ _ _ => sharpPoly_surjective_of_pid K hm hn R,
    R, hR, hDom, hDed, hAlg, ?_⟩
  exact @sharpPoly_not_surjective_of_max_nonprincipal K _ 5 2 hm hn R hR hAlg a b hmax hnp

end MO315258Impl

@[expose] public section

namespace Mathoverflow315258

/-- The map on `R`-points induced by a morphism of affine spaces given by a tuple of multivariate
polynomials over `k`. -/
noncomputable def affineMap {k : Type} [CommSemiring k] {n m : Type} {R : Type}
    [CommSemiring R] [Algebra k R] (f : m → MvPolynomial n k) :
    (n → R) → (m → R) :=
  fun x i => MvPolynomial.aeval x (f i)

/-- Affirmative threshold for target dimension `m <= 1`: if a morphism `A^n -> A^m` over a field
`k` is surjective on `R`-points for every principal ideal domain `R` over `k`, then it is
surjective on `R`-points for every commutative `k`-algebra `R`. -/
theorem target_dim_le_one_surjective (k : Type) [Field k] {n m : ℕ} (hm : m ≤ 1)
    (f : Fin m → MvPolynomial (Fin n) k)
    (hPID : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
      Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R)))
    (R : Type) [CommRing R] [Algebra k R] :
    Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R)) :=
  MO315258Impl.target_le_one k hm f hPID R

/-- Universal Bezout detector: over every field `k`, there exists a morphism `A^5 -> A^3` whose
map on `R`-points of an integral domain `R` over `k` is surjective if and only if every
two-generated ideal of `R` is principal, and hence on a Noetherian integral domain (in particular,
any Dedekind domain) `R` over `k` is surjective if and only if `R` is a principal ideal domain. -/
theorem bezout_detector_surjective_iff (k : Type) [Field k] :
    ∃ f : Fin 3 → MvPolynomial (Fin 5) k,
      (∀ (R : Type) [CommRing R] [IsDomain R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin 5 → R) → (Fin 3 → R)) ↔
          ∀ a b : R, (Ideal.span ({a, b} : Set R)).IsPrincipal) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin 5 → R) → (Fin 3 → R)) ↔
          IsPrincipalIdealRing R) :=
  ⟨MO315258Impl.bezoutPoly k,
    fun R _ _ _ => MO315258Impl.bezoutPoly_surjective_iff_twoGen k R,
    fun R _ _ _ _ => (MO315258Impl.bezoutPoly_surjective_iff_twoGen k R).trans
      (MO315258Impl.twoGen_principal_iff_pid R)⟩

/-- Sharp counterexample over every field `k` (of arbitrary characteristic) and every dimension
pair `(n, m)` with `m >= 2` and `n >= m + 3`: there exist a morphism `f : A^n -> A^m` over `k`
that is surjective on `R`-points for every principal ideal domain `R` over `k` and a Dedekind
domain `R` over `k` on whose `R`-points `f` fails to be surjective. -/
theorem sharp_counterexample_every_field (k : Type) [Field k] {n m : ℕ}
    (hm : 2 ≤ m) (hn : m + 3 ≤ n) :
    ∃ f : Fin m → MvPolynomial (Fin n) k,
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R))) ∧
      ∃ (R : Type) (hR : CommRing R) (_ : @IsDomain R hR.toSemiring)
        (_ : @IsDedekindDomain R hR) (hAlg : @Algebra k R _ hR.toSemiring),
        ¬ Function.Surjective (@affineMap k _ (Fin n) (Fin m) R hR.toCommSemiring hAlg f) := by
  obtain ⟨R, hR, hDom, hDed, hAlg, a, b, hmax, hnp⟩ :=
    MO315258Impl.exists_dedekind_nonprincipal_max k
  exact ⟨MO315258Impl.sharpPoly k hm hn,
    fun R _ _ _ _ => MO315258Impl.sharpPoly_surjective_of_pid k hm hn R,
    R, hR, hDom, hDed, hAlg,
    @MO315258Impl.sharpPoly_not_surjective_of_max_nonprincipal k _ n m hm hn R hR hAlg a b
      hmax hnp⟩

/-- Negative resolution of MathOverflow 315258 (Zhiyu, 2018): a morphism of affine spaces over an
algebraically closed field that is surjective on `R`-points for every principal ideal domain `R`
over `k` need not be surjective on `R`-points for every Dedekind domain `R` over `k`. -/
theorem mathoverflow_315258 :
    ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] (n m : ℕ)
      (f : Fin m → MvPolynomial (Fin n) k),
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R))) →
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsDedekindDomain R] [Algebra k R],
        Function.Surjective (affineMap f : (Fin n → R) → (Fin m → R)))) := by
  intro h
  obtain ⟨k, hk, halg, n, m, f, hPID, R, hR, hDom, hDed, hAlg, hnot⟩ :=
    MO315258Impl.exists_algClosed_counterexample
  exact hnot (@h k hk halg n m f hPID R hR hDom hDed hAlg)

end Mathoverflow315258

set_option linter.hashCommand false in
/--
info: 'Mathoverflow315258.target_dim_le_one_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow315258.target_dim_le_one_surjective

set_option linter.hashCommand false in
/--
info: 'Mathoverflow315258.bezout_detector_surjective_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow315258.bezout_detector_surjective_iff

set_option linter.hashCommand false in
/--
info: 'Mathoverflow315258.sharp_counterexample_every_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow315258.sharp_counterexample_every_field

set_option linter.hashCommand false in
/--
info: 'Mathoverflow315258.mathoverflow_315258' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow315258.mathoverflow_315258

end
