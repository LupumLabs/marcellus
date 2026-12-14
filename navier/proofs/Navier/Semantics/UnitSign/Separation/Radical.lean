import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The square-free part of an integer polynomial, inside `ℤ[X]`, with distinct complex roots.

For `p : ℤ[X]` nonzero let `q` be the radical of `p` in `ℚ[X]` (product of its distinct monic
irreducible factors): square-free, hence separable over the perfect field `ℚ`, so its complex
roots are distinct. Clearing denominators and taking the primitive part gives a primitive
`g : ℤ[X]` that is a nonzero rational multiple of `q`; `g` divides `p` in `ℤ[X]` by Gauss's
lemma (`p = content * primPart`, both primitive parts compared over `ℚ`). Every complex root
`z` of `p` is a root of `g`: the minimal polynomial of `z` over `ℚ` is irreducible and divides
`p`, hence divides the radical. With `g ∣ p` in `ℤ[X]` the cofactor is a nonzero integer
polynomial of Mahler measure `≥ 1`, so `M(g) ≤ M(p)`; no coefficient bound on `g` is needed. -/

namespace Navier.Semantics.UnitSign.Separation

open Polynomial

set_option autoImplicit false

noncomputable section

/-- `g ∣ p` in `ℤ[X]`, `p ≠ 0`: `M(g) ≤ M(p)` over `ℂ`. -/
theorem mahlerMeasure_le_of_dvd {g p : ℤ[X]} (hp : p ≠ 0) (hdvd : g ∣ p) :
    (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨h, rfl⟩ := hdvd
  have hh : h ≠ 0 := right_ne_zero_of_mul hp
  rw [Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _) (one_le_mahlerMeasure_of_ne_zero hh)

/-- Square-free part in `ℤ[X]`: a divisor of `p` with distinct complex roots that keeps every
complex root of `p`. -/
theorem exists_squarefree_part {p : ℤ[X]} (hp : p ≠ 0) :
    ∃ g : ℤ[X], g ∣ p ∧ (g.map (Int.castRingHom ℂ)).roots.Nodup ∧
      ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → (g.map (Int.castRingHom ℂ)).IsRoot z := by
  classical
  set pQ := p.map (Int.castRingHom ℚ) with hpQ
  have hinjQ : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hpQ0 : pQ ≠ 0 := (Polynomial.map_ne_zero_iff hinjQ).mpr hp
  set q : ℚ[X] := UniqueFactorizationMonoid.radical pQ with hq
  have hq0 : q ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  have hqsep : q.Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  -- integer form of `q`
  obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  set gZ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb
  have h2 : gZ.map (Int.castRingHom ℚ) = C (b : ℚ) * q := by
    ext i
    have h := congrArg (fun r : ℚ[X] => r.coeff i) hbq
    simp only [coeff_map, coeff_smul, zsmul_eq_mul] at h
    rw [coeff_map, coeff_C_mul]
    exact h
  have hgZ0 : gZ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero, Int.cast_eq_zero] at h2
    exact h2.elim hb0 hq0
  set g := gZ.primPart
  have hcont0 : gZ.content ≠ 0 := (content_eq_zero_iff).not.mpr hgZ0
  have hc : (gZ.content : ℚ) ≠ 0 := by exact_mod_cast hcont0
  set u : ℚ := (gZ.content : ℚ)⁻¹ * b
  have hu : u ≠ 0 := mul_ne_zero (inv_ne_zero hc) (by exact_mod_cast hb0)
  have hgq : g.map (Int.castRingHom ℚ) = C u * q := by
    have h1 : gZ.map (Int.castRingHom ℚ) = C (gZ.content : ℚ) * g.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [eq_C_content_mul_primPart gZ]
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    have e : g.map (Int.castRingHom ℚ) =
        C (gZ.content : ℚ)⁻¹ * (C (gZ.content : ℚ) * g.map (Int.castRingHom ℚ)) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    rw [e, ← h1, h2, ← mul_assoc, ← C_mul]
  have hgprim : g.IsPrimitive := isPrimitive_primPart gZ
  -- divisibility in `ℤ[X]`
  have hgdvdQ : g.map (Int.castRingHom ℚ) ∣ pQ := by
    refine dvd_trans ⟨C u⁻¹, ?_⟩ UniqueFactorizationMonoid.radical_dvd_self
    rw [hgq, mul_comm (C u), mul_assoc, ← C_mul, mul_inv_cancel₀ hu, C_1, mul_one]
  have hpc0 : (p.content : ℚ) ≠ 0 := by exact_mod_cast (content_eq_zero_iff).not.mpr hp
  have hpQZ : pQ = C (p.content : ℚ) * p.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [hpQ, eq_C_content_mul_primPart p]
    rw [Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hpdvd : pQ ∣ p.primPart.map (Int.castRingHom ℚ) :=
    ⟨C (p.content : ℚ)⁻¹, by rw [hpQZ, mul_comm (C _), mul_assoc, ← C_mul,
      mul_inv_cancel₀ hpc0, C_1, mul_one]⟩
  have hgp : g ∣ p := by
    have h := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g p.primPart hgprim
      (isPrimitive_primPart p)).mpr (dvd_trans hgdvdQ hpdvd)
    exact dvd_trans h ⟨C p.content, by rw [mul_comm]; exact eq_C_content_mul_primPart p⟩
  -- complex roots
  have hcast : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
    RingHom.ext_int _ _
  have hgC : g.map (Int.castRingHom ℂ) = C (u : ℂ) * q.map (algebraMap ℚ ℂ) := by
    rw [hcast, ← Polynomial.map_map, hgq, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  refine ⟨g, hgp, ?_, fun z hz => ?_⟩
  · rw [hgC, roots_C_mul _ hu']
    exact nodup_roots (hqsep.map)
  · have hpz : aeval z pQ = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hpQ, Polynomial.map_map, ← hcast]
      exact hz
    have hint : IsIntegral ℚ z := (IsAlgebraic.isIntegral ⟨pQ, hpQ0, hpz⟩)
    have hmq : minpoly ℚ z ∣ q :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        hpQ0).mpr (minpoly.dvd ℚ z hpz)
    obtain ⟨k, hk⟩ := hmq
    have hqz : aeval z q = 0 := by rw [hk, aeval_mul, minpoly.aeval, zero_mul]
    rw [IsRoot, hgC, eval_mul, eval_C, eval_map_algebraMap, hqz, mul_zero]

end

end Navier.Semantics.UnitSign.Separation

/-- info: 'Navier.Semantics.UnitSign.Separation.mahlerMeasure_le_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.mahlerMeasure_le_of_dvd

/-- info: 'Navier.Semantics.UnitSign.Separation.exists_squarefree_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.exists_squarefree_part
