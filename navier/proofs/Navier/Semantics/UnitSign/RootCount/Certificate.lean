import Navier.Semantics.UnitSign.Separation
import Navier.Semantics.UnitSign.RootCount.Count

/-! The certificate height bound with the pair count kept (J6, report 10).

`p : ℤ[X]` of degree `d ≥ 1`, height `2^τ`, positive on `[0, 1]`. The landed
`certificate_height` charges the determinant factor `d^d`, as if every one of `d/2` pairs paid
`log₂ d`. With `∑_{j < t} j^2 ≤ t^3/3` and the pair count `#S` kept
(`Separation.one_le_gaps_height_count`), for every `s ≥ |S(p)|`:
`leaves ≤ 1 + s + (d - 1)(τ + log₂ (d + 1)/2) + (d/2) log₂ d + s log₂ (d/√3)`
(`certificate_height_count`). At `s = d/2` this is the landed bound minus `(d/4) log₂ 3`
(`certificate_height_sharp`). At the J3 cap `s = (τ + 5) d^(2/3)` (`certificate_height_tangent`)
the determinant contribution `(d/2) log₂ d + s (1 + log₂ (d/√3))` is
`(d/2) log₂ d + O_τ(d^(2/3) log d)`; Landau's `(d - 1) log₂ (d + 1)/2` remains, so at fixed `τ`
the whole bound is `d log₂ d + O_τ(d)`, against `(3/2) d log₂ d + O_τ(d)` for the landed one. -/

namespace Navier.Semantics.UnitSign

open Polynomial Finset Greedy Charge Separation RootCount

set_option autoImplicit false

noncomputable section

namespace RootCount

/-- `1 + log₂ (d / √3) ≥ 0` for `d ≥ 1`. -/
theorem one_add_logb_div_sqrt_three_nonneg {d : ℝ} (hd : 1 ≤ d) :
    0 ≤ 1 + Real.logb 2 (d / √3) := by
  have h3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h30 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hhalf : (2 : ℝ)⁻¹ ≤ d / √3 := by
    rw [le_div_iff₀ h30]
    linarith
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hhalf
  rw [Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
  linarith

/-- The charged roots of `p : ℤ[X]` over `ℝ` through `ℚ` and directly. -/
theorem charge_roots_map_eq (p : ℤ[X]) :
    Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      Charge.roots (p.map (Int.castRingHom ℝ)) := by
  rw [Polynomial.map_map]
  congr 2

end RootCount

/-- J6. `p : ℤ[X]` of degree `d ≥ 1`, every coefficient of absolute value `≤ 2^τ`, `p > 0` on
`[0, 1]`, and any `s` at least the number of charged roots: a valid native `Positive`
certificate with at most `1 + s + (d - 1)(τ + log₂ (d + 1)/2) + (d/2) log₂ d + s log₂ (d/√3)`
leaves. -/
theorem certificate_height_count (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) {s : ℝ}
    (hs : ((Charge.roots ((p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ))).card : ℝ) ≤ s) :
    ∃ c : Certificate, c.Valid (p.map (Int.castRingHom ℚ)) ∧ c.PositiveShape ∧
      c.degree = c.cofactor.natDegree ∧
      (c.leaves.length : ℝ) ≤ 1 + s +
        ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2) +
        p.natDegree / 2 * Real.logb 2 p.natDegree + s * Real.logb 2 (p.natDegree / √3) := by
  classical
  set d := p.natDegree with hd_def
  set pQ := p.map (Int.castRingHom ℚ)
  have hposQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u pQ := fun u hu => by
    have e : aeval u pQ = aeval u p := by
      simp only [pQ]
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
    rw [e]
    exact hpos u hu
  set pR := pQ.map (algebraMap ℚ ℝ)
  obtain ⟨c, hc, hshape, hdeg, hlen, -⟩ := certificate_charges pQ hposQ
  refine ⟨c, hc, hshape, hdeg, ?_⟩
  have hsum := sum_level_height_count p hd hτ pR (fun z hz => (charge_roots_isRoot hz).1)
  have h : (c.leaves.length : ℝ) ≤
      1 + ((∑ z ∈ Charge.roots pR, Charge.level z : ℕ) : ℝ) := by
    exact_mod_cast hlen
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := mul_le_mul_of_nonneg_right hs (one_add_logb_div_sqrt_three_nonneg hd1)
  nlinarith

/-- J6 at `s = d/2`, no root count. `p : ℤ[X]` of degree `d ≥ 1`, height `2^τ`, `p > 0` on
`[0, 1]`: at most `1 + d/2 + d log₂ d - (d/4) log₂ 3 + (d - 1)(τ + log₂ (d + 1)/2)` leaves, the
landed `certificate_height` less `(d/4) log₂ 3 ≥ 0.396 d`. -/
theorem certificate_height_sharp (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : Certificate, c.Valid (p.map (Int.castRingHom ℚ)) ∧ c.PositiveShape ∧
      c.degree = c.cofactor.natDegree ∧
      (c.leaves.length : ℝ) ≤ 1 + (p.natDegree : ℝ) / 2 +
        p.natDegree * Real.logb 2 p.natDegree - p.natDegree / 4 * Real.logb 2 3 +
          ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2) := by
  set d := p.natDegree with hd_def
  set pR := (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)
  have hRdeg : pR.natDegree = d := by
    simp only [pR]
    rw [Polynomial.map_map]
    exact natDegree_map_eq_of_injective (RingHom.injective_int _) p
  have hS2 : ((Charge.roots pR).card : ℝ) ≤ d / 2 := by
    have h : (Charge.roots pR).card ≤ pR.natDegree / 2 := charge_roots_card pR
    rw [hRdeg] at h
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : (Charge.roots pR).card * 2 ≤ d)
  obtain ⟨c, hc, hshape, hdeg, hlen⟩ := certificate_height_count p hd hτ hpos hS2
  refine ⟨c, hc, hshape, hdeg, hlen.trans (le_of_eq ?_)⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h30 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have e : Real.logb 2 ((d : ℝ) / √3) = Real.logb 2 d - Real.logb 2 3 / 2 := by
    rw [Real.logb_div hd0.ne' h30.ne']
    unfold Real.logb
    rw [Real.log_sqrt (by norm_num)]
    ring
  rw [e]
  ring

/-- J6 with the J3 cap. `p : ℤ[X]` of degree `d ≥ 1`, height `2^τ`, `p > 0` on `[0, 1]`: a
valid native `Positive` certificate with at most
`1 + s + (d - 1)(τ + log₂ (d + 1)/2) + (d/2) log₂ d + s log₂ (d/√3)` leaves,
`s = (τ + 5) d^(2/3)`. -/
theorem certificate_height_tangent (p : ℤ[X]) {τ : ℕ} (hd : 1 ≤ p.natDegree)
    (hτ : ∀ i, |p.coeff i| ≤ 2 ^ τ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : Certificate, c.Valid (p.map (Int.castRingHom ℚ)) ∧ c.PositiveShape ∧
      c.degree = c.cofactor.natDegree ∧
      (c.leaves.length : ℝ) ≤ 1 + (τ + 5) * (p.natDegree : ℝ) ^ ((2 : ℝ) / 3) +
        ((p.natDegree : ℝ) - 1) * (τ + Real.logb 2 (p.natDegree + 1) / 2) +
        p.natDegree / 2 * Real.logb 2 p.natDegree +
        (τ + 5) * (p.natDegree : ℝ) ^ ((2 : ℝ) / 3) * Real.logb 2 (p.natDegree / √3) := by
  have haeval : ∀ n : ℤ, aeval (n : ℝ) p = ((p.eval n : ℤ) : ℝ) := fun n => by
    rw [aeval_def, eval₂_eq_eval_map, eval_intCast_map, eq_intCast, Int.cast_id]
  have h0 : p.eval 0 ≠ 0 := by
    have := hpos 0 ⟨le_rfl, zero_le_one⟩
    have e := haeval 0
    push_cast at e
    rw [e] at this
    exact_mod_cast this.ne'
  have h1 : p.eval 1 ≠ 0 := by
    have := hpos 1 ⟨zero_le_one, le_rfl⟩
    have e := haeval 1
    push_cast at e
    rw [e] at this
    exact_mod_cast this.ne'
  have hs := charge_card_le_height p hd hτ h0 h1
  rw [← charge_roots_map_eq] at hs
  exact certificate_height_count p hd hτ hpos hs

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.certificate_height_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_height_count

/-- info: 'Navier.Semantics.UnitSign.certificate_height_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_height_sharp

/-- info: 'Navier.Semantics.UnitSign.certificate_height_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_height_tangent
