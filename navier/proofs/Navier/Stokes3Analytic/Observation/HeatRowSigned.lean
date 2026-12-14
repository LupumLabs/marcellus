import Navier.Stokes3Analytic.Observation.HeatRowReference
import Navier.Stokes3Analytic.Observation.HeatSigned

/-! Reflect the frozen normal row and its finite defect ledger across the Fourier signs. -/

namespace Navier.Stokes3Analytic.Observation

open Bilinear Trace

private theorem rowVisc_neg_conj (nu : ℝ) (L : Lengths) (P : Patch) (i : Fin 3) (l : Mode)
    (j : Fin 3) : rowVisc nu L P i (-l) j = starRingEnd ℂ (rowVisc nu L P i l j) := by
  simp only [rowVisc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Reality.patchIntegral_neg,
    kappa_neg, PiLp.neg_apply, Complex.ofReal_neg, map_mul, map_add, Complex.conj_I,
    Complex.conj_ofReal, Reality.sign_conj, Reality.single_conj]
  ring

private theorem rowPress_neg_conj (L : Lengths) (P : Patch) {v : Coeff} (real_v : IsReal v)
    (finite_v : InX 0 L v) (i : Fin 3) (l : Mode) (j : Fin 3) :
    rowPress L P v i (-l) j = starRingEnd ℂ (rowPress L P v i l j) := by
  let f (l m : Mode) := (patchIntegral L P (m + l) * dot L (m + l) (v m) /
    ((‖kappa L (m + l)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + l)
  have term (m : Mode) : f (-l) (-m) j = starRingEnd ℂ (f l m j) := by
    simp only [f, ← neg_add, Reality.patchIntegral_neg, dot_neg_conj (real_v m), kappaC,
      PiLp.smul_apply, smul_eq_mul, kappa_neg, norm_neg, PiLp.neg_apply,
      Complex.ofReal_neg, map_mul, map_div₀, Complex.conj_ofReal]
    ring
  have sum : (∑' m, f (-l) m j) = starRingEnd ℂ (∑' m, f l m j) := by
    rw [Complex.conj_tsum, ← (Equiv.neg Mode).tsum_eq (fun m => f (-l) m j)]
    exact tsum_congr term
  have finite (l : Mode) : Summable (f l) := rowPress_summable L P finite_v l
  have sign : starRingEnd ℂ (if i = P.axis then 2 * P.sign else 0) =
      (if i = P.axis then 2 * P.sign else 0) := by
    split_ifs <;> simp [Reality.sign_conj, show (2 : ℂ) = (1 : ℂ) + 1 by norm_num]
  change ((if i = P.axis then 2 * P.sign else 0) • ∑' m, f (-l) m) j =
    starRingEnd ℂ (((if i = P.axis then 2 * P.sign else 0) • ∑' m, f l m) j)
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, sign,
    tsum_coordinate (finite (-l)), tsum_coordinate (finite l), sum]

/-- The viscous and cross-pressure parts of the frozen row both reflect by conjugation. -/
theorem row_neg_conj (nu : ℝ) (L : Lengths) (P : Patch) {v : Coeff} (real_v : IsReal v)
    (finite_v : InX 0 L v) (i : Fin 3) (l : Mode) (j : Fin 3) :
    row nu L P v i (-l) j = starRingEnd ℂ (row nu L P v i l j) := by
  simp only [row, PiLp.add_apply, rowVisc_neg_conj, rowPress_neg_conj L P real_v finite_v, map_add]

/-- The norm of the projected frozen row is even. -/
theorem norm_leray_row_neg (nu : ℝ) (L : Lengths) (P : Patch) {v : Coeff} (real_v : IsReal v)
    (finite_v : InX 0 L v) (i : Fin 3) (l : Mode) :
    ‖leray L (-l) (row nu L P v i (-l))‖ = ‖leray L l (row nu L P v i l)‖ := by
  have projected : leray L (-l) (row nu L P v i (-l)) = conjugate (leray L l (row nu L P v i l)) := by
    ext j
    exact leray_neg_conj L (row_neg_conj nu L P real_v finite_v i l) j
  rw [projected, norm_conjugate]

namespace HeatRowSigned

open HeatReference HeatSigned HeatRowReference Reference Reference.Supplier Reference.SignedBounds

/-- The full signed normal defect cost is twice the cost on positive raw modes. -/
theorem cell_cost_eq_twice {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (nu h : ℝ)
    (lo W B E : Mode → ℝ) :
    let reflect := mirror K (2 * N)
    cellCost K N nu h (reflect lo) (reflect W) (reflect B) (reflect E) =
      2 * ∑ m ∈ rawModes (2 * N), W m * (B m * E m * HeatDefect.cellFactor (nu * lo m ^ 2) h) := by
  dsimp only
  unfold cellCost
  rw [sum_carrier_eq_twice determinant (fun l => by simp only [mirror_neg])]
  congr 1
  exact Finset.sum_congr rfl fun m hm => by simp only [mirror_frequency determinant _ hm]

/-- Positive raw-mode bounds supply the signed defect premises for the original
Hermite normal row. The multiplier checks on the full lattice are separate. -/
theorem defect_bounds_of_positive {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (T : ℚ) (r : Rows N M)
    (P : Patch) {lo : Mode → ℝ} {W B E : Fin M → Mode → ℝ} {C : ℕ → ℝ} :
    let v := reference K phi T r (T : ℝ)
    let a := row nu L P v P.axis
    let raw := rawModes (2 * N)
    let J := carrier K (2 * N)
    let reflect := mirror K (2 * N)
    (∀ m ∈ raw, 0 ≤ lo m ∧ lo m ≤ ‖kappa L (frequency K m)‖) →
    (∀ c : Fin M, ∀ m ∈ raw, ‖leray L (frequency K m) (a (frequency K m))‖ ≤ W c m) →
    (∀ c : Fin M, ∀ m ∈ raw, defectCoefficientMass K phi A nu L T r c (frequency K m) ≤ B c m) →
    (∀ c : Fin M, ∀ m ∈ raw,
      Real.exp (-(nu * lo m ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ E c m) →
    (∀ c : Fin M, 2 * ∑ m ∈ raw, W c m *
      (B c m * E c m * HeatDefect.cellFactor (nu * lo m ^ 2) (cellWidth T M)) ≤ C c.val) →
    (∀ l ∈ J, 0 ≤ reflect lo l ∧ reflect lo l ≤ ‖kappa L l‖) ∧
    (∀ c : Fin M, ∀ l ∈ J, ‖leray L l (a l)‖ ≤ reflect (W c) l) ∧
    (∀ c : Fin M, ∀ l ∈ J, defectCoefficientMass K phi A nu L T r c l ≤ reflect (B c) l) ∧
    (∀ c : Fin M, ∀ l ∈ J,
      Real.exp (-(nu * (reflect lo l) ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ reflect (E c) l) ∧
    (∀ c : Fin M, cellCost K N nu (cellWidth T M) (reflect lo) (reflect (W c))
      (reflect (B c)) (reflect (E c)) ≤ C c.val) := by
  intro v a raw J reflect mode_bounds row_bounds amplitude decay cost
  have real_v : IsReal v := reference_real K phi T r _
  have finite_v : InX 0 L v := FinitePath.inX (packet_onCarrier K N _) 0 L
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mirror_on_carrier (N := 2 * N) (P := fun l a => 0 ≤ a ∧ a ≤ ‖kappa L l‖) determinant lo
      (fun _ _ => by rw [kappa_neg, norm_neg]) mode_bounds
  · intro c
    exact mirror_on_carrier (N := 2 * N) (P := fun l b => ‖leray L l (a l)‖ ≤ b) determinant (W c)
      (fun l _ => by rw [show ‖leray L (-l) (a (-l))‖ = ‖leray L l (a l)‖ from
        norm_leray_row_neg nu L P real_v finite_v P.axis l]) (row_bounds c)
  · intro c
    exact mirror_on_carrier (N := 2 * N) (P := fun l b => defectCoefficientMass K phi A nu L T r c l ≤ b)
      determinant (B c) (fun l _ => by rw [defectCoefficientMass, defectCoefficientMass,
        cell_residual_coefficient_norm_sum_neg]) (amplitude c)
  · intro c
    apply on_carrier_of_positive
    · intro l
      simp only [reflect, mirror_neg]
    · intro m hm
      simp only [reflect, mirror_frequency determinant _ hm]
      exact decay c m hm
  · intro c
    exact (cell_cost_eq_twice (N := N) determinant nu (cellWidth T M) lo (W c) (B c) (E c)).trans_le (cost c)

end HeatRowSigned
end Navier.Stokes3Analytic.Observation

/-- info: 'Navier.Stokes3Analytic.Observation.row_neg_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.row_neg_conj

/-- info: 'Navier.Stokes3Analytic.Observation.norm_leray_row_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.norm_leray_row_neg

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowSigned.cell_cost_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowSigned.cell_cost_eq_twice

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowSigned.defect_bounds_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowSigned.defect_bounds_of_positive
