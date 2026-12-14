import Navier.Stokes3Analytic.Observation.HeatReference
import Navier.Stokes3Analytic.Reality
import Navier.Stokes3Analytic.Reference.SignedBounds

/-! Extend the positive raw-mode enclosures to the signed carrier of the heat estimate. -/

namespace Navier.Stokes3Analytic.Observation.HeatSigned

open Trace HeatReference Reference.Supplier Reference.SignedBounds

/-- Use the same enclosure at both physical modes of each positive raw index. -/
noncomputable def mirror (K : IntMatrix) (N : ℕ) (data : Mode → ℝ) (l : Mode) : ℝ :=
  ∑ m ∈ rawModes N, if l = frequency K m ∨ l = -frequency K m then data m else 0

theorem mirror_neg (K : IntMatrix) (N : ℕ) (data : Mode → ℝ) (l : Mode) :
    mirror K N data (-l) = mirror K N data l := by
  unfold mirror
  apply Finset.sum_congr rfl
  intro m _
  simp only [neg_eq_iff_eq_neg, neg_neg]
  simp only [or_comm]

theorem mirror_frequency {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (data : Mode → ℝ)
    {m : Mode} (inside : m ∈ rawModes N) : mirror K N data (frequency K m) = data m := by
  unfold mirror
  rw [Finset.sum_eq_single_of_mem m inside]
  · simp
  · intro n hn distinct
    refine if_neg (not_or.mpr ⟨?_, index_frequency_ne_neg determinant ⟨m, inside⟩ ⟨n, hn⟩⟩)
    exact fun equal => distinct (frequency_injective determinant equal).symm

/-- A sign-invariant enclosure check on positive raw modes supplies the signed check. -/
theorem on_carrier_of_positive {K : IntMatrix} {N : ℕ} {P : Mode → Prop}
    (even : ∀ l, P (-l) ↔ P l) (positive : ∀ m ∈ rawModes N, P (frequency K m)) :
    ∀ l ∈ carrier K N, P l := by
  intro l hl
  rcases Finset.mem_union.mp hl with hp | hn
  · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hp
    exact positive m m.property
  · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn
    exact (even _).mpr (positive m m.property)

theorem mirror_on_carrier {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (data : Mode → ℝ)
    {P : Mode → ℝ → Prop} (even : ∀ l a, P (-l) a ↔ P l a)
    (positive : ∀ m ∈ rawModes N, P (frequency K m) (data m)) :
    ∀ l ∈ carrier K N, P l (mirror K N data l) := by
  apply on_carrier_of_positive
  · intro l
    rw [mirror_neg, even]
  · intro m hm
    rw [mirror_frequency determinant data hm]
    exact positive m hm

/-- The signed defect cost uses exactly twice the positive order-`2*N` sum. -/
theorem cell_cost_eq_twice {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (nu h : ℝ)
    (lo hi W B E : Mode → ℝ) :
    let qlo := mirror K (2 * N) lo
    let qhi := mirror K (2 * N) hi
    let patch := mirror K (2 * N) W
    let amplitude := mirror K (2 * N) B
    let decay := mirror K (2 * N) E
    (nu * ∑ l ∈ carrier K (2 * N), patch l * qhi l * amplitude l * decay l *
      HeatDefect.cellFactor (nu * qlo l ^ 2) h) =
    nu * (2 * ∑ m ∈ rawModes (2 * N), W m * hi m * B m * E m * HeatDefect.cellFactor (nu * lo m ^ 2) h) := by
  dsimp only
  let F l := mirror K (2 * N) W l * mirror K (2 * N) hi l * mirror K (2 * N) B l *
    mirror K (2 * N) E l * HeatDefect.cellFactor (nu * (mirror K (2 * N) lo l) ^ 2) h
  have even (l : Mode) : F (-l) = F l := by simp only [F, mirror_neg]
  change (nu * ∑ l ∈ carrier K (2 * N), F l) = _
  rw [sum_carrier_eq_twice determinant even]
  congr 2
  exact Finset.sum_congr rfl fun m hm => by simp only [F, mirror_frequency determinant _ hm]

/-- Positive-mode enclosures and costs supply the signed defect premises for the heat estimate. -/
theorem defect_bounds_of_positive {K : IntMatrix} {N M : ℕ} (determinant : K.det ≠ 0)
    (phi : Fin 3 → ℚ) (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (T : ℚ) (r : Rows N M)
    (P : Patch) {lo hi W : Mode → ℝ} {B E : Fin M → Mode → ℝ} {D : ℕ → ℝ} :
    let raw := rawModes (2 * N)
    let J := carrier K (2 * N)
    let reflect := mirror K (2 * N)
    (∀ m ∈ raw, 0 ≤ lo m ∧ lo m ≤ ‖kappa L (frequency K m)‖ ∧
      ‖kappa L (frequency K m)‖ ≤ hi m ∧ ‖patchIntegral L P (frequency K m)‖ ≤ W m) →
    (∀ c : Fin M, ∀ m ∈ raw, defectCoefficientMass K phi A nu L T r c (frequency K m) ≤ B c m ∧
      Real.exp (-(nu * lo m ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ E c m) →
    (∀ c : Fin M, (nu * (2 * ∑ m ∈ raw, W m * hi m * B c m * E c m *
      HeatDefect.cellFactor (nu * lo m ^ 2) (cellWidth T M))) ≤ D c.val) →
    (∀ l ∈ J, 0 ≤ reflect lo l ∧ reflect lo l ≤ ‖kappa L l‖) ∧
    (∀ l ∈ J, ‖kappa L l‖ ≤ reflect hi l) ∧
    (∀ l ∈ J, ‖patchIntegral L P l‖ ≤ reflect W l) ∧
    (∀ c : Fin M, ∀ l ∈ J, defectCoefficientMass K phi A nu L T r c l ≤ reflect (B c) l) ∧
    (∀ c : Fin M, ∀ l ∈ J,
      Real.exp (-(nu * (reflect lo l) ^ 2 * ((T : ℝ) - (c.val + 1 : ℕ) * cellWidth T M))) ≤ reflect (E c) l) ∧
    ∀ c : Fin M, (nu * ∑ l ∈ J, reflect W l * reflect hi l * reflect (B c) l * reflect (E c) l *
      HeatDefect.cellFactor (nu * (reflect lo l) ^ 2) (cellWidth T M)) ≤ D c.val := by
  dsimp only
  intro mode_bounds cell_bounds cost
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mirror_on_carrier (N := 2 * N) (P := fun l a => 0 ≤ a ∧ a ≤ ‖kappa L l‖) determinant lo
      (fun _ _ => by rw [kappa_neg, norm_neg]) (fun m hm => ⟨(mode_bounds m hm).1, (mode_bounds m hm).2.1⟩)
  · exact mirror_on_carrier (N := 2 * N) (P := fun l a => ‖kappa L l‖ ≤ a) determinant hi
      (fun _ _ => by rw [kappa_neg, norm_neg]) (fun m hm => (mode_bounds m hm).2.2.1)
  · exact mirror_on_carrier (N := 2 * N) (P := fun l a => ‖patchIntegral L P l‖ ≤ a) determinant W
      (fun _ _ => by rw [Reality.patchIntegral_neg, Complex.norm_conj]) (fun m hm => (mode_bounds m hm).2.2.2)
  · intro c
    exact mirror_on_carrier (N := 2 * N) (P := fun l a => defectCoefficientMass K phi A nu L T r c l ≤ a)
      determinant (B c) (fun l _ => by rw [defectCoefficientMass, defectCoefficientMass,
        cell_residual_coefficient_norm_sum_neg]) (fun m hm => (cell_bounds c m hm).1)
  · intro c
    apply on_carrier_of_positive
    · intro l
      simp only [mirror_neg]
    · intro m hm
      rw [mirror_frequency determinant lo hm, mirror_frequency determinant (E c) hm]
      exact (cell_bounds c m hm).2
  · intro c
    exact (cell_cost_eq_twice (N := N) determinant nu (cellWidth T M) lo hi W (B c) (E c)).trans_le (cost c)

end Navier.Stokes3Analytic.Observation.HeatSigned

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSigned.mirror_on_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSigned.mirror_on_carrier

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSigned.cell_cost_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSigned.cell_cost_eq_twice

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSigned.defect_bounds_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSigned.defect_bounds_of_positive
