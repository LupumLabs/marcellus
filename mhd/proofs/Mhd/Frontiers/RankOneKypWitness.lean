import Mhd.Frontiers.RankOneKypPencilEntries

/-! Transfer grid rounding bounds to strict normalized feasibility. -/

namespace Mhd.RankOneKypWitness

open Matrix RankOneKypTraceGap

/-- The sum of separately rounded-down terms is within one grid unit per term. -/
theorem sum_floor_error {n : ℕ} {grid : Fin n → ℤ} {terms : Fin n → ℝ} {q : ℝ}
    (hfloor : ∀ k, (grid k : ℝ) ≤ q * terms k ∧ q * terms k < (grid k : ℝ) + 1) :
    |(∑ k, (grid k : ℝ)) - q * ∑ k, terms k| ≤ (n : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, abs_le]
  constructor
  · calc
      -(n : ℝ) = ∑ _ : Fin n, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by linarith only [(hfloor k).2]
  · exact (Finset.sum_nonpos fun k _ => sub_nonpos.mpr (hfloor k).1).trans (Nat.cast_nonneg n)

/-- A shifted grid matrix is strictly positive definite and entrywise within `e` grid units
of the exact target scaled by `q`. -/
def GridCheck (G B : Mat4 ℝ) (q e : ℝ) : Prop :=
  (G - (4 * e) • 1).PosDef ∧ ∀ i j, |G i j - q * B i j| ≤ e

/-- A symmetric matrix with the safety shift already applied only needs the ten upper-triangle
entry bounds. -/
theorem GridCheck.of_shifted_upper_triangle {A B : Mat4 ℝ} {q e : ℝ}
    (hA : A.PosDef) (hB : B.IsSymm)
    (herr : ∀ i j, i ≤ j → |A i j + (4 * e) * (1 : Mat4 ℝ) i j - q * B i j| ≤ e) :
    GridCheck (A + (4 * e) • 1) B q e := by
  have hG := (isHermitian_iff_isSymm.mp hA.isHermitian).add (isSymm_one.smul (4 * e))
  have hu (i j : Fin 4) (hij : i ≤ j) :
      |(A + (4 * e) • 1) i j - q * B i j| ≤ e := by
    simpa only [add_apply, smul_apply, smul_eq_mul] using herr i j hij
  refine ⟨by simpa using hA, fun i j => ?_⟩
  obtain hij | hji := le_total i j
  · exact hu i j hij
  · rw [hG.apply j i, hB.apply j i]
    exact hu j i hji

/-- Soundness of a grid check at any positive scale. -/
theorem posDef_of_grid_entry_error {G B : Mat4 ℝ} {q e : ℝ} (hq : 0 < q)
    (hB : B.IsSymm) (hG : GridCheck G B q e) : B.PosDef := by
  have hs : (q • B).PosDef :=
    posDef_of_entry_error (hB.smul q) hG.1 (by simpa only [smul_apply, smul_eq_mul] using hG.2)
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hB)
  intro x hx
  have h := hs.dotProduct_mulVec_pos hx
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left hq).mp h

/-- One rounded term for each storage entry and six for each endpoint entry certify
strict normalized feasibility. -/
theorem strictFeasible_of_grid {U Glower Gupper Gw Gv : Mat4 ℝ} {a b W ρ t margin q : ℝ}
    (hU : U.IsSymm) (ht : 1 < t) (ht' : t < 4 / 3) (hW : 0 < W)
    (hρ : 1 < ρ) (hρ' : ρ < 7 / 5) (hm : 0 < margin) (hq : 0 < q)
    (hlower : GridCheck Glower (U - (1 / 2 : ℝ) • 1) q 1)
    (hupper : GridCheck Gupper ((2 : ℝ) • 1 - U) q 1)
    (hw : GridCheck Gw (pencil U a b W t - margin • 1) q 6)
    (hv : GridCheck Gv (pencil U a b (W * ρ) t - margin • 1) q 6) :
    StrictFeasible U a b W ρ t margin where
  symmetric := hU
  t_lower := ht
  t_upper := ht'
  w_pos := hW
  rho_lower := hρ
  rho_upper := hρ'
  margin_pos := hm
  storage_lower := posDef_of_grid_entry_error hq (hU.sub (isSymm_one.smul _)) hlower
  storage_upper := posDef_of_grid_entry_error hq ((isSymm_one.smul _).sub hU) hupper
  pencil_w := posDef_of_grid_entry_error hq ((pencil_isSymm hU ..).sub (isSymm_one.smul _)) hw
  pencil_v := posDef_of_grid_entry_error hq ((pencil_isSymm hU ..).sub (isSymm_one.smul _)) hv

end Mhd.RankOneKypWitness
