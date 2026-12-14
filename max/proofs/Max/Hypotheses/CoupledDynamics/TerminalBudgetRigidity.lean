import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Terminal-Budget Storage Rigidity

Mechanizes the general monotone storage rigidity theorem: if `S_0` is symmetric
PSD and `z^T S_0 z <= z^T H_k z -> 0`, then `S_0 z = 0` identically.
-/

namespace Max.Hypotheses.CoupledDynamics.TerminalBudgetRigidity

open Filter Topology
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- A real symmetric matrix is positive semidefinite in quadratic form. -/
def IsSymmPsd {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.transpose = S ∧ ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (S.mulVec v)

/-- For a symmetric PSD matrix `S`, `z^T S z = 0` forces `S z = 0` identically. -/
theorem psd_quad_eq_zero_imp_mulVec_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSymmPsd S) {z : Fin n → ℝ} (hz : dotProduct z (S.mulVec z) = 0) :
    S.mulVec z = 0 := by
  rcases hS with ⟨hsym, hpsd⟩
  funext i
  set w : Fin n → ℝ := S.mulVec z
  have hsym_dot : ∀ a b : Fin n → ℝ, dotProduct a (S.mulVec b) = dotProduct b (S.mulVec a) := by
    intro a b
    calc
      dotProduct a (S.mulVec b) = dotProduct (S.vecMul a) b := Matrix.dotProduct_mulVec a S b
      _ = dotProduct (S.transpose.mulVec a) b := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (S.mulVec a) b := by rw [hsym]
      _ = dotProduct b (S.mulVec a) := dotProduct_comm _ _
  -- Expand `(z + t * w)^T S (z + t * w) = 2 * t * (w^T w) + t^2 * (w^T S w) >= 0`.
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * dotProduct w w + t ^ 2 * dotProduct w (S.mulVec w) := by
    intro t
    have h := hpsd (z + t • w)
    have hexp :
        dotProduct (z + t • w) (S.mulVec (z + t • w)) =
          dotProduct z (S.mulVec z) + 2 * t * dotProduct w w +
            t ^ 2 * dotProduct w (S.mulVec w) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
      have hzw : dotProduct z (S.mulVec w) = dotProduct w w := by
        rw [hsym_dot]
      have hwz : dotProduct w (S.mulVec z) = dotProduct w w := rfl
      rw [hzw, hwz]
      ring
    rw [hexp, hz] at h
    linarith
  have hww_zero : dotProduct w w = 0 := by
    by_contra hne
    have hww_pos : 0 < dotProduct w w := by
      have hge : 0 ≤ dotProduct w w :=
        Finset.sum_nonneg fun j _ => mul_self_nonneg (w j)
      exact lt_of_le_of_ne hge (Ne.symm hne)
    set q := dotProduct w (S.mulVec w)
    have hq0 : 0 ≤ q := hpsd w
    -- Evaluate at `t = - (w^T w) / (q + 1) < 0`.
    set t := -(dotProduct w w) / (q + 1)
    have ht := hquad t
    have hq1 : 0 < q + 1 := by linarith
    have hval :
        2 * t * dotProduct w w + t ^ 2 * q =
          -(dotProduct w w) ^ 2 * (q + 2) / (q + 1) ^ 2 := by
      dsimp [t]
      field_simp [hq1.ne']
      ring
    rw [hval] at ht
    have hneg : -(dotProduct w w) ^ 2 * (q + 2) / (q + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith
      · positivity
    linarith
  have hwi_sq : w i * w i = 0 := by
    have hsum : ∑ j : Fin n, w j * w j = 0 := hww_zero
    have hle : w i * w i ≤ ∑ j : Fin n, w j * w j :=
      Finset.single_le_sum (f := fun j => w j * w j)
        (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    have hge : 0 ≤ w i * w i := mul_self_nonneg (w i)
    linarith
  exact mul_self_eq_zero.mp hwi_sq

/-- H3 refutation (Monotone Storage Rigidity): if `S_0 = c G - P_0` is symmetric
PSD and dominated along an infinite sharp continuation `z^T S_0 z <= z^T H_k z -> 0`,
then `S_0 z = 0` identically (so `P_0 z = c G z`). -/
theorem monotone_storage_rigidity {n : ℕ} {S0 : Matrix (Fin n) (Fin n) ℝ}
    {H : ℕ → Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ}
    (hS0 : IsSymmPsd S0)
    (hdom : ∀ k : ℕ, dotProduct z (S0.mulVec z) ≤ dotProduct z ((H k).mulVec z))
    (hlim : Tendsto (fun k => dotProduct z ((H k).mulVec z)) atTop (𝓝 0)) :
    S0.mulVec z = 0 := by
  have hle0 : dotProduct z (S0.mulVec z) ≤ 0 := ge_of_tendsto' hlim hdom
  have hge0 : 0 ≤ dotProduct z (S0.mulVec z) := hS0.2 z
  exact psd_quad_eq_zero_imp_mulVec_zero hS0 (le_antisymm hle0 hge0)

end

end Max.Hypotheses.CoupledDynamics.TerminalBudgetRigidity
