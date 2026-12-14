import Mhd.Bridges.HallOmission.Bound

/-! Forgetting a sign can change the entire loss even under a projection. -/

namespace Mhd.HallReversal.Omission

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallOmission
open scoped InnerProductSpace

noncomputable section

def average : PairState →L[ℂ] PairState :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[(z 0 + z 1) / 2, (z 0 + z 1) / 2]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }

theorem average_projection (z : PairState) :
    average (average z) = average z ∧ ‖average z‖ ≤ ‖z‖ := by
  have app (v : PairState) : average v = !₂[(v 0 + v 1) / 2, (v 0 + v 1) / 2] := rfl
  constructor
  · rw [app, app]
    ext i
    fin_cases i <;> simp
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [app, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h := parallelogram_law_with_norm ℂ (z 0) (z 1)
    nlinarith [sq_nonneg ‖z 0 - z 1‖]

def kept : PairState := !₂[1 / 2, 0]
def hidden : PairState := !₂[0, 1 / 2]

/-- The two signs give the same retained vector and total mass. Coupling
attains the contraction bound and omission at the smaller budget is unsound. -/
theorem phase_collision :
    ⟪kept, hidden⟫_ℂ = 0 ∧ ‖kept‖ ^ 2 = 1 / 4 ∧ ‖hidden‖ ^ 2 = 1 / 4 ∧
    ‖kept + hidden‖ ^ 2 = 1 / 2 ∧ ‖kept - hidden‖ ^ 2 = 1 / 2 ∧
    ‖average kept‖ ^ 2 = 1 / 8 ∧ ‖average hidden‖ ^ 2 = 1 / 8 ∧
    (⟪average kept, average hidden⟫_ℂ).re = 1 / 8 ∧
    ‖average (kept + hidden)‖ ^ 2 = 1 / 2 ∧ ‖average (kept - hidden)‖ ^ 2 = 0 := by
  have app (v : PairState) : average v = !₂[(v 0 + v 1) / 2, (v 0 + v 1) / 2] := rfl
  norm_num [app, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, kept, hidden]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

def split : MassRecord := ⟨16#u32, 8#u32, 4#u32⟩
def bounds (c : U32) : SurvivalBounds := ⟨0#u32, c, 8#u32⟩

/-- The false zero cross bound passes at 1/16. The correct bound needs
5/16 and the error really is 5/16 on the aligned input. -/
theorem coupling_required :
    (∃ e, certify split (bounds 0#u32) 1#u32 = ok (.Ok e) ∧
      |(‖kept + hidden‖ ^ 2 - ‖average (kept + hidden)‖ ^ 2) -
        ((e.numerator.val : ℝ) / e.denominator.val - ‖average kept‖ ^ 2)| = 5 / 16) ∧
    certify split (bounds 8#u32) 4#u32 = ok (.Err .Tolerance) ∧
    (∃ e, certify split (bounds 8#u32) 5#u32 = ok (.Ok e)) := by
  obtain ⟨_, _, _, total, _, low, _, _, survived, _⟩ := phase_collision
  refine ⟨⟨⟨split, bounds 0#u32, 1#u32, 224#u128, 512#u128⟩, rfl, ?_⟩, rfl,
    ⟨⟨split, bounds 8#u32, 5#u32, 224#u128, 512#u128⟩, rfl⟩⟩
  rw [total, low, survived]
  change |(1 / 2 - 1 / 2 : ℝ) - (↑(224 : ℕ) / ↑(512 : ℕ) - 1 / 8)| = _
  norm_num

end

end Mhd.HallReversal.Omission
