import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds.Tests

/-! A uniform explicit physical comparison for the five degree-zero schedule stages. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
open OldOptimum (Side Faces)
open Reflection (Stream square fieldCell)
open RT0Representation (faceField)
noncomputable section

private def val (r : Faces) : Side → ℝ
  | .west => r.west | .east => r.east | .south => r.south | .north => r.north

/-- Recover the remaining RT₀ face coefficients from balance. Only the lower-left
case has two free faces, where the local least-squares stationarity supplies the
second independent equation. -/
private theorem recover (i : Cell) (a : Faces) (h N : ℝ) (hN : 0 ≤ N)
    (balance : |h*a.net| ≤ 72*N)
    (prescribed : ∀ s, fixed i s → |h*val a s| ≤ 48*N) (st : stationary i a) (s : Side) :
    |h*val a s| ≤ 216*N := by
  have hn := abs_le.mp balance
  dsimp [Faces.net] at hn
  have south := abs_le.mp (prescribed .south trivial)
  fin_cases i
  · have west := abs_le.mp (prescribed .west (by unfold fixed; decide))
    have north := abs_le.mp (prescribed .north (by unfold fixed; decide))
    cases s <;> dsimp [val] at * <;> apply abs_le.mpr <;> constructor <;> linarith
  · have west := abs_le.mp (prescribed .west (by unfold fixed; decide))
    have hs := congrArg (h*·) (st rfl)
    cases s <;> dsimp [val] at * <;> apply abs_le.mpr <;> constructor <;> linarith
  · have west := abs_le.mp (prescribed .west (by unfold fixed; decide))
    have east := abs_le.mp (prescribed .east (by unfold fixed; decide))
    cases s <;> dsimp [val] at * <;> apply abs_le.mpr <;> constructor <;> linarith
  · have east := abs_le.mp (prescribed .east (by unfold fixed; decide))
    have north := abs_le.mp (prescribed .north (by unfold fixed; decide))
    cases s <;> dsimp [val] at * <;> apply abs_le.mpr <;> constructor <;> linarith
  · have west := abs_le.mp (prescribed .west (by unfold fixed; decide))
    have east := abs_le.mp (prescribed .east (by unfold fixed; decide))
    have north := abs_le.mp (prescribed .north (by unfold fixed; decide))
    cases s <;> dsimp [val] at * <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The squared-L² moment calculation gives h|divergence balance| ≤ 72 times the local
error and h|face value| ≤ 48 times that error on every prescribed edge. -/
private theorem data_bound (i : Cell) (r : Faces) (w : Stream) (hw : ZeroEdges i w) :
    let h := (square i).side
    let N := ‖faceField i r-fieldCell i w‖
    |h*r.net| ≤ 72*N ∧ ∀ s, fixed i s → |h*val r s| ≤ 48*N := by
  let h := (square i).side
  let N := ‖faceField i r-fieldCell i w‖
  have hp : 0 < h := (square i).side_pos
  have each (j : Test) (hj : active i j) :
      |h*((r.east*(sx j).v 1-r.west*(sx j).v 0)*(sy j).mean +
        (sx j).mean*(r.north*(sy j).v 1-r.south*(sy j).v 0)-
        r.net*(sx j).mean*(sy j).mean)| ≤ 2*N := by
    have m := moment_le hj r hw
    dsimp only [moment] at m
    change |h^2*_| ≤ 2*h*N at m
    rw [sq,mul_assoc,abs_mul,abs_of_pos hp] at m
    exact (le_of_mul_le_mul_left (m.trans_eq (by ring)) hp)
  have eb := abs_le.mp (each none (by intro s hs; contradiction))
  dsimp [sx,sy,Shape.v,Shape.mean] at eb
  have hn : |h*r.net| ≤ 72*N := by
    apply abs_le.mpr; constructor <;> linarith only [eb.1,eb.2]
  refine ⟨hn,?_⟩
  intro s hs
  have es := abs_le.mp (each (some s) (by rintro t he; simpa [Option.some.inj he] using hs))
  have nb := abs_le.mp hn
  cases s <;> dsimp [sx,sy,Shape.v,Shape.mean,val] at es ⊢ <;>
    apply abs_le.mpr <;> constructor <;> linarith only [es.1,es.2,nb.1,nb.2]

/-- Measured local estimate for any target minus the scheduled RT₀ repair. The stream
discrepancy is arbitrary on the free edges. The factor is independent of all coefficients. -/
theorem local_bound (i : Cell) (r : Faces) (w : Stream) (hs : stationary i r) (hw : ZeroEdges i w) :
    ‖faceField i r‖ ≤ (432:ℝ)*‖faceField i r-fieldCell i w‖ := by
  let N := ‖faceField i r-fieldCell i w‖
  let h := (square i).side
  have hN : 0 ≤ N := norm_nonneg _
  obtain ⟨hb,hf⟩ := data_bound i r w hw
  have hface (s : Side) : (h*val r s)^2 ≤ (216*N)^2 := by
    have ha := recover i r h N hN hb hf hs s
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 216*N)).mpr ha
  have w0 := hface .west
  have e0 := hface .east
  have s0 := hface .south
  have n0 := hface .north
  dsimp only [val] at w0 e0 s0 n0
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 432*N)).mp
  rw [face_norm_sq]
  change h^2*r.meanSq ≤ (432*N)^2
  dsimp [Faces.meanSq]
  nlinarith only [w0,e0,s0,n0,sq_nonneg (h*r.west-h*r.east),sq_nonneg (h*r.south-h*r.north),sq_nonneg N]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
