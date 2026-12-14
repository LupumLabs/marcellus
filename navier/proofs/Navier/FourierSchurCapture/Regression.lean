import Navier.FourierSchurCapture.Recovery

/-! and threshold controls. These test the supplied numerators.
They make no assertion about the provenance of the matrices. -/

namespace Navier.FourierSchurCapture.Regression

open Aeneas Aeneas.Std NavierFourierSchurCapture
open Navier.HomPolyCapture.Meaning.FourierSchur
open Navier.AccretiveSchurReturn

set_option autoImplicit false

/-- Three-site residuals including the first omitted site, rounded up at 10^9. -/
theorem mixed_gain :
    let p : MixedResidualSquares := ⟨1791334#u64, 10150892#u64⟩
    p.Accepted 6#u64 1#u32 250000000#u64 100000#u64 ∧
    ¬p.Accepted 6#u64 3#u32 250000000#u64 100000#u64 := by
  simp only [MixedResidualSquares.Accepted, radius_iff]
  decide

/-- The same fourteen-bit trial on a grid of 25 times 2^48. -/
def direct : DiskCaps :=
  ⟨148114532492025#u64, 8101399540535325#u64, 696840761540425#u64, 59829201185975#u64⟩

def reuse : DiskCaps := { direct with residual := 938756678773650#u64 }

theorem direct_only :
    let floor := 3448068464705536#u64
    let target := 1161084278931456#u64
    let grid : ℝ := 25 * 2 ^ 48
    direct.Accepted floor target ∧ ¬reuse.Accepted floor target ∧
    value grid floor = 49 / 100 ∧ value grid target = 33 / 200 ∧
    recovery (value grid target) (value grid floor)
      (1554109894219203 / 2 ^ 48) (269020771471795 / 2 ^ 48)
      (value grid direct.row) (value grid direct.residual) ≤ 361 := by
  simp only [DiskCaps.Accepted, defect_iff]
  refine ⟨by decide, by decide, ?_⟩
  norm_num [recovery, value, direct]

private def columns : Slice I64 :=
  ⟨[2#i64, 2#i64, 1#i64, 2#i64, (-1)#i64, (-2)#i64], by scalar_tac⟩

private def accepts (cap : U64) : Bool :=
  match hom_poly.schur.check_gram columns 3#usize 2#usize cap with
  | .ok .Ok => true
  | _ => false

/-- info: (true, false) -/
#guard_msgs in
#eval (accepts 3#u64, accepts 2#u64)

end Navier.FourierSchurCapture.Regression
