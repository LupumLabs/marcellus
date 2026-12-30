import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOrientation
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedArrival

/-! # One arriving start of each orientation on ordinary bearings

Apply the transverse height argument to the actual charge array and
the terminal field height. A fixed determinant sign singles out
at most one arriving label at a given physical terminal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedParity

open Electrostatics Level RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailNamed RayDirection RayReached RayCount
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {a : Plane} {y : Space} {b c : Fin m} {i : Fin n} {σ : Bool}

theorem opposite (s : Sample p q 0 z) (hy : y ∈ ends s)
    (good : Good p q (dir (bearing p q y))) (ab : arrives s b y) (ac : arrives s c y)
    (ne : b ≠ c) : LevelBalance.volume p q z b * LevelBalance.volume p q z c < 0 := by
  have dom := RayReached.sub s hy
  let d := dir (bearing p q y)
  let R := field p q y 0
  let f := starts (path d R) (sample d R s)
  have diff : f b ≠ f c := fun eq => ne (s.inj (congrArg RayChart.point eq))
  have tr := good y (RayAngle.position.mpr ⟨dom,rfl⟩)
  exact JointMixedOrientation.opposite (RayAngle.live _) dom.2 tr
    (JointTailNamed.hit s dom rfl ab) (JointTailNamed.hit s dom rfl ac) rfl diff

theorem unique (s : Sample p q 0 z) (hy : y ∈ ends s)
    (good : Good p q (dir (bearing p q y))) (ab : arrives s b y) (ac : arrives s c y)
    (hb : side σ (LevelBalance.volume p q z b))
    (hc : side σ (LevelBalance.volume p q z c)) : b = c := by
  by_contra ne
  apply (opposite s hy good ab ac ne).not_ge
  cases σ
  · exact (mul_pos_of_neg_of_neg (show LevelBalance.volume p q z b < 0 from hb) hc).le
  exact (mul_pos (show 0 < LevelBalance.volume p q z b from hb) hc).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedParity
