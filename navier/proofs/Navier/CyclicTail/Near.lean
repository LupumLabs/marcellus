import Navier.CyclicTail.Scan
import Mathlib.Data.Nat.Sqrt

/-! Independent kernel-checked witness for all sign-reflected rows through cube six. -/

namespace Navier.CyclicTail

private instance (x w y z : ℕ) : Decidable (Inactive x w y z) := by
  unfold Inactive
  infer_instance

private instance (x w y z c : ℕ) : Decidable (Fits x w y z c) := by
  unfold Fits
  dsimp only
  infer_instance

private instance (x w y z c : ℕ) : Decidable (Covers x w y z c) := by
  unfold Covers
  infer_instance

/-- An integer square root proposes a witness. Both inequalities are checked separately. -/
private def guess (x w y z : ℕ) : ℕ :=
  if Inactive x w y z then 0 else
  let d := y*y + z*z
  let a := x*x + d
  let b := w*w + d
  let ab := a*b
  let r := (x+w)*y
  let t := (ab+1)*r*r + (a*a*a+b*b*b)*z*z
  let u := r*r + ab*z*z
  let delta := t*t - 4*ab*u*u
  let top := t*10000 + (delta*100000000).sqrt + 1
  (90000*top / (8*ab*ab*ab)).sqrt + 1

private def cost (x y z : ℕ) : ℕ :=
  guess x (inward x) y z + guess x (x+1) y z

private def check (x y z : ℕ) : Bool :=
  decide (Covers x (inward x) y z (guess x (inward x) y z)) &&
  decide (Covers x (x+1) y z (guess x (x+1) y z)) &&
  decide (cost x y z + cost y z x + cost z x y ≤ 5098)

private def scan : Bool :=
  (List.range 7).all fun x => (List.range 7).all fun y => (List.range 7).all fun z => check x y z

set_option maxHeartbeats 4000000 in
private theorem scanned : scan = true := by decide +kernel

theorem near : Near 5098 := by
  have hs := scanned
  simp only [scan, List.all_eq_true, List.mem_range, check, Bool.and_eq_true,
    decide_eq_true_eq] at hs
  have pair (x y z : ℕ) (hx : x < 7) (hy : y < 7) (hz : z < 7) :
      PairBound x y z (cost x y z) :=
    ⟨_, _, (hs x hx y hy z hz).1.1, (hs x hx y hy z hz).1.2, rfl⟩
  intro x y z hx hy hz
  exact ⟨_, _, _, pair x y z hx hy hz, pair y z x hy hz hx, pair z x y hz hx hy,
    (hs x hx y hy z hz).2⟩

end Navier.CyclicTail
