import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakUpper

/-! # A lower pivot on the same strip at smaller tolerance

Use half the minimum reference separation s, with all source distances
at most two throughout the zone. This gives an explicit positive local
rate before the two geometric parameters shrink. The field depth uses
twice the local comparison price. Every global floor for the perturbed
array then works on the whole strip, including singular limits.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakFloor

open Electrostatics BranchPairsData BranchCircleInverse BranchPairsRayWeakRoom
open BranchPairsRayWeakStrip BranchPairsRayBasin BranchPairsRayWeakUpper
open PolyMax.Diagonal RayRationalFrame RayShiftPivot RayRationalField
open PolyMax.Resolution.SplitScale (gap nearest)
open Conditioned (slope)
open Finset

set_option autoImplicit false
noncomputable section

variable {m n e d : ℕ} {a : Data (N m)} {x : Space} {f : Chart (N m)}
  {s R h δ τ : ℝ}

def baseRate (n : ℕ) (s R : ℝ) := min 1 (s / (4096*n*RayShiftGrid.price n*(R+4)))
def rate (n : ℕ) (s : ℝ) := JointWeakNear.weight n (baseRate n s 2)
def bill (n : ℕ) (s : ℝ) (d : ℕ) := 2^(d+1) / rate n s

theorem base_pos [NeZero n] (sp : 0 < s) (rp : 0 < R) : 0 < baseRate n s R := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have pp := RayShiftChoice.paid n
  unfold baseRate
  positivity

theorem positive [NeZero n] (sp : 0 < s) : 0 < rate n s :=
  JointWeakNear.pos (base_pos sp (by norm_num))

theorem fits (rp : 0 < R) (room : Room s (a,x)) :
    JointWeakNear.FitsBase a.1 R (baseRate (N m) s R) := by
  rintro ⟨k,i,j⟩
  by_cases e : i = j
  · simp only [JointWeakNear.base,e,if_true]
    exact min_le_left _ _
  simp only [JointWeakNear.base,if_neg e]
  have bound (l) : dist (a.1 k) (a.1 l) ≤ 4 := by
    have tri := dist_triangle (a.1 k) x (a.1 l)
    rw [dist_comm _ x] at tri
    have left : dist x (a.1 k) ≤ 2 := room.near k
    have right : dist x (a.1 l) ≤ 2 := room.near l
    linarith
  have hi := max_le (bound i) (bound j)
  have lo := dist_nonneg.trans (le_max_left (dist (a.1 k) (a.1 i)) (dist (a.1 k) (a.1 j)))
  have pp := RayShiftChoice.paid (N m)
  have np : (0:ℝ) < N m := by exact_mod_cast NeZero.pos (N m)
  apply (min_le_right _ _).trans
  exact (div_le_div_of_nonneg_right (room.apart i j e) (by positivity)).trans
    (div_le_div_of_nonneg_left dist_nonneg (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

theorem lower (sp : 0 < s) (room : Room s (a,x)) {k : Key (N m)}
    (ready : Ready a.1 a.2 k x) (choice : RayShiftChoice.Chosen a.1 k.1 x (shift k)) :
    rate (N m) s * (gap a.1 x * slope a.1 a.2 x) ≤ pivot a.1 a.2 k x :=
  JointWeakNear.near ready choice (base_pos sp (by norm_num)) (fits (by norm_num) room)
    ((nearest a.1 x 0).trans (room.near 0))

theorem scale (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (inside : x ∈ zone m h) :
    2^(d+1) * ‖field a.1 a.2 x‖ < rate (N m) s * (gap a.1 x * slope a.1 a.2 x) := by
  obtain ⟨_,b⟩ := test.1.2
  have lo : 2^(d+1) / rate (N m) s * ‖field a.1 a.2 x‖ < _ := (b.low x inside).unsigned
  rw [div_mul_eq_mul_div,div_lt_iff₀ (positive sp),mul_comm _ (rate (N m) s)] at lo
  exact lo

theorem clear (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (inside : x ∈ zone m h) (floor : JointWeakFloor.Floor a.1 a.2 τ) :
    x ∉ JointWeak.weak a.1 a.2 τ d := by
  rintro ⟨f,fit,dim⟩
  obtain ⟨k,ready,rfl,choice,lo⟩ := JointWeakFloor.select floor fit
  have high := (max_eq ready).trans_le (dim k.2.1 k.2.2.1)
  have strong := (scale sp test inside).trans_le (lower sp (test.2 x inside).2 ready choice)
  have little : 2^d * field a.1 a.2 x 0 ≤ 2^d * ‖field a.1 a.2 x‖ :=
    mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (PiLp.norm_apply_le _ _))
      (by positivity)
  unfold JointWeak.threshold at high
  rw [pow_succ] at strong
  linarith only [high,lo,strong,little]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakFloor
