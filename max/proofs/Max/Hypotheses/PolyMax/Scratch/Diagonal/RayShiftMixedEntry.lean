import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedTravel
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPath

/-! # The signed test loses on the projected inverse ball

The threshold is the original one with its array normalizer. A
directional test requires just one plan for the initial position.
The resulting regular route has entered the weak set by a target
height depending only on that plan and the chosen precision.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedEntry

open Electrostatics Resolution.SplitScale RayShiftMixedCost RayShiftMixedRate RayShiftMixedTravel
open RaySignedPlan RayMomentField RayTrace RaySurface RayAngle JointWeak JointWeakFloor
open Conditioned (slope)

set_option autoImplicit false
noncomputable section

variable {n l k b d : ℕ} [NeZero n] {p : Fin n → Space} {q u : Fin n → ℝ}
  {T : Plan n l} {x y : Space} {a : Plane} {τ C : ℝ}

theorem price (off : ∀ i, x ≠ p i) (near : dist x y ≤ gap p x / 4)
    (u : Fin n → ℝ) (T : Plan n l) :
    gap p y * (225 * slope p u y + 907875 * edges p T y 3) ≤
      2^23 * gap p x * cost p u T x := by
  have sn : 0 ≤ slope p u y := Finset.sum_nonneg fun _ _ => by positivity
  have en := nonneg p T y 3
  have gp := gap_pos off
  have hi := local_cost off near u T
  have pay : 225 * slope p u y + 907875 * edges p T y 3 ≤ 4*907875 * cost p u T x := by
    unfold cost at hi ⊢
    linarith only [hi,sn]
  exact (mul_le_mul (gaps off near).1 pay (by positivity) (by positivity)).trans
    ((show 2 * gap p x * (4 * 907875 * cost p u T x) =
      (8 * 907875) * gap p x * cost p u T x by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) gp.le) (nn ..)))

theorem loss (floor : Floor p q τ) (off : ∀ i, x ≠ p i) (eq : add u T = q)
    (near : dist x y ≤ gap p x / 4) (hd : 1 ≤ d)
    (val : field p q y 0 = signal p x (cost p u T x) d)
    (cap : ∀ j, |field p q y j| ≤ field p q y 0) :
    y ∈ weak p q τ d := by
  have fn := (abs_nonneg _).trans (cap 0)
  have order : 2 * field p q y 0 ≤ 2^d * field p q y 0 :=
    mul_le_mul_of_nonneg_right (by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) fn
  have pay : 2^d * field p q y 0 = 2^24 * gap p x * cost p u T x := by
    rw [val,signal,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨f,fit⟩ := RayRationalFrame.select (safe off near)
  have tp := mul_pos floor.pos (RayRationalField.positive (RayShiftCrossScale.active floor) fit.pos)
  by_contra miss
  obtain ⟨j,hj,rfl,strict⟩ := strong miss fit
    (add_nonneg tp.le (mul_nonneg (by positivity) fn))
  rw [threshold] at strict
  linarith only [strict,tp,order,pay,RayShiftSigned.upper hj cap eq,price off near u T]

theorem failed (bounds : Bounds C) (fee : C ≤ 2^b) (hd : k+b+31 ≤ d)
    (floor : Floor p q τ) (root : Nondegenerate p q x) (eq : add u T = q)
    (sq : a ∈ RayBudget.square) (fit : Fits p q x (cost p u T x) k a) :
    let c := signal p x (cost p u T x) d • dir a
    ∃ y, (1,y) ∈ route p q x c ∧ y ∈ weak p q τ d ∧
      ∀ t z, (t,z) ∈ route p q x c → dist x z < gap p x / 4 := by
  let c := signal p x (cost p u T x) d • dir a
  obtain ⟨⟨y,hit⟩,near⟩ := arrive bounds fee hd root eq fit
  have tp := pos (positive bounds root eq) root.1.1 d
  have cp : 0 < c 0 := by unfold c; rw [head]; exact tp
  have ec : angle c = a := angle_eq tp a
  have high := JointWeakPath.cap cp (ec ▸ sq) (FlowLift.signed hit)
  refine ⟨y,hit,loss floor root.1.1 eq (near _ _ hit).le (by omega) ?_ high,near⟩
  have val : field p q y = c := by simpa using FlowLift.signed hit
  rw [val]
  exact head ..

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedEntry
