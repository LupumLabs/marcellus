import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossLift

/-! # Endpoint loss and a necessary field height

Every fitted cone loses all its shifted entries at the terminal
point of this compact regular lift. Conversely a weak point anywhere
on the same lift has first coordinate at least the array floor times
the scale at the start divided by 1500·2^d.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossTarget

open Electrostatics Resolution.SplitScale RayShiftCrossScale
open Conditioned (slope slope_pos)
open RayTrace RayAngle RaySurface JointWeak JointWeakFloor

set_option autoImplicit false
noncomputable section

variable {n L M d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {τ : ℝ} {a : Plane} {v : unitInterval}

def target (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (d : ℕ) (a : Plane) :=
  heightAt p q x d • dir a

theorem head (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (d : ℕ) (a : Plane) :
    target p q x d a 0 = heightAt p q x d := by simp [target,dir]

theorem direction (floor : Floor p q τ) (off : ∀ i, x ≠ p i) (d : ℕ) (a : Plane) :
    angle (target p q x d a) = a := by
  have nz := (positive (active floor) off d).ne'
  simp [angle,target,dir,nz]

theorem small (floor : Floor p q τ) (off : ∀ i, x ≠ p i) (cap : ‖dir a‖ ≤ 2 * 2^M)
    (hd : 2*L+32+M ≤ d) :
    2 * 2^L * ‖target p q x d a‖ < slope p q x * reach p x L := by
  have hp := positive (active floor) off d
  apply short (active floor) off hd
  rw [target,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left cap hp.le

theorem end_loss (floor : Floor p q τ) (root : Nondegenerate p q x) (g : Gain p q x L)
    (cap : ‖dir a‖ ≤ 2 * 2^M) (hd : 2*L+32+M ≤ d) :
    ∃ y, (1,y) ∈ route p q x (target p q x d a) ∧ y ∈ weak p q τ d ∧
      ∀ f, RayRationalFrame.Fits p f y → ∀ β, RayShiftFrame.Small β → ∀ r,
        |RayShiftPivot.entry p q f β r y| < threshold p q τ d f y := by
  have act := active floor
  have off := root.1.1
  have le := small floor off cap hd
  obtain ⟨y,hit⟩ := RayShiftCrossLift.complete act root g le
  have near := RayShiftCrossLift.inside act root.1 g le hit
  have eq : field p q y = target p q x d a := by simpa using FlowLift.signed hit
  have low : ‖field p q y‖ ≤ size p q x := by
    have sp := slope_pos act off
    have hi : (1:ℝ) ≤ 2 * 2^L := by
      linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)]
    rw [eq,size,mul_comm]
    exact ((le_mul_of_one_le_left (norm_nonneg _) hi).trans le.le).trans
      (mul_le_mul_of_nonneg_left (by linarith [tight off L,reach_pos off L]) sp.le)
  have val : field p q y 0 = heightAt p q x d :=
    (congrArg (fun z : Space => z 0) eq).trans (head ..)
  obtain ⟨f,fit⟩ := RayRationalFrame.select (FlowCrossing.regular hit).off
  exact ⟨y,hit,⟨f,fit,fun j r =>
    (endpoint act off floor.pos near.le low val fit (RayShiftGrid.small j) r).le⟩,
    fun _ ok _ sm r => endpoint act off floor.pos near.le low val ok sm r⟩

theorem amount (floor : Floor p q τ) (off : ∀ i, x ≠ p i) (near : dist x y ≤ reach p x L)
    (loss : y ∈ weak p q τ d) : τ * size p q x ≤ 1500 * 2^d * field p q y 0 := by
  obtain ⟨f,fit,dark⟩ := loss
  obtain ⟨k,ready,rfl,_,lo⟩ := JointWeakFloor.select floor fit
  have hi := (RayShiftPivot.max_eq ready).trans_le (dark k.2.1 k.2.2.1)
  rw [threshold] at hi
  have near' : dist x y ≤ 2 * reach p x L := by linarith [reach_pos off L]
  have cmp : size p q x ≤ 6 * size p q y :=
    (mul_le_mul (gap_ratio off (centre off L) near')
      (slope_ratio (q := q) off (centre off L) near') (slope_pos (active floor) off).le
      (mul_nonneg (by norm_num) (gap_pos (off_near off near')).le)).trans_eq
      (by unfold size; ring)
  have charge : size p q x ≤ 1500 * RayRationalField.normalizer p q k.1 y := by
    unfold size at *
    linarith only [cmp,JointWeakFloor.lower q fit]
  linarith only [mul_le_mul_of_nonneg_left charge floor.pos.le,lo,hi]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossTarget
