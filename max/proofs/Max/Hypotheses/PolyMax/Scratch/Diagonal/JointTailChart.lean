import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixed
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakUse

/-! # A directional inverse test on any connected set with signed comparisons

Use one local plan at a point of the set. Its variation controls the
Jacobian on a ball. The very same plan bounds the field height of any
other point in the set within that ball, even when far from a root.
The field difference then pays only the smaller directional inverse
factor. The ball cannot have an exit across its comparison sphere.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailChart

open Electrostatics RaySurface RayAngle RayTrace JointWeakFloor JointWeakUse
open Resolution.SplitScale Resolution.BranchCuspImplicit RaySignedPlan
open RayShiftMixedCost RayShiftMixedRate RayShiftMixedBall RayShiftMixedTravel
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n l b d k : ℕ} [NeZero n] {p : Fin n → Space} {q u : Fin n → ℝ}
  {T : Plan n l} {x y w : Space} {X : Set Space} {a : Plane} {τ C A R α : ℝ}

structure Trace (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (a : Plane)
    (X : Set Space) : Prop where
  connected : IsPreconnected X
  off : ∀ x ∈ X, ∀ i, x ≠ p i
  head : ∀ x ∈ X, 0 ≤ field p q x 0
  line : ∀ x ∈ X, field p q x = field p q x 0 • dir a
  pays : ∀ x ∈ X, Pays p q τ d x

theorem heights (tr : Trace p q τ d a X) (h : Floor p q τ) (hd : 1 ≤ d)
    (eq : add u T = q) (hx : x ∈ X) (hy : y ∈ X) (near : dist x y ≤ gap p x / 4) :
    field p q y 0 < signal p x (cost p u T x) d := by
  have off := tr.off x hx
  have charge := (tr.pays y hy l u T eq).trans (RayShiftMixedEntry.price off near u T)
  have order : 2 * field p q y 0 ≤ 2^d * field p q y 0 :=
    mul_le_mul_of_nonneg_right (by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) (tr.head _ hy)
  have tp := h.pos
  have gp := gap_pos (tr.off y hy)
  have sp := Conditioned.slope_pos (RayShiftCrossScale.active h) (tr.off y hy)
  have lo : 0 < τ / 250 * (gap p y * Conditioned.slope p q y) := by positivity
  rw [signal,lt_div_iff₀ (by positivity)]
  linarith only [charge,order,lo]

theorem positive (tr : Trace p q τ d a X) (h : Floor p q τ) (hd : 1 ≤ d)
    (eq : add u T = q) (hx : x ∈ X) : 0 < cost p u T x := by
  have gp := gap_pos (tr.off x hx)
  have high := (tr.head x hx).trans_lt (heights tr h hd eq hx hx (by rw [dist_self]; positivity))
  unfold signal at high
  rw [lt_div_iff₀ (by positivity),zero_mul] at high
  exact pos_of_mul_pos_right high (by positivity)

theorem chord (control : RayShiftMixedControl.Control p q x R α)
    (near : dist x y ≤ R) (inv : J p q x w = dir a) (tr : Trace p q τ d a X)
    (hx : x ∈ X) (hy : y ∈ X) (h₁ : field p q x 0 ≤ A) (h₂ : field p q y 0 ≤ A) :
    dist x y ≤ 2 * ‖A • w‖ := by
  let t := field p q y 0 - field p q x 0
  have mag : |t| ≤ A := by
    dsimp [t]
    exact abs_le.mpr ⟨by linarith [tr.head y hy],by linarith [tr.head x hx]⟩
  have eq : t • dir a = field p q y - field p q x := by
    unfold t
    rw [sub_smul,← tr.line y hy,← tr.line x hx]
  have low := control.lower (t • w - (y-x))
  rw [map_sub,map_smul,inv,eq] at low
  have e := low.trans (RayShiftMixedControl.difference control near)
  have small : ‖t • w - (y-x)‖ ≤ dist x y / 2 := by
    apply le_of_mul_le_mul_left _ control.pos
    linarith only [e]
  have cmp := norm_sub_norm_le (y-x) (t • w)
  rw [norm_sub_rev (y-x),← dist_eq_norm,dist_comm y x,norm_smul,Real.norm_eq_abs] at cmp
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ((tr.head x hx).trans h₁)]
  linarith only [small,cmp,mul_le_mul_of_nonneg_right mag (norm_nonneg w)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailChart
