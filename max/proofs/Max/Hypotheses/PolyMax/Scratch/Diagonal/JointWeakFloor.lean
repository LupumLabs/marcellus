import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakNear
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFar

/-! # One positive tolerance fixed before observing any ray

Every nonneutral array of distinct sites admits a common positive
fraction of the unsigned scale, simultaneously on all fitted cones
and all off-site observations. The shift can vary with the point.
The fraction depends on the array and may be arbitrarily small.
No choice of a root sample or an angular window enters.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFloor

open Electrostatics RayRationalFrame RayShiftPivot RayShiftChoice RayShiftNodes
open RayShiftTransport Resolution.SplitScale Finset
open Conditioned (slope)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Key n} {f : Chart n} {x : Space} {τ R b : ℝ}

structure Floor (p : Fin n → Space) (q : Fin n → ℝ) [NeZero n] (τ : ℝ) : Prop where
  pos : 0 < τ
  live : Live p q
  bound : ∀ a x, Ready p q a x → Chosen p a.1 x (shift a) →
    2 * τ * (gap p x * slope p q x) ≤ pivot p q a x

def level (q : Fin n → ℝ) (b : ℝ) :=
  min (JointWeakNear.weight n b) (JointWeakFar.weight q) / 2

theorem explicit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ j, q j) ≠ 0)
    (room : JointWeakFar.FitsRadius p q R) (bp : 0 < b) (hb : JointWeakNear.FitsBase p R b) :
    Floor p q (level q b) := by
  have near := JointWeakNear.pos (n := n) bp
  have far := JointWeakFar.pos net
  refine ⟨div_pos (lt_min near far) (by norm_num),
    RayShiftPivot.injective hp ⟨0,hq 0⟩,?_⟩
  intro a x h choice
  have gp := (nearest_eq h.cone).trans_gt (rpos h.cone a.1.1)
  have nn : 0 ≤ gap p x * slope p q x :=
    mul_nonneg gp.le (sum_nonneg fun _ _ => by positivity)
  rw [level,← mul_div_assoc,mul_comm (2:ℝ),mul_div_cancel_right₀ _ (by norm_num)]
  rcases le_total (gap p x) R with inside | out
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) nn).trans
      (JointWeakNear.near h choice bp hb inside)
  exact (mul_le_mul_of_nonneg_right (min_le_right ..) nn).trans
    (JointWeakFar.far h choice room out)

theorem exists_floor (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) : ∃ τ, Floor p q τ := by
  obtain ⟨R,rp,room⟩ := JointWeakFar.radius p net
  obtain ⟨b,bp,hb⟩ := JointWeakNear.pick hp rp
  exact ⟨level q b,explicit hp hq net room bp hb⟩

theorem select (floor : Floor p q τ) (cone : Fits p f x) :
    ∃ a, Ready p q a x ∧ a.1 = f ∧ Chosen p f x (shift a) ∧
      2 * τ * RayRationalField.normalizer p q f x ≤ pivot p q a x := by
  obtain ⟨a,ha,rfl,ch⟩ := RayShiftPivot.select cone floor.live
  have := floor.pos
  exact ⟨a,ha,rfl,ch,(mul_le_mul_of_nonneg_left (RayRationalField.upper q cone)
    (by positivity)).trans (floor.bound _ _ ha ch)⟩

theorem lower (q : Fin n → ℝ) (cone : Fits p f x) :
    gap p x * slope p q x ≤ 250 * RayRationalField.normalizer p q f x := by
  rw [RayRationalField.normalizer,Conditioned.slope,mul_sum,mul_sum,nearest_eq cone]
  refine sum_le_sum fun j _ => ?_
  have hp := rpos cone j
  have tp := cone.pos
  have vp := length_pos tp j
  have e : dist x (p f.1) * lengthAt p f j x ^ 3 ≤
      250 * height p f x * dist x (p j)^3 := by
    refine (mul_le_mul cone.upper (pow_le_pow_left₀ vp.le (bound cone j).2 3)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [RayRationalSource.amount]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left e (abs_nonneg (q j))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFloor
