import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCommon

/-! # Physical dose and its observable projection

The force divided by the unit dipole norm gives absolute signed
charge. For the comparison use the same linear functional for
the original force and every dipole at the anchor position.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseForce

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine JointWeakDeleteMerge
open JointMixedMate JointMixedLocus JointMixedSliceMap JointOrderCoord JointOrderSection
open JointOrderScale JointOrderPhysical JointOrderCurve JointOrderStar JointBridgeSection
open JointBridgeDeparture JointBridgeEnd JointDoseTube JointDoseSecant JointOrderSpread
open JointDoseRatio JointMixedLinear JointBridgeSwitch
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ} {i l j : Fin n}
  {T : Finset Space} {x y : Space} {k : Axis} {f h : ℝ → Point}

def demand (p : Fin n → Space) (q : Fin n → ℝ) (k : Axis) (z : Space) :=
  |column p q (J p q z) k z|

def capacity (p : Fin n → Space) (q : Fin n → ℝ) (l j : Fin n) (k : Axis) (z : Space) :=
  JointDoseRatio.weight p q (merge q l j) k z

def ratio (p : Fin n → Space) (q : Fin n → ℝ) (l j : Fin n) (z : Space) :=
  ‖field p q z‖ / ‖field p (JointOrderCharge.unit l j) z‖

omit [NeZero n] in
theorem factor (p : Fin n → Space) (q : Fin n → ℝ) (l j : Fin n) (k : Axis) (z : Space) :
    capacity p q l j k z =
      |q l| * |column p (JointOrderCharge.unit l j) (J p q z) k z| := by
  rw [capacity,JointDoseRatio.weight,JointOrderCharge.increment,column,JointOrderCharge.force,
    map_smul,smul_eq_mul,abs_mul]
  rfl

omit [NeZero n] in
theorem projected {w : Point} (k : Axis)
    (root : Equilibrium p (load q (merge q i j) w.1) w.2) :
    demand p q k w.2 = |w.1| * capacity p q i j k w.2 := by
  have eq := root.2
  rw [load,JointMixedImpulse.affine,add_eq_zero_iff_eq_neg] at eq
  rw [demand,column,eq,map_neg,map_smul,smul_eq_mul,abs_neg,abs_mul]
  rfl

omit [NeZero n] in
theorem nonzero (r : Ready p q) (d : Directed q l j) (off : ∀ i, x ≠ p i) :
    field p (JointOrderCharge.unit l j) x ≠ 0 := by
  have a := JointWeakDeleteTips.live r.prepared.inj d.ne (r.prepared.active l) off
  have e := JointMixedImpulse.affine p q (merge q l j - q) x 1
  rw [one_smul,add_sub_cancel,one_smul,JointOrderCharge.increment,JointOrderCharge.force] at e
  intro zero
  rw [e,zero,smul_zero,add_zero,sub_self] at a
  exact a rfl

theorem measured (r : Ready p q) (d : Directed q l j) (arc : Arc p q l j x y k m h)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ratio p q l j (h u).2 = |dose q l h u| ∧
      ratio p q l j (h u).2 = (h u).1 * |q l| := by
  obtain ⟨root,eq⟩ := charge arc hu
  have value := root.2
  rw [JointMixedImpulse.affine,add_eq_zero_iff_eq_neg] at value
  have e : ratio p q l j (h u).2 = |dose q l h u| := by
    rw [ratio,value,norm_neg,norm_smul,Real.norm_eq_abs,mul_div_cancel_right₀ _
      (norm_ne_zero_iff.mpr (nonzero r d root.1))]
  exact ⟨e,e.trans eq⟩

theorem positive (r : Ready p q) (dl : Directed q l j)
    {v z : Space} (a : v ∈ zone p q (merge q l j) k m) (hy : z ∈ disk p v m) :
    0 < capacity p q l j k z := by
  have h := relative ⟨l,r.prepared.active l⟩ (JointOrderPhysical.live r dl) a (rows v q hy) hy
  apply abs_pos.mpr
  intro e
  rw [e,zero_sub,abs_neg] at h
  linarith only [h,abs_nonneg (column p (merge q l j-q) (J p q v) k v)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseForce
