import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSign

/-! # Exact signed capacity across the receiver star

Keep the original charge vector in the total. A positive complement
reduces the price. The receiver contribution uses the net charge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBalance

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderSpread JointOrderScale
open JointOrderStar JointBridgeSection JointDoseSecant JointDoseForce Set
open JointDoseSign Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {V : Finset ↥(senders j)}

def radial (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis) (z : Space) :=
  read (J p q z) k (RayEuler.force 1 z (p j))

def hub (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis) (z : Space) :=
  (∑ l, q l) * radial p q j k z

theorem site (p : Fin n → Space) (q : Fin n → ℝ) (l j : Fin n) (k : Axis) (z : Space) :
    signed p q j k z l = q l * (radial p q j k z - radial p q l k z) := by
  have e := JointMixedImpulse.affine p q (merge q l j - q) z 1
  rw [one_smul,add_sub_cancel,one_smul] at e
  have a := JointWeakDeleteMerge.value p q l j z
  rw [e,add_sub_cancel_left,RaySignedPair.change] at a
  have f (v : Space) : RayEuler.force (q l) z v = q l • RayEuler.force 1 z v := by
    simp [RayEuler.force,Conditioned.WeakSite.source,smul_smul,div_eq_mul_inv]
  rw [signed,column,a,f,f,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_sub]
  rfl

theorem total (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis) (z : Space) :
    ∑ l : ↥(senders j), signed p q j k z l.val =
      hub p q j k z - column p q (J p q z) k z := by
  have sum : column p q (J p q z) k z = ∑ l, q l * radial p q l k z := by
    rw [column,field,map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [radial,← smul_eq_mul,← map_smul]
    simp [Electrostatics.weight,RayEuler.force,Conditioned.WeakSite.source,
      dist_eq_norm,smul_smul,div_eq_mul_inv]
  have eq : ∑ l ∈ senders j, signed p q j k z l = ∑ l, signed p q j k z l := by
    have h := add_sum_erase (univ : Finset (Fin n)) (signed p q j k z) (mem_univ j)
    rwa [site p q j,sub_self,mul_zero,zero_add] at h
  rw [← sum_subtype (s := senders j) (fun _ => Iff.rfl) (signed p q j k z),eq,sum,
    hub,Finset.sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun l _ => by rw [site,mul_sub]

variable [NeZero n]

theorem oriented (r : Ready p q) (di : Directed q i j) (pair : Paired p q i j x y)
    (tx : x ∈ T) (out : x ∉ bad p q j T m) (vis : Visible p q (merge q i j) k m x)
    (hw : w ∈ component p q i j x) :
    orient p q i j k x * column p q (J p q w.2) k w.2 = -demand p q k w.2 := by
  have base := ends r di pair
  have root := (JointMixedComponent.exhausted r di base.1 (other pair) base.2).2 w hw
  have sp := Conditioned.slope_pos ⟨i,r.prepared.active i⟩ base.1.1
  have nz := abs_pos.mp ((mul_pos (JointMixedRegularTest.pos _) (pow_pos sp 3)).trans_le vis)
  have agree : Agree p q i i j x k m := ⟨vis,vis,mul_self_pos.mpr nz⟩
  have eq := root.2.2
  rw [load,JointMixedImpulse.affine,add_eq_zero_iff_eq_neg] at eq
  rw [projected (w := w) _ root.2,abs_of_nonneg (connectedComponentIn_subset _ _ hw).1.1,
    ← magnitude r di di pair tx out agree hw,column,eq,map_neg,map_smul,smul_eq_mul,
    mul_neg,mul_left_comm]
  rfl

theorem balance (r : Ready p q) (big : Hub q j) (di : Directed q i j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (vis : Visible p q (merge q i j) k m x) (hw : w ∈ component p q i j x)
    (agree : ∀ l ∈ V, Agree p q i l.val j x k m) :
    (∑ l ∈ V, capacity p q l.val j k w.2) = demand p q k w.2 +
      orient p q i j k x * hub p q j k w.2 -
      ∑ l ∈ Vᶜ, orient p q i j k x * signed p q j k w.2 l.val := by
  have sum := sum_add_sum_compl V
    (fun l => orient p q i j k x * signed p q j k w.2 l.val)
  rw [sum_congr rfl (fun l hl => magnitude r di
    ⟨(mem_erase.mp l.property).1,big _⟩ pair tx out (agree l hl) hw)] at sum
  rw [← Finset.mul_sum,← Finset.mul_sum,total,mul_sub,oriented r di pair tx out vis hw] at sum
  rw [← Finset.mul_sum]
  linarith only [sum]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseBalance
