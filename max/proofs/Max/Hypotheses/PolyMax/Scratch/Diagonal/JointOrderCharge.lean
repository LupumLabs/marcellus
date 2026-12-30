import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderMates

/-! # Signed transferred charge and the physical interval

The dipole for unit charge depends on the two sites. The normalized
column uses only the sign of the donor, with the original slope kept
outside. The physical interval in the signed variable s is the segment
from zero to q i. The missing endpoint cannot be recovered by signed
continuation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCharge

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine
open JointMixedSliceMap JointOrderScale JointMixedMate JointMixedLocus JointMixedLinear

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {s t : ℝ}

def unit (i j : Fin n) : Fin n → ℝ := (JointWeakDeleteDirection.step i j 1).2

theorem increment (q : Fin n → ℝ) (i j : Fin n) :
    merge q i j - q = q i • unit i j := by
  funext l
  simp only [merge,RaySignedPlan.add,edge,Fin.sum_univ_one,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,unit,JointWeakDeleteDirection.step,Generic.axis,
    Prod.snd_sub,Pi.single_apply]
  split_ifs <;> ring

theorem line (q : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    load q (merge q i j) t = q + (t*q i) • unit i j := by
  rw [load,increment,smul_smul]

theorem physical_iff (nz : q i ≠ 0) :
    s ∈ uIcc (0:ℝ) (q i) ↔ ∃ t ∈ Icc (0:ℝ) 1, s = t*q i := by
  rw [mem_uIcc]
  constructor
  · intro h
    refine ⟨s/q i,?_,(div_mul_cancel₀ _ nz).symm⟩
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · have hi := (a.trans b).lt_of_ne nz.symm
      exact ⟨div_nonneg a hi.le,(div_le_one hi).mpr b⟩
    have lo := (a.trans b).lt_of_ne nz
    exact ⟨div_nonneg_of_nonpos b lo.le,(div_le_one_of_neg lo).mpr a⟩
  rintro ⟨u,⟨lo,hi⟩,rfl⟩
  rcases nz.lt_or_gt with neg|pos
  · exact .inr ⟨by simpa using mul_le_mul_of_nonpos_right hi neg.le,
      mul_nonpos_of_nonneg_of_nonpos lo neg.le⟩
  exact .inl ⟨mul_nonneg lo pos.le,mul_le_of_le_one_left pos.le hi⟩

theorem along (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    {w : Point} (hw : w ∈ component p q i j x) :
    let s := w.1*q i
    s ∈ uIcc (0:ℝ) (q i) ∧ |s| < |q i| ∧ Equilibrium p (q+s • unit i j) w.2 := by
  obtain ⟨rx,hy⟩ := ends r d pair
  obtain ⟨lt,root⟩ := (JointMixedComponent.exhausted r d rx (other pair) hy).2 w hw
  have ht := (connectedComponentIn_subset _ _ hw).1
  have nz := r.prepared.active i
  rw [line] at root
  refine ⟨(physical_iff nz).mpr ⟨w.1,ht,rfl⟩,?_,root⟩
  rw [abs_mul,abs_of_nonneg ht.1]
  exact mul_lt_of_lt_one_left (abs_pos.mpr nz) lt

theorem force (p : Fin n → Space) (b : Fin n → ℝ) (x : Space) (t : ℝ) :
    field p (t • b) x = t • field p b x := by
  simp only [field,weight,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_smul,Finset.smul_sum]

theorem unsigned (p : Fin n → Space) (b : Fin n → ℝ) (x : Space) (t : ℝ) :
    slope p (t • b) x = |t| * slope p b x := by
  simp only [Conditioned.slope,Pi.smul_apply,smul_eq_mul,abs_mul,mul_div_assoc,Finset.mul_sum]

variable [NeZero n]

def magnitude (p : Fin n → Space) (i j : Fin n) (x : Space) :=
  max (gap p x * slope p (unit i j) x) ‖field p (unit i j) x‖

def vector (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  ((q i / |q i|) / magnitude p i j x) • field p (unit i j) x

theorem size (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :
    ‖vector p q i j x‖ ≤ 1 := by
  by_cases zero : q i = 0
  · simp [vector,zero]
  have lo : ‖field p (unit i j) x‖ ≤ magnitude p i j x := le_max_right ..
  rcases (norm_nonneg _).trans lo |>.eq_or_lt with h|h
  · simp [vector,← h]
  rw [vector,norm_smul,Real.norm_eq_abs,abs_div,abs_div,abs_abs,abs_of_pos h,
    div_self (abs_ne_zero.mpr zero),one_div,inv_mul_le_iff₀ h,mul_one]
  exact lo

theorem normalized (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :
    scaleTime p q (merge q i j-q) x • field p (merge q i j-q) x =
      slope p q x • vector p q i j x := by
  rw [increment,scaleTime,unsigned,force,norm_smul,Real.norm_eq_abs,
    mul_left_comm (gap p x),← mul_max_of_nonneg _ _ (abs_nonneg _),smul_smul,vector,smul_smul]
  congr 1
  unfold magnitude
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem test (off : ∀ l, x ≠ p l) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) :
    minor p q (merge q i j) k x = slope p q x *
      (replace k (J p q x) (vector p q i j x)).det := by
  rw [minor,physical off,normalized,scaled]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCharge
