import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRows

/-! # Detect a leading signal by a normalized volume

Cramer's identity costs three cofactors even when the tested
triple is singular. All directions use the same spatial gap,
and the test itself is independent of the charges.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalVolume

open Electrostatics Conditioned SignSpread.EventModel
open JointMixedLinear JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open Finset
open scoped RealInnerProductSpace Classical Matrix
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x v : Space} {k : Axis} {D : Labels n} {B t : ℝ}

def cols (u : Fin 3 → Space) : Mat := Matrix.of fun a b => u b a

theorem cramer (u : Fin 3 → Space) (v : Space) :
    (cols u).det • v = ∑ i, read (cols u) i v • u i := by
  ext k
  have e := congrFun (Matrix.mulVec_cramer (cols u) (fun i => v i)) k
  simp only [PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply,smul_eq_mul]
  simpa only [Matrix.mulVec,dotProduct,cols,Matrix.of_apply,Pi.smul_apply,
    smul_eq_mul,read_eq,replace,Matrix.cramer_apply,mul_comm] using e.symm

theorem narrow {u : Fin 3 → Space} (ℓ : Space →ₗ[ℝ] ℝ)
    (low : 0 < t) (vis : t ≤ |ℓ v|) (hv : ‖v‖ ≤ 1) (unit : ∀ i, ‖u i‖ ≤ 1)
    (dull : ∀ i, |ℓ (u i)| ≤ t*B) : |(cols u).det| ≤ 18*B := by
  have six (a : Axis) : |read (cols u) a v| ≤ 6 := by
    rw [read_eq]
    refine (JointOrderPivot.columns (fun _ => 1) ?_).trans_eq (by norm_num)
    intro i j
    simp only [replace,Matrix.updateCol_apply,cols,Matrix.of_apply]
    split
    · exact (coord_le ..).trans hv
    exact (coord_le ..).trans (unit _)
  have upper (a : Axis) : |read (cols u) a v * ℓ (u a)| ≤ 6*(t*B) := by
    rw [abs_mul]
    exact mul_le_mul (six a) (dull a) (abs_nonneg _) (by norm_num)
  have eq := congrArg ℓ (cramer u v)
  simp only [map_smul,map_sum,smul_eq_mul] at eq
  apply le_of_mul_le_mul_right _ low
  refine (mul_le_mul_of_nonneg_left vis (abs_nonneg _)).trans ?_
  rw [← abs_mul,eq]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => upper a).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; push_cast; ring))

variable [NeZero n]

def direction (p : Fin n → Space) (j : Fin n) (x : Space) (i : Fin n) :=
  (JointOrderCharge.magnitude p i j x)⁻¹ • field p (JointOrderCharge.unit i j) x

def volume (p : Fin n → Space) (j : Fin n) (x : Space) (D : Labels n) :=
  |(cols (fun a => direction p j x (D a))).det|

theorem unit (p : Fin n → Space) (j : Fin n) (x : Space) (i : Fin n) :
    ‖direction p j x i‖ ≤ 1 := by
  have le : ‖field p (JointOrderCharge.unit i j) x‖ ≤ JointOrderCharge.magnitude p i j x :=
    le_max_right ..
  rcases ((norm_nonneg _).trans le).eq_or_lt with e|hp
  · simp [direction,← e]
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  exact le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalVolume
