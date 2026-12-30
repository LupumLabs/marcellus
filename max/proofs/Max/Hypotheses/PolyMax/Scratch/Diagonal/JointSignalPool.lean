import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalVolume

/-! # A different legal two-omission pool for each of three columns

Use the original charges to price each column. The final
determinant depends only on positions and the original gap.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalPool

open Electrostatics Conditioned SignSpread.EventModel
open JointMixedLinear JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalVolume Finset
open scoped RealInnerProductSpace Classical Matrix
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x v : Space} {k : Axis} {D : Labels n} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)} {V : Finset ↥(senders j)}

def size (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (i : Fin n) :=
  magnitude p (merge q i j - q) x

def Pool (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (B : ℝ) (i : Fin n) :=
  ∃ V : Finset ↥(senders j), n ≤ V.card+3 ∧ ∃ a ∈ V, a.val = i ∧
    JointBatchScale.mass p q j x V ≤ B * size p q j x i

theorem scale (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (i : Fin n) :
    size p q j x i = |q i| * JointOrderCharge.magnitude p i j x := by
  rw [size,magnitude,JointOrderCharge.increment,JointOrderCharge.unsigned,
    JointOrderCharge.force,norm_smul,Real.norm_eq_abs,mul_left_comm,
    ← mul_max_of_nonneg _ _ (abs_nonneg _)]
  rfl

theorem transform (hi : 0 < size p q j x i) (k : Axis) :
    |signed p q j k x i| =
      size p q j x i * |read (J p q x) k (direction p j x i)| := by
  rw [scale] at hi
  have hp := pos_of_mul_pos_right hi (abs_nonneg _)
  rw [signed,JointDoseSecant.column,JointOrderCharge.increment,JointOrderCharge.force,
    map_smul,smul_eq_mul,abs_mul,scale,direction,map_smul,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hp),mul_assoc,mul_inv_cancel_left₀ hp.ne']

variable (r : Ready p q) (big : Hub q j) (off : ∀ i, x ≠ p i)
include r big off

theorem positive (a : ↥(senders j)) : 0 < size p q j x a.val :=
  JointDoseCarry.positive off (JointOrderPhysical.live r
    (show Directed q a.val j from ⟨(mem_erase.mp a.property).1,big _⟩))

theorem estimate (no : ¬ SignalAt p q j x k m) (ok : Pool p q j x B i) :
    |read (J p q x) k (direction p j x i)| ≤
      tol m * slope p q x^2 * (tol (n+1)*B) := by
  obtain ⟨V,many,a,ha,rfl,le⟩ := ok
  have h := blank no many ha
  have hp := positive r big off a
  rw [transform hp] at h
  change _ ≤ 2*(tol (m+n+2) * slope p q x^2 * JointBatchScale.mass p q j x V) at h
  rw [← mul_assoc 2,← mul_assoc 2,JointSignalBudget.multiply] at h
  apply le_of_mul_le_mul_left _ hp
  exact h.trans ((mul_le_mul_of_nonneg_left le
    (mul_nonneg (mul_pos (pos _) (pos _)).le (sq_nonneg _))).trans_eq (by ring))

theorem test (vis : JointOrderScale.Visible p q (merge q i j) k m x)
    (no : ¬ SignalAt p q j x k m) (ok : ∀ s, Pool p q j x B (D s)) :
    volume p j x D ≤ 18*(tol (n+1)*B) := by
  have sp := slope_pos ⟨j,r.prepared.active j⟩ off
  apply narrow (read (J p q x) k) (mul_pos (pos m) (pow_pos sp _))
    ((JointOrderSides.response off sp ..).mp vis) (JointOrderCharge.size ..)
    (fun s => unit p j x (D s))
  exact fun s => estimate r big off no (ok s)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalPool
