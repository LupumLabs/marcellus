import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGrid
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchScale

/-! # Delete a whole donor pool except for two adjusted strengths

The arrays are comparison targets. The original anchor, receiver
and moving component in the test remain physical.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTune

open Electrostatics Conditioned Resolution.SplitScale SignSpread.EventModel JointMixedLinear
open JointMixedStar JointMixedRegularTest JointDosePower JointBatchMerge JointBatchSign
open JointDoseSign (signed)
open JointBatchGrid Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n} {x : Space}
  {k : Axis} {V : Finset ↥(senders j)} {a r : ↥(senders j)} {z : ℤ}

def tune (q : Fin n → ℝ) (j : Fin n) (V : Finset ↥(senders j))
    (r a : ↥(senders j)) (b : ℕ) (z : ℤ) :=
  send q j V + (-(n:ℝ)) • delta q j r + (-JointBatchGrid.scale b z) • delta q j a

theorem move (q : Fin n → ℝ) (j : Fin n) (V : Finset ↥(senders j))
    (r a : ↥(senders j)) (b : ℕ) (z : ℤ) :
    tune q j V r a b z - q =
      send q j V-q + (-(n:ℝ)) • delta q j r + (-JointBatchGrid.scale b z) • delta q j a := by
  unfold tune
  abel

theorem shift (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (V : Finset ↥(senders j))
    (r a : ↥(senders j)) (b : ℕ) (z : ℤ) (k : Axis) (x : Space) :
    projected p q (tune q j V r a b z-q) k x =
      adjust V n b r a z (fun l => signed p q j k x l.val) := by
  have plus (u v : Fin n → ℝ) (t : ℝ) :
      projected p q (u+t • v) k x = projected p q u k x + t*projected p q v k x := by
    simp only [projected,JointDoseSecant.column,JointMixedImpulse.affine,map_add,map_smul,
      smul_eq_mul]
  rw [move,plus,plus,JointBatchMerge.sum,adjust,neg_mul,neg_mul,sub_eq_add_neg,sub_eq_add_neg]
  rfl

def keep (j : Fin n) (V : Finset ↥(senders j)) (r a : ↥(senders j)) :=
  insert r.val (insert a.val (remain j V))

theorem support (q : Fin n → ℝ) (j : Fin n) (V : Finset ↥(senders j))
    (r a : ↥(senders j)) (b : ℕ) (z : ℤ) :
    (keep j V r a).card ≤ n-V.card+2 ∧ ∀ i ∉ keep j V r a, tune q j V r a b z i = 0 := by
  obtain ⟨num,zero⟩ := JointBatchMerge.support q j V
  constructor
  · exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans_eq (congrArg Nat.succ num)))
  intro i hi
  simp only [keep,mem_insert,not_or] at hi
  have diff : i ≠ j := by
    obtain ⟨l,_,rfl⟩ := mem_map.mp (not_not.mp (mt mem_compl.mpr hi.2.2))
    exact (mem_erase.mp l.property).1
  have one (l : ↥(senders j)) (ne : i ≠ l.val) : delta q j l i = 0 := by
    simp [delta,JointWeakDeleteMerge.merge,RaySignedPlan.add,JointWeakDeleteMerge.edge,ne,diff]
  simp [tune,one r hi.1,one a hi.2.1,zero i hi.2.2]

variable [NeZero n]

theorem change (off : ∀ i, x ≠ p i) (u v : Fin n → ℝ) (t : ℝ) :
    magnitude p (u+t • v) x ≤ magnitude p u x + |t| * magnitude p v x := by
  unfold magnitude
  rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
  apply max_le
  · apply (mul_le_mul_of_nonneg_left (slope_affine p u v x t) (gap_pos off).le).trans
    rw [mul_add,mul_left_comm (gap p x) |t|]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  rw [JointMixedImpulse.affine]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (le_max_right ..) (le_max_right ..)

theorem size (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (hr : r ∈ V) (ha : a ∈ V)
    (hz : z ∈ grid b n) :
    magnitude p (tune q j V r a b z-q) x ≤
      5*2^b*n*JointBatchScale.mass p q j x V := by
  let M := JointBatchScale.mass p q j x V
  have each (l : ↥(senders j)) (hl : l ∈ V) : magnitude p (delta q j l) x ≤ M :=
    single_le_sum (f := fun l => magnitude p (delta q j l) x)
      (fun _ _ => (norm_nonneg _).trans (le_max_right ..)) hl
  have nn : 0 ≤ M := (norm_nonneg _).trans ((le_max_right ..).trans (each a ha))
  have one : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have large : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [move]
  apply (change off ..).trans
  refine (add_le_add ((change off ..).trans (add_le_add (JointBatchMerge.size off q j V)
    (mul_le_mul_of_nonneg_left (each r hr) (abs_nonneg _))))
    (mul_le_mul_of_nonneg_left (each a ha) (abs_nonneg _))).trans ?_
  rw [abs_neg,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  change M+n*M+|JointBatchGrid.scale b z| * M ≤ 5*2^b*n*M
  rw [show M+n*M+|JointBatchGrid.scale b z| * M=(1+n+|JointBatchGrid.scale b z|)*M by ring]
  apply mul_le_mul_of_nonneg_right _ nn
  linarith only [large,mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α := ℝ) n),
    multiple hz (NeZero.pos n)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTune
