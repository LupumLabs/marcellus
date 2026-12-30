import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchChoose

/-! # A visible batch by unanimity or by changing one donor

A pivot needs to be visible only relative to the combined unsigned
scale. The other donors can be individually invisible and their
signed responses can cancel.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchResponse

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed)
open JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x : Space} {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

def margin (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (m : ℕ) (x : Space) (B : Finset ↥(senders j)) :=
  tol m * slope p q x ^ 2 * ∑ l ∈ B, magnitude p (delta q j l) x

def value (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis)
    (x : Space) (B : Finset ↥(senders j)) :=
  ∑ l ∈ B, signed p q j k x l.val

def Pivotal (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis)
    (m : ℕ) (x : Space) (V : Finset ↥(senders j)) (a : ↥(senders j)) :=
  2 * margin p q j m x V < |signed p q j k x a.val|

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (m : ℕ) (x : Space) (B : Finset ↥(senders j)) :
    0 ≤ margin p q j m x B := by
  apply mul_nonneg (mul_nonneg (pos _).le (sq_nonneg _))
  exact sum_nonneg fun _ _ => (norm_nonneg _).trans (le_max_right ..)

theorem one (off : ∀ l, x ≠ p l)
    (high : margin p q j m x B < |value p q j k x B|)
    (sg : 0 < minor p q (merge q i j) k x * value p q j k x B) :
    Signal p q (send q j B) i j k m x := by
  rw [Signal,JointBatchMerge.sum]
  exact ⟨(mul_le_mul_of_nonneg_left (JointBatchMerge.size off q j B)
    (mul_nonneg (pos _).le (sq_nonneg _))).trans_lt high,sg⟩

theorem mono (p : Fin n → Space) (q : Fin n → ℝ)
    (m : ℕ) (x : Space) (sub : B ⊆ V) :
    margin p q j m x B ≤ margin p q j m x V :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
    (norm_nonneg _).trans (le_max_right ..)) (mul_nonneg (pos _).le (sq_nonneg _))

theorem either (sub : B ⊆ V) (ha : a ∈ V) (skip : a ∉ B) (pivot : Pivotal p q j k m x V a) :
    margin p q j m x B < |value p q j k x B| ∨
      margin p q j m x (insert a B) < |value p q j k x (insert a B)| := by
  by_contra! no
  have eq : signed p q j k x a.val =
      value p q j k x (insert a B) - value p q j k x B := by
    rw [value,value,sum_insert skip,add_sub_cancel_right]
  have cap := add_le_add (no.2.trans (mono p q m x (insert_subset ha sub)))
    (no.1.trans (mono p q m x sub))
  unfold Pivotal at pivot
  rw [eq,two_mul] at pivot
  exact pivot.not_ge ((abs_sub ..).trans cap)

omit [NeZero n] in
theorem spare (m n : ℕ) : 2 * tol (m+n+2) * n < tol m := by
  have lt : (n : ℝ) < (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have pos := pow_pos (by norm_num : (0:ℝ) < 2) n
  rw [tol,tol,pow_add,pow_add]
  field_simp
  linarith

theorem pivot (r : Ready p q) (big : Hub q j) (off : ∀ l, x ≠ p l)
    (vis : Visible p q (merge q a.val j) k m x)
    (maximal : ∀ l ∈ V, magnitude p (delta q j l) x ≤ magnitude p (delta q j a) x) :
    Pivotal p q j k (m+n+2) x V a := by
  have act := JointOrderPhysical.live r
    (show Directed q a.val j from ⟨(mem_erase.mp a.property).1,big _⟩)
  have live : ∃ l, q l ≠ 0 := ⟨j,r.prepared.active j⟩
  have size := JointDoseCarry.positive off act
  have lo := (JointDoseCarry.normalized off live act k _).mp vis
  have sp := slope_pos live off
  have hi : V.card ≤ n := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_coe,JointMixedStar.count]
    omega
  have le : ∑ l ∈ V, magnitude p (delta q j l) x ≤ n * magnitude p (delta q j a) x := by
    apply (sum_le_sum maximal).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) size.le
  unfold Pivotal margin
  apply lt_of_lt_of_le _ lo
  calc
    _ ≤ 2 * (tol (m+n+2) * slope p q x ^ 2 * (n*magnitude p (delta q j a) x)) := by
      have := pos (m+n+2)
      gcongr
    _ = (2 * tol (m+n+2) * n) * slope p q x ^ 2 * magnitude p (delta q j a) x := by ring
    _ < _ := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (spare m n) (pow_pos sp _)) size

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchResponse
