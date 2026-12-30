import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchReason

/-! # Failure of the leading signal forces three large invisible columns

An anchor is visible relative to its own transfer. If no leading
signal remains even after omitting two donors, three distinct
invisible senders each outweigh every visible one by a factor
of at least 2^(n+1)/n. This comparison uses unsigned magnitudes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchDull

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open JointMixedSliceMap
open JointMixedNetwork JointOrderStar JointOrderReuse JointMixedMate JointWeakDeleteSpine
open JointDoseOutside JointDoseScreen
open JointDoseForce (demand capacity)
open JointBatchNine (pivots)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open JointMixedLinear Resolution.SplitScale JointDoseStrong
open JointBatchTrim JointBatchMenu
open JointBatchLead JointBatchFailure JointBatchReason
open JointDoseUncovered (rest)
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a l : ↥(senders j)} {d : ℤ} {t : ℝ}

def high (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (k : Axis)
    (m : ℕ) :=
  (univ : Finset ↥(senders j)).filter fun l =>
    ¬Visible p q (merge q l.val j) k m x ∧
      ∀ a : ↥(senders j), Visible p q (merge q a.val j) k m x →
        (2:ℝ)^(n+1)*magnitude p (delta q j a) x ≤ n*magnitude p (delta q j l) x

variable (r : Ready p q) (big : Hub q j) (off : ∀ i, x ≠ p i) (no : ¬SignalAt p q j x k m)
include r big off no

theorem total (many : n ≤ V.card+3) (ha : a ∈ V)
    (vis : Visible p q (merge q a.val j) k m x) :
    (2:ℝ)^(n+1)*magnitude p (delta q j a) x ≤ mass p q j x V := by
  have live : ∃ l, q l ≠ 0 := ⟨j,r.prepared.active j⟩
  have act := JointOrderPhysical.live r
    (show Directed q a.val j from ⟨(mem_erase.mp a.property).1,big _⟩)
  have test := (JointDoseCarry.normalized off live act k _).mp vis
  have cmp := test.trans (blank no many ha)
  have sp := slope_pos live off
  apply le_of_mul_le_mul_left _ (show 0 < 2*tol (m+n+2)*slope p q x^2 from
    mul_pos (mul_pos (by norm_num) (pos _)) (pow_pos sp 2))
  have eq : 2*tol (m+n+2)*(2:ℝ)^(n+1) = tol m := by
    rw [tol,tol,pow_add,pow_add,pow_succ]
    field_simp
    ring
  rw [mul_assoc _ (slope p q x ^ 2),mul_left_comm (slope p q x ^ 2),← mul_assoc,eq]
  unfold margin delta at cmp
  unfold JointBatchScale.mass delta
  linarith only [cmp]

theorem three (vis : Visible p q (merge q a.val j) k m x) :
    3 ≤ (high p q j x k m).card := by
  let S := high p q j x k m
  let V := Sᶜ
  have mem : ∀ u : ↥(senders j), Visible p q (merge q u.val j) k m x → u ∈ V := by
    intro u hu
    exact mem_compl.mpr fun g => (mem_filter.mp g).2.1 hu
  by_contra! few
  have size : n ≤ V.card+3 := by
    have e := card_add_card_compl S
    rw [Fintype.card_coe,JointMixedStar.count] at e
    change S.card < 3 at few
    unfold V
    omega
  obtain ⟨l,hl,maximal⟩ := V.exists_max_image (fun u => magnitude p (delta q j u) x)
    ⟨a,mem a vis⟩
  have cap : mass p q j x V ≤ n*magnitude p (delta q j l) x := by
    refine (sum_le_sum maximal).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have le := (card_le_univ V).trans (JointBatchRoster.card j)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le)
      ((norm_nonneg _).trans (le_max_right ..))
  have dominates (u : ↥(senders j)) (hu : Visible p q (merge q u.val j) k m x) :=
    (total r big off no size (mem u hu) hu).trans cap
  apply mem_compl.mp hl
  refine mem_filter.mpr ⟨mem_univ _,?_,dominates⟩
  intro bright
  have act := JointOrderPhysical.live r
    (show Directed q l.val j from ⟨(mem_erase.mp l.property).1,big _⟩)
  have lt : (n:ℝ) < 2^(n+1) := by
    exact_mod_cast (Nat.lt_succ_self n).trans (Nat.lt_two_pow_self (n := n+1))
  exact (mul_lt_mul_of_pos_right lt (JointDoseCarry.positive off act)).not_ge
    (dominates l bright)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchDull
