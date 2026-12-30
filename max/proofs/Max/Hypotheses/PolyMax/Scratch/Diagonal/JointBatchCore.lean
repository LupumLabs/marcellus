import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPlane

/-! # A single real comparison with no leading-size assumption

After a common polynomial payment, a cheap compatible pivot
cannot leave only one donor outside its pool. If there are two
then the signed near cancellation and three-site determinant
hold on the original row. No second anchor or exposure margin
is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchCore

open Electrostatics Conditioned Resolution.SplitScale SignSpread.EventModel
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine JointMixedLinear
open JointWeakDeleteMerge (merge)
open JointMixedNetwork JointMixedStar JointMixedMate JointMixedGroupPrice
open JointOrderReuse JointOrderScale JointOrderStar JointMixedRegularTest JointMixedSliceMap
open JointDoseSign (signed)
open JointBatchMerge JointBatchResponse JointBatchProbe JointBatchAnchor
open JointBatchAxis JointBatchOpposed JointBatchPlane Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j i u : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {k : Axis} {w : Point}
  {V : Finset ↥(senders j)} {a b l : ↥(senders j)}

def width (n : ℕ) := 3*(2*n^17)+40+n^17+4

def rare (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) :=
  JointBatchSparse.exception p q j T (JointBatchPay.depth n) (width n)

theorem fee :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n}, Ready p q → Hub q j → ∀ T, (rare p q j T).card ≤ K*n^54 := by
  obtain ⟨K,bound⟩ := JointBatchSparse.cost
  refine ⟨63^3*K,?_⟩
  intro n _ p q j r big T
  have size : JointBatchPay.depth n+width n+7 ≤ 63*n^17 := by
    have le := Nat.le_self_pow (by decide : 17 ≠ 0) n
    have pos := NeZero.pos n
    unfold JointBatchPay.depth width
    omega
  exact (bound r big T (JointBatchPay.depth n) (width n)).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 3)).trans_eq (by ring))

def Pass (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) (V : Finset ↥(senders j)) :=
  ∃ i y k w, JointDoseOutside.Probe p q j T F (2*n^17) i x y k w ∅ ∧ ∃ l ∈ V,
    Pivotal p q j k (JointBatchPay.depth n) x V l ∧
    0 < minor p q (merge q i j) k x * signed p q j k x l.val ∧
    toll p q i j k x w.2 l ≤ 99/100

def Narrow (p : Fin n → Space) (q : Fin n → ℝ) (j i u : Fin n) (x : Space) :=
  Slab p j i u (n^17) x ∧ ∃ e : Space, ‖e‖ = 1 ∧ transverse e (x-p j) = 0 ∧
    let U := side p q x e i
    let V := side p q x e u
    tol (3*(2*n^17)+42)*(gap p x*slope p q x) < min ‖U‖ ‖V‖ ∧
      ‖U+V‖ < tol (n^17)*min ‖U‖ ‖V‖

variable (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (out : x ∉ rare p q j T)
include r big rich good out

theorem control (pass : Pass p q j T F x V) :
    Equilibrium p q x ∧ 0 < slope p q x ∧
      |(J p q x).det| ≤ tol (3*(2*n^17)+40)*slope p q x^3 ∧
      (∃ i k, Visible p q (merge q i j) k (2*n^17) x) ∧
      JointBatchScale.mass p q j x V < tol (width n)*(gap p x*slope p q x) := by
  obtain ⟨i,y,k,w,h,l,hl,piv,sg,low⟩ := pass
  have active := (mem_filter.mp h.anchor).1
  obtain ⟨root,quiet⟩ := JointOrderSides.quiet r big rich active
  have sp := slope_pos ⟨i,r.prepared.active i⟩ root.1
  have le : 3*(2*n^17)+40 ≤ 10*n^18+86 := by
    have := Nat.pow_le_pow_right (NeZero.pos n) (by decide : 17 ≤ 18)
    omega
  refine ⟨root,sp,quiet.le.trans (mul_le_mul_of_nonneg_right (JointOrderPivot.mono le)
    (pow_pos sp _).le),⟨i,k,h.vis⟩,?_⟩
  have hi : margin p q j (JointBatchPay.depth n) x {l} <
      |JointBatchResponse.value p q j k x {l}| := by
    rw [JointBatchResponse.value,sum_singleton]
    have mono := JointBatchResponse.mono p q (JointBatchPay.depth n) x
      (singleton_subset_iff.mpr hl)
    have nn := JointBatchResponse.nonneg p q j (JointBatchPay.depth n) x V
    unfold Pivotal at piv
    linarith only [mono,nn,piv]
  have sig := JointBatchResponse.one root.1 hi (by
    rw [JointBatchResponse.value,sum_singleton]
    exact sg)
  have ok := claim r big rich.family.mixed good h sig (by rw [sum_singleton]; exact low)
  simp only [send,sum_singleton,delta,add_sub_cancel] at ok
  exact JointBatchSparse.weak r big (good.start active).1 out ok piv

theorem count (pass : Pass p q j T F x V) : V.card+3 ≤ n := by
  obtain ⟨root,sp,quiet,⟨i,k,vis⟩,low⟩ := control r big rich good out pass
  by_contra! few
  have le : 3*(2*n^17)+42 ≤ width n := by unfold width; omega
  exact (JointBatchRadial.lower root sp quiet vis (V := V) (by omega)).not_ge
    (low.le.trans (mul_le_mul_of_nonneg_right (JointOrderPivot.mono le)
      (mul_pos (gap_pos root.1) sp).le))

theorem two (ne : a ≠ b) (pass : Pass p q j T F x (others a b)) :
    Narrow p q j a.val b.val x := by
  obtain ⟨root,sp,quiet,⟨i,k,vis⟩,low⟩ := control r big rich good out pass
  obtain ⟨e,he,zero⟩ := JointBatchRadial.ray root.1 j
  have h := opposition (s := n^17) root sp quiet vis he zero ne low
  exact ⟨slab root.1 r.prepared.active he zero h.2,e,he,zero,h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchCore
