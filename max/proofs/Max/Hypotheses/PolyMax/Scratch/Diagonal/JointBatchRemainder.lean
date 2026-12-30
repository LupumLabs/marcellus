import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrace
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFork

/-! # One common exception across the two reuse counts

Cut only the summation domains. All tests, mates, receipts,
returns and original entries still use the unmodified T and F.
The surviving terms have disjoint copies with matched failures.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRemainder

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointOrderStar JointOrderReuse JointOrderCapacity JointDoseUncovered JointDoseNet
open JointBatchTrace JointBatchNet JointBatchMenu JointBatchReason JointBatchTrio Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y : Space} {d : Donors n} {k : Axis}
  {D : Labels n}

def removed (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) :=
  JointBatchRoll.rows p q j T F (2*n^17) 1 2 ∪
    (JointBatchCore.rare p q j T ∪ short p q j T F R h H)

def kept (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) :=
  T \ removed p q j T F R h H

def bill (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) :=
  JointBatchNet.due p q j T F R h H (kept p q j T F R h H)

theorem mem (hx : x ∈ kept p q j T F R h H) :
    x ∈ T ∧ Open p q j T F x ∧ x ∉ short p q j T F R h H := by
  obtain ⟨tx,out⟩ := mem_sdiff.mp hx
  exact ⟨tx,⟨fun h => out (mem_union_left _ (mem_filter.mpr ⟨tx,h⟩)),
    fun h => out (mem_union_right _ (mem_union_left _ h))⟩,
    fun h => out (mem_union_right _ (mem_union_right _ h))⟩

theorem pay (R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {F : Finset (Edge n)}, Ready p q → Hub q j →
      F ⊆ pool p q j T → Good p q j T (2*n^17) F → 6 < n →
      ∀ h H, net p q j T F R h H ≤ bill p q j T F R h H + K*n^60 := by
  obtain ⟨A,cap⟩ := JointBatchRoll.polynomial 2
  obtain ⟨B,tag⟩ := JointBatchTrace.count R
  obtain ⟨C,rare⟩ := JointBatchCore.fee
  refine ⟨2*(A*4+(C+B)),?_⟩
  intro n _ p q j T F r big sub good large h H
  have paid := cap r big sub good large (show 1 ≤ n^17 from pow_pos (NeZero.pos n) 17)
  have sz : (removed p q j T F R h H).card ≤ (A*4+(C+B))*n^59 := by
    apply (card_union_le ..).trans
    rw [add_mul,add_mul C]
    refine Nat.add_le_add ?_ ((card_union_le ..).trans
      (Nat.add_le_add ?_ (tag (j := j) r T F h H)))
    · rw [pow_one] at paid
      exact paid.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos n) (by decide)))
    exact (rare r big T).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (NeZero.pos n) (by decide)))
  apply (JointBatchNet.remove r big sub R h H (removed p q j T F R h H)).trans
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ sz).trans_eq (by ring)) _

theorem copies (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (hx : x ∈ kept p q j T F R h H) (inj : Function.Injective d)
    (each : ∀ s, let y := mate p q (d s) j x
      y ∈ kept p q j T F R h H ∧ d s ∈ rest p q j T F (2*n^17) H x y) (k : Axis) :
    ∃ D U, Trace p q j T F R h H d x k D U := by
  obtain ⟨tx,free,out⟩ := mem hx
  have active : applies T F d x :=
    ⟨inj,fun s => (mem_filter.mp (JointDoseUncovered.mem.mp (each s).2).1).1⟩
  exact extract r big rich tx active
    ⟨free,fun s => ⟨(each s).2,(mem (each s).1).2.1⟩⟩ out k

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRemainder
