import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrio
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchCore

/-! # Repeat one actual quartet after the two-end payments

Every selected copy is unpaid at all of its original endpoints.
The first failed tests agree at corresponding entries, and the
selected axis has the same three additional sender names across
the disjoint rows. The exceptional set works for all quartets.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrace

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointOrderStar JointOrderReuse JointOrderCapacity JointDoseUncovered JointDoseNet
open JointBatchMenu JointBatchReason JointBatchTrio Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y : Space} {d : Donors n} {k : Axis}
  {D : Labels n}

abbrev Marks := Bool × (Fin 4 → Bool × Bool) ×
  (Column → Stage) × (Column → Fin 4 → Axis → JointBatchReason.Test) ×
  (Column → Fin 4 → Fin 4 → Bool)

def picked (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) (i u : Fin n) :=
  ∃ a b : ↥(senders j), a.val = i ∧ b.val = u ∧
    JointBatchCore.Pass p q j T F x (JointBatchOpposed.others a b)

def Open (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  ¬ covers p q j T F (2*n^17) 1 2 x ∧ x ∉ JointBatchCore.rare p q j T

def Unpaid (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (H : ℕ) (d : Donors n) (x : Space) :=
  Open p q j T F x ∧ ∀ s,
    let y := mate p q (d s) j x
    d s ∈ rest p q j T F (2*n^17) H x y ∧ Open p q j T F y

def mark (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) (d : Donors n) (x : Space) : Marks :=
  (decide (Unpaid p q j T F H d x),
    fun s => (decide (linked p q j T F x (mate p q (d s) j x)),
      decide (JointDosePaid.weak p q j T F R h x (mate p q (d s) j x))),
    fun a => stage p q j T F (2*n^17) (entry p q j d a x),
    fun a s k => JointBatchReason.test p q j (2*n^17) (entry p q j d a x) (d s) k,
    fun a s t => decide (picked p q j T F (entry p q j d a x) (d s) (d t)))

def label (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) (k : Axis) (d : Donors n) (x : Space) :=
  (mark p q j T F R h H d x, namesAt p q j x k (2*n^17))

def short (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) :=
  univ.biUnion fun k : Axis =>
    JointBatchTag.bill p q j T F (label p q j T F R h H k) (R*n^32)

theorem count (R : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → ∀ (T : Finset Space) (F : Finset (Edge n)) (h H : ℕ),
      (short p q j T F R h H).card ≤ K*n^59 := by
  obtain ⟨C,pay⟩ := JointBatchTag.count
  refine ⟨3*C*Fintype.card Marks*R,?_⟩
  intro n _ p q j r T F h H
  refine (card_biUnion_le_card_mul _ _ _ (fun k _ =>
    pay (j := j) r T F (label p q j T F R h H k) (R*n^32))).trans_eq ?_
  rw [card_univ,Fintype.card_prod,show Fintype.card Axis = 3 from Fintype.card_fin 3,
    show Fintype.card (Labels n) = n^3 by simp [Labels]]
  ring

structure Trace (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) (d : Donors n) (x : Space) (k : Axis)
    (D : Labels n) (U : Finset Space) : Prop where
  many : R*n^32 < U.card
  rows : Rows p q j T F d x U
  unpaid : ∀ z ∈ U, Unpaid p q j T F H d z
  same : ∀ z ∈ U, mark p q j T F R h H d z = mark p q j T F R h H d x
  witnesses : ∀ z ∈ U, Fits p q j z k (2*n^17) D

theorem extract (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (tx : x ∈ T) (active : applies T F d x) (unpaid : Unpaid p q j T F H d x)
    (away : x ∉ short p q j T F R h H) (k : Axis) :
    ∃ D U, Trace p q j T F R h H d x k D U := by
  have out : x ∉ JointBatchTag.bill p q j T F (label p q j T F R h H k) (R*n^32) :=
    fun hx => away (mem_biUnion.mpr ⟨k,mem_univ _,hx⟩)
  obtain ⟨U,many,rows,tag⟩ := JointBatchTag.copies r big rich tx active out
  refine ⟨namesAt p q j x k (2*n^17),U,many,rows,?_,
    fun z hz => congrArg Prod.fst (tag z hz),?_⟩
  · intro z hz
    have eq : decide (Unpaid p q j T F H d z) = decide (Unpaid p q j T F H d x) :=
      congrArg (fun t => t.1.1) (tag z hz)
    exact (decide_eq_decide.mp eq).mpr unpaid
  intro z hz
  have use := (rows.active z hz).2 0
  have dir := JointOrderSides.direction big rich.family.mixed use
  have off := (ends r dir (used r big rich.family.mixed use).1).1.1
  have eq : namesAt p q j z k (2*n^17) = namesAt p q j x k (2*n^17) :=
    congrArg Prod.snd (tag z hz)
  rw [← eq]
  exact roles r big off k _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchTrace
