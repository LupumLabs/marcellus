import Max.Hypotheses.PolyMax.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.WellFounded

/-! # Counting tuples with a prescribed pattern of equalities

We can compare counts after every identification of slots. Finite descending
induction then also compares counts with any exact kernel, in particular
with all slots distinct.
-/

namespace Max.Hypotheses.PolyMax.Projective.Pattern

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {α β : Type*} {b k : ℕ}

private theorem decompose {ι : Type*} [PartialOrder ι] [Fintype ι] (f : α → ι)
    (s : Finset α) (x : ι) :
    (s.filter fun a => x ≤ f a).card =
      (s.filter fun a => f a = x).card +
        ∑ y : ι with x < y, (s.filter fun a => f a = y).card := by
  have h (a : α) : (x ≤ f a ∧ ¬ f a = x) ↔ x < f a :=
    ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩
  rw [← card_filter_add_card_filter_not (s := s.filter fun a => x ≤ f a) (fun a => f a = x),
    filter_filter,filter_filter]
  simp_rw [h]
  congr 1
  · congr 1
    exact filter_congr fun _ _ => and_iff_right_of_imp fun e => le_of_eq e.symm
  · have map : MapsTo f (↑(s.filter fun a => x < f a) : Set α)
        (↑(univ.filter fun y => x < y) : Set ι) :=
      fun _ ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    rw [card_eq_sum_card_fiberwise map]
    refine sum_congr rfl fun y hy => ?_
    rw [filter_filter]
    congr 1
    exact filter_congr fun a _ => and_iff_right_of_imp fun e => by
      rw [e]; exact (mem_filter.mp hy).2

private theorem exact_of_le {ι : Type*} [PartialOrder ι] [Fintype ι]
    (f : α → ι) (g : β → ι) (s : Finset α) (t : Finset β)
    (h : ∀ x, (s.filter fun a => x ≤ f a).card = (t.filter fun a => x ≤ g a).card) (x : ι) :
    (s.filter fun a => f a = x).card = (t.filter fun a => g a = x).card := by
  have wf : WellFounded (fun a b : ι => b < a) := wellFounded_gt
  induction x using wf.induction with
  | h x ih =>
    have eq := h x
    rw [decompose f,decompose g] at eq
    have sum : (∑ y : ι with x < y, (s.filter fun a => f a = y).card) =
        ∑ y : ι with x < y, (t.filter fun a => g a = y).card :=
      sum_congr rfl fun y hy => ih y (mem_filter.mp hy).2
    rw [sum] at eq
    exact Nat.add_right_cancel eq

/-- Every equivalence relation on the slots comes from a surjection. -/
theorem enumerate (r : Setoid (Fin b)) :
    ∃ (k : ℕ) (e : Fin b → Fin k), Function.Surjective e ∧ Setoid.ker e = r := by
  obtain ⟨k,⟨f⟩⟩ := Finite.exists_equiv_fin (Quotient r)
  refine ⟨k, f ∘ Quotient.mk r, f.surjective.comp Quotient.mk_surjective, ?_⟩
  exact Setoid.ext fun i j => f.injective.eq_iff.trans Quotient.eq

theorem distinct_card [DecidableEq α] [DecidableEq β] (S : Finset (Fin b → α)) (T : Finset (Fin b → β))
    (h : ∀ {k : ℕ} (e : Fin b → Fin k), Function.Surjective e →
      (S.filter fun y => Setoid.ker e ≤ Setoid.ker y).card =
      (T.filter fun y => Setoid.ker e ≤ Setoid.ker y).card) :
    (S.filter Function.Injective).card = (T.filter Function.Injective).card := by
  letI : Finite (Setoid (Fin b)) := Finite.of_injective (fun r => r.r) (by
    intro r s e
    exact Setoid.ext fun a b => Iff.of_eq (congrFun (congrFun e a) b))
  letI := Fintype.ofFinite (Setoid (Fin b))
  have all (r : Setoid (Fin b)) : (S.filter fun y => r ≤ Setoid.ker y).card =
      (T.filter fun y => r ≤ Setoid.ker y).card := by
    obtain ⟨k,e,sur,rfl⟩ := enumerate r
    exact h e sur
  simpa only [← Setoid.injective_iff_ker_bot] using
    exact_of_le Setoid.ker Setoid.ker S T all ⊥

/-- Pulling back along a surjection counts all tuples satisfying the imposed equalities. -/
theorem pull_card {e : Fin b → Fin k} (sur : Function.Surjective e)
    {S : Finset (Fin b → α)} {T : Finset (Fin k → α)}
    (iff : ∀ y, y ∈ T ↔ y ∘ e ∈ S) :
    (S.filter fun y => Setoid.ker e ≤ Setoid.ker y).card = T.card := by
  symm
  refine card_bij (fun y _ => y ∘ e)
    (fun y hy => mem_filter.mpr ⟨(iff y).mp hy,fun _ _ he => congrArg y he⟩)
    (fun _ _ _ _ h => sur.injective_comp_right h) ?_
  intro z hz
  obtain ⟨mem,he⟩ := mem_filter.mp hz
  obtain ⟨a,ha⟩ := sur.hasRightInverse
  have eq : (z ∘ a) ∘ e = z := funext fun i => he (ha (e i))
  exact ⟨z ∘ a,(iff _).mpr (eq.symm ▸ mem),eq⟩

theorem alphabet (w : ℕ) :
    ((univ : Finset (Fin b → Fin w)).filter Function.Injective).card = w.descFactorial b := by
  have eq := Fintype.card_embedding_eq (α := Fin b) (β := Fin w)
  rw [Fintype.card_fin,Fintype.card_fin] at eq
  rw [← eq,← card_univ]
  symm
  exact card_bij (fun e _ => e.toFun)
    (fun e _ => mem_filter.mpr ⟨mem_univ _,e.injective⟩)
    (fun _ _ _ _ h => Function.Embedding.ext (congrFun h))
    (fun y hy => ⟨⟨y,(mem_filter.mp hy).2⟩,mem_univ _,rfl⟩)

end
end Max.Hypotheses.PolyMax.Projective.Pattern
