import Navier.DragCapture.Visits
import Navier.ExactSumCapture.ScaledTotal

/-! A worker may consume any sublist or merge two workers. The reported word
uses the captured integer product, insertion, merge, scale and rounding kernels. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

/-- A schedule visits every emitted product with its multiplicity. -/
inductive Reduces : List Contribution → Plan → Prop where
  | empty : Reduces [] .zero
  | add {xs p} (prior : Reduces xs p) (t : Contribution) :
      Reduces (xs ++ [t]) (p.product t)
  | merge {xs ys p q} (left : Reduces xs p) (right : Reduces ys q) :
      Reduces (xs ++ ys) (p.merge q)
  | perm {xs ys p} (prior : Reduces xs p) (same : xs.Perm ys) : Reduces ys p

def serialPlan (xs : List Contribution) := xs.foldl Plan.product .zero

theorem Reduces.serial (xs : List Contribution) : Reduces xs (serialPlan xs) := by
  suffices ∀ (seed : List Contribution) (p : Plan), Reduces seed p →
      Reduces (seed ++ xs) (xs.foldl Plan.product p) by
    simpa only [List.nil_append, serialPlan] using this [] .zero .empty
  induction xs with
  | nil => simp
  | cons t ts ih =>
    intro seed p prior
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
      ih _ _ (prior.add t)

def finite (xs : List Contribution) := ∀ x ∈ xs, x.finite

variable {xs : List Contribution} {p q : Plan}

theorem Reduces.exact (h : Reduces xs p) (good : finite xs) :
    p.admitted ∧ p.smallPartials ∧ p.terms.length = xs.length ∧
      p.real = (xs.map Contribution.real).sum := by
  induction h with
  | empty => simp [Plan.admitted, Plan.smallPartials, Plan.terms, Plan.real]
  | add prior t ih =>
    obtain ⟨ok, small, n, eq⟩ := ih (fun _ hx => good _ (List.mem_append_left _ hx))
    have ft := good t (by simp)
    simp [Plan.admitted, Plan.smallPartials, Plan.terms, Plan.real, ok, small, ft, n, eq]
  | merge left right ihl ihr =>
    obtain ⟨ok, small, n, eq⟩ := ihl (fun _ hx => good _ (List.mem_append_left _ hx))
    obtain ⟨ok', small', m, eq'⟩ := ihr (fun _ hx => good _ (List.mem_append_right _ hx))
    simp [Plan.admitted, Plan.smallPartials, Plan.terms, Plan.real, ok, small, ok', small',
      n, m, eq, eq']
  | perm prior same ih =>
    obtain ⟨ok, small, n, eq⟩ := ih (fun _ hx => good _ (same.mem_iff.mp hx))
    exact ⟨ok, small, n.trans same.length_eq, eq.trans (same.map _).sum_eq⟩

/-- No local magnitude bounds on the partial sums. Even a transient total
outside binary64 is safe. The bit identity includes signed zero. -/
theorem Reduces.report (left : Reduces xs p) (right : Reduces xs q)
    (good : finite xs) (count : xs.length < 2^192)
    (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047) :
    Report.SameScaled p.run q.run a b 1#u32 (xs.map Contribution.real).sum := by
  obtain ⟨hp, sp, np, ep⟩ := left.exact good
  obtain ⟨hq, sq, nq, eq⟩ := right.exact good
  have room := p.capacity hp sp (np ▸ count)
  have same := p.same_real q hp hq room (q.capacity hq sq (nq ▸ count)) (ep.trans eq.symm)
  obtain ⟨w, z, run, valid, storedEq⟩ := p.exact_sum hp room
  apply Report.same_scaled run (same.symm.trans run) valid _ a b 1#u32 ha hb (by decide)
  change (stored z w : ℝ) / 2^4352 = _
  rw [storedEq, p.denotes hp, ep]

end
end Navier.DragCapture
