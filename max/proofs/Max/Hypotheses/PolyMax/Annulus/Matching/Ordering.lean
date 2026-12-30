import Max.Hypotheses.PolyMax.Annulus.Path.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-! # Inserting a neighbor in the ordering

Inserting a label adjacent to one already present can create at most two
new crossings. It creates none on a range that treats the pair identically.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

open Finset
open scoped Classical

set_option autoImplicit false

noncomputable section

variable {α : Type} {n : ℕ}

/-- Contribution of an individual edge to a crossing count. -/
def step (s : Set α) (x y : α) : ℕ := if ¬ (x ∈ s ↔ y ∈ s) then 1 else 0

/-- Crossing count on an ordered list of labels. -/
def toll (s : Set α) : List α → ℕ
  | [] | [_] => 0
  | x :: y :: l => step s x y + toll s (y :: l)

private theorem detour (s : Set α) (z x y : α) :
    step s z x + step s x y ≤ step s z y + 2 * step s x y := by
  by_cases zx : z ∈ s <;> by_cases xx : x ∈ s <;> by_cases yx : y ∈ s <;>
    simp [step, zx, xx, yx]

private theorem splice (s : Set α) (x y : α) (l t : List α) :
    toll s (l ++ x :: y :: t) ≤ toll s (l ++ y :: t) + 2 * step s x y := by
  induction l with
  | nil =>
    rw [List.nil_append, List.nil_append, toll]
    omega
  | cons z l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append, List.nil_append, toll]
      have := detour s z x y
      omega
    | cons w l =>
      simp only [List.cons_append, toll] at ih ⊢
      omega

/-- A simultaneous insertion estimate for all ranges, preserving the enumeration. -/
theorem insert_near [DecidableEq α] {l : List α} {x y : α}
    (uniq : l.Nodup) (ox : x ∉ l) (hy : y ∈ l) :
    ∃ t : List α, t.Nodup ∧ t.toFinset = insert x l.toFinset ∧
      ∀ s, toll s t ≤ toll s l + 2 * step s x y := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
  refine ⟨u ++ x :: y :: v, List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨ox, uniq⟩),
    ?_, fun s => splice s x y u v⟩
  ext i
  simp only [List.mem_toFinset, List.mem_append, List.mem_cons, mem_insert]
  exact or_left_comm

private theorem toll_ofFn (s : Set α) (f : Fin n → α) :
    toll s (List.ofFn f) = ∑ i, step s (f (Path.src i)) (f (Path.dst i)) := by
  induction n with
  | zero => simp [toll]
  | succ n ih =>
    cases n with
    | zero => simp [List.ofFn_succ, toll]
    | succ n =>
      rw [List.ofFn_succ, List.ofFn_succ, toll,
        ← List.ofFn_succ (f := fun i : Fin (n+1) => f i.succ), ih]
      exact (Fin.sum_univ_succ
        (fun i : Fin (n+1) => step s (f i.castSucc) (f i.succ))).symm

private theorem enumerate {l : List α} (uniq : l.Nodup) (size : l.length = n) :
    ∃ f : Fin n → α, Function.Injective f ∧ List.ofFn f = l := by
  subst n
  exact ⟨l.get, List.nodup_iff_injective_get.mp uniq, List.ofFn_get l⟩

/-- Translate a complete ordering of the labels to a permutation, preserving
all crossing counts exactly. -/
theorem ordering {l : List (Fin n)} (uniq : l.Nodup) (all : l.toFinset = univ) :
    ∃ e : Equiv.Perm (Fin n), ∀ s : Set (Fin n), Path.crossings (e ⁻¹' s) = toll s l := by
  have size : l.length = n := by
    rw [← List.toFinset_card_of_nodup uniq, all, card_univ, Fintype.card_fin]
  obtain ⟨f, inj, eq⟩ := enumerate uniq size
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩)
  refine ⟨e, fun s => ?_⟩
  rw [Path.crossings, card_filter, ← eq, toll_ofFn]
  exact sum_congr rfl fun i _ => by
    simp only [step, Set.mem_preimage, e, Equiv.ofBijective_apply]

end

end Max.Hypotheses.PolyMax.Annulus.Matching
