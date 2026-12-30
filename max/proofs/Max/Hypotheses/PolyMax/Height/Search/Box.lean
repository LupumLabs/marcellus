import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-! # Finite quantification over signed integer boxes

Visit one coordinate at a time and stop on the first witness. This
avoids materializing the finite type of all arrays. Only the truth
value is exposed, so the enumeration order is immaterial.
-/

namespace Max.Hypotheses.PolyMax.Height.Search

set_option autoImplicit false

variable {σ : Type}

private def scan (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | n+1 => f lo || scan f (lo+1) n

private theorem scan_iff (f : ℕ → Bool) (lo n : ℕ) :
    scan f lo n = true ↔ ∃ i, lo ≤ i ∧ i ≤ lo + n ∧ f i = true := by
  induction n generalizing lo with
  | zero =>
    simp only [scan,Nat.add_zero]
    exact ⟨fun h => ⟨_,le_rfl,le_rfl,h⟩, fun ⟨i,a,b,h⟩ => le_antisymm b a ▸ h⟩
  | succ n ih =>
    rw [scan,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨i,a,b,h⟩)
      · exact ⟨lo,le_rfl,by omega,h⟩
      · exact ⟨i,by omega,by omega,h⟩
    rintro ⟨i,a,b,h⟩
    rcases a.eq_or_lt with rfl|lt
    · exact Or.inl h
    exact Or.inr ⟨i,lt,by omega,h⟩

private def signed (B : ℕ) (f : ℤ → Bool) :=
  f 0 || match B with
    | 0 => false
    | n+1 => scan (fun i => f i || f (-(i : ℤ))) 1 n

private theorem signed_iff (B : ℕ) (f : ℤ → Bool) :
    signed B f = true ↔ ∃ i : ℤ, i.natAbs ≤ B ∧ f i = true := by
  cases B with
  | zero => simp [signed]
  | succ n =>
    simp only [signed,Bool.or_eq_true,scan_iff]
    constructor
    · rintro (h|⟨i,a,b,h|h⟩)
      · exact ⟨0,by simp,h⟩
      · exact ⟨i,by omega,h⟩
      · exact ⟨-(i : ℤ),by omega,h⟩
    rintro ⟨i,a,h⟩
    by_cases z : i = 0
    · exact Or.inl (by rwa [← z])
    refine Or.inr ⟨i.natAbs,by omega,by omega,?_⟩
    rcases le_total 0 i with pos|neg
    · exact Or.inl (by rwa [show (i.natAbs : ℤ) = i by omega])
    · exact Or.inr (by rwa [show -(i.natAbs : ℤ) = i by omega])

variable [DecidableEq σ]

private def visit (B : ℕ) (f : (σ → ℤ) → Bool) (x : σ → ℤ) : List σ → Bool
  | [] => f x
  | i :: is => signed B fun a => visit B f (Function.update x i a) is

private theorem visit_iff (B : ℕ) (f : (σ → ℤ) → Bool) (x : σ → ℤ) (s : List σ) :
    visit B f x s = true ↔ ∃ y, (∀ i ∈ s, (y i : ℤ).natAbs ≤ B) ∧
      (∀ i ∉ s, y i = x i) ∧ f y = true := by
  induction s generalizing x with
  | nil =>
    constructor
    · exact fun h => ⟨x,by simp,fun _ _ => rfl,h⟩
    rintro ⟨y,_,he,h⟩
    have eq : y = x := funext fun i => he i (by simp)
    exact eq ▸ h
  | cons i s ih =>
    simp only [visit,signed_iff,ih,List.mem_cons]
    constructor
    · rintro ⟨a,small,y,bd,eq,h⟩
      refine ⟨y,fun j hj => ?_,fun j hj => ?_,h⟩
      · rcases hj with rfl|hj
        · by_cases hin : j ∈ s
          · exact bd j hin
          · simpa [eq j hin] using small
        exact bd j hj
      · exact (eq _ (fun h => hj (Or.inr h))).trans (Function.update_of_ne
          (fun e => hj (Or.inl e)) _ _)
    rintro ⟨y,bd,eq,h⟩
    refine ⟨y i,bd _ (Or.inl rfl),y,fun j hj => bd j (Or.inr hj),fun j hj => ?_,h⟩
    by_cases he : j = i
    · simp [he]
    rw [Function.update_of_ne he,eq j (by simp [he,hj])]

private def anyOn (s : Multiset σ) (B : ℕ) (f : (σ → ℤ) → Bool) : Bool :=
  Quotient.liftOn s (visit B f 0) (by
    intro a b h
    have perm : a.Perm b := h
    apply Bool.eq_iff_iff.mpr
    simp only [visit_iff,perm.mem_iff])

private theorem anyOn_iff (s : Multiset σ) (B : ℕ) (f : (σ → ℤ) → Bool) :
    anyOn s B f = true ↔ ∃ y, (∀ i ∈ s, (y i : ℤ).natAbs ≤ B) ∧
      (∀ i ∉ s, y i = 0) ∧ f y = true := by
  induction s using Quotient.inductionOn with
  | _ l => exact visit_iff B f 0 l

variable [Fintype σ]

def anyBox (B : ℕ) (f : (σ → ℤ) → Bool) : Bool :=
  anyOn Finset.univ.val B f

theorem anyBox_iff (B : ℕ) (f : (σ → ℤ) → Bool) :
    anyBox B f = true ↔ ∃ u : σ → ℤ, (∀ i, (u i).natAbs ≤ B) ∧ f u = true := by
  simp [anyBox,anyOn_iff]

end Max.Hypotheses.PolyMax.Height.Search
