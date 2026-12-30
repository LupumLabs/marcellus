import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeatPrice

/-! # Bounded walks through actual matched endpoints

Specify one donor and a list of r others. From a retained root
follow the physical mates in any order for a fixed number of steps.
The record stores equalities of positions, original signs, and
membership in the same initial region. The requested incidences in
the surviving family are additional positive tests. They may disappear
when edges are removed, while the physical mate maps stay fixed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWalk

open Electrostatics JointWeakDeleteGeneric JointMixedNetwork JointMixedStar
open JointMixedMate JointMixedRepeat JointMixedStationary JointMixedScaleBudget JointMixedScales
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Slot (r : ℕ) := Option (Fin r)
abbrev Walk (m r : ℕ) := Fin m → Option (Slot r)
abbrev Record (m r : ℕ) := Walk m r → Bool × (Walk m r → Bool × Bool)
abbrev Requests (m r : ℕ) := Walk m r → Slot r → Bool
abbrev Code (m r : ℕ) := Record m r × Requests m r

variable {n r m a k L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {F : Finset (Edge n)} {D : Fin r → Fin n}
  {x y : Space}

def donor (i : Fin n) (D : Fin r → Fin n) (s : Slot r) := s.elim i D

def visit (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) (D : Fin r → Fin n)
    (x : Space) (u : Walk m r) :=
  (List.ofFn u).foldl (fun z b => b.elim z fun s => mate p q (donor i D s) j z) x

def stay (m r : ℕ) : Walk m r := fun _ => none

def step (m : ℕ) (s : Slot r) : Walk (m+1) r := Fin.cons (some s) (stay m r)

theorem begin_at (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n) (D : Fin r → Fin n)
    (x : Space) (m : ℕ) : visit p q j i D x (stay m r) = x := by
  induction m with
  | zero => simp [visit]
  | succ m ih =>
    rw [visit,List.ofFn_succ,List.foldl_cons]
    exact ih

theorem next (s : Slot r) :
    visit p q j i D x (step m s) = mate p q (donor i D s) j x := by
  rw [visit,List.ofFn_succ,List.foldl_cons]
  simp only [step,Fin.cons_zero,Fin.cons_succ,Option.elim_some]
  exact begin_at _ _ _ _ _ _ _

def wants (T : Finset Space) (F : Finset (Edge n)) (i : Fin n) (D : Fin r → Fin n)
    (v : Walk m r → Space) : Requests m r :=
  fun u s => decide (donor i D s ∈ donors T (v u) F)

variable [NeZero n]

def record (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (v : Walk m r → Space) : Record m r :=
  fun u => (plus p q (v u),fun w => (decide (v u = v w),
    decide (cell p q L (v u) = cell p q L (v w))))

def rule (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (m : ℕ) :
    Rule n (Code m) :=
  fun _ L i D b x F =>
    let v := visit (m := m) p q j i D x
    record p q L v = b.1 ∧ ∀ u s, b.2 u s = true → donor i D s ∈ donors T (v u) F

theorem mono (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (m : ℕ) :
    MonotoneRule (rule p q j T m) := by
  rintro r L i D b x U V sub ⟨eq,h⟩
  exact ⟨eq,fun u s yes => Finset.image_subset_image (Finset.filter_subset_filter _ sub) (h u s yes)⟩

abbrev Family (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (I : Finset (Fin n)) (k a m : ℕ) :=
  Repeated p q j T I k a (rule p q j T m)

theorem price (a m : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (k : ℕ), ∃ F, Family p q j T I k a m F ∧
        (pairs p q j T I).card ≤ F.card + (k*T.card + I.card * (C*n^(order a+1))) := by
  letI : ∀ r, Fintype (Code m r) := fun r => Fintype.ofFinite (Code m r)
  obtain ⟨C,h⟩ := JointMixedRepeatPrice.price a (Code m)
  exact ⟨C,fun r b sub T k => h r b sub T k _ (mono _ _ _ _ m)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedWalk
