import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMatching

/-! # A derivative-free account on the original maximizing input

Retain the entire maximizing sample. At a record jump a definite
fraction must either pass the positive start test, lie on components
reaching half their local gap, or occur as disjoint opposite pairs
on the remaining weak components. Every such pair has both endpoints
in the short weak sample. Its component contains a singular position
of positive field norm. No derivative margin is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRecord

open Electrostatics Challenge SignSpread Finset Filter
open JointWeakDeleteCell JointWeakDeleteIndex JointWeakDeleteMatching JointWeakDeleteBits
open JointWeakDeletePair JointExponent JointBitBudget
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d l : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {δ τ : ℝ} {i j : Fin n} {x : Space}

def strong (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (l : ℕ) :=
  (JointWeakDeleteIndex.all p q).filter fun x => x ∉ JointWeak.weak p q τ l

def crowded (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (l : ℕ) :=
  (JointWeakDeleteIndex.all p q).filter fun x => x ∈ JointWeak.weak p q τ l

def short (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (l : ℕ) (δ : ℝ) :=
  (crowded p q τ l).filter (Short p q δ)

def escaping (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (l : ℕ) (δ : ℝ) :=
  (crowded p q τ l).filter fun x => ¬ Short p q δ x

theorem expand (full : DeleteStart.Full p q) (τ : ℝ) (l : ℕ) (δ : ℝ) :
    (short p q τ l δ).card + (escaping p q τ l δ).card + (strong p q τ l).card =
      maxCount n := by
  unfold short escaping
  rw [card_filter_add_card_filter_not]
  unfold crowded strong
  rw [card_filter_add_card_filter_not]
  exact (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full

theorem start (hx : x ∈ short p q τ l δ) :
    Equilibrium p q x ∧ x ∈ JointWeak.weak p q τ l ∧ Short p q δ x := by
  obtain ⟨mem,h⟩ := mem_filter.mp hx
  obtain ⟨hit,dim⟩ := mem_filter.mp mem
  exact ⟨(mem_all.mp hit).1,dim,h⟩

theorem exit (active : ∀ i, q i ≠ 0) (dp : 0 < δ) (hx : x ∈ escaping p q τ l δ) :
    Equilibrium p q x ∧ x ∈ JointWeak.weak p q τ l ∧
    ∃ y ∈ cell p q δ x, dist x y = Resolution.SplitScale.gap p x / 2 := by
  obtain ⟨mem,h⟩ := mem_filter.mp hx
  obtain ⟨hit,dim⟩ := mem_filter.mp mem
  have root := (mem_all.mp hit).1
  exact ⟨root,dim,escape ⟨0,active 0⟩ dp root h⟩

def Account (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (τ : ℝ) (l : ℕ) (δ : ℝ) :=
  ∃ k, Nonempty (Matching p q δ (short p q τ l δ) k) ∧
    maxCount n < 8*d*((strong p q τ l).card + (escaping p q τ l δ).card + k)

theorem record (hn : 2 ≤ n) (jump : DeleteRate.Jump n d) (data : Prepared.Data p q)
    (full : DeleteStart.Full p q) (dp : 0 < δ) (one : δ ≤ 1) (tn : 0 ≤ τ)
    (tol : τ ≤ JointWeakDeleteGuard.cost n δ) (l : ℕ) : Account p q d τ l δ := by
  obtain ⟨i,j,best⟩ := JointWeakDeletePair.choose hn p q
  obtain ⟨k,hit,size⟩ := lower (T := short p q τ l δ) hn data.inj data.active
    data.initial best dp one tn tol (fun _ h => start h)
  refine ⟨k,hit,jump.2.trans_le ?_⟩
  rw [show 8*d = 4*d*2 by ring,mul_assoc (4*d) 2]
  exact Nat.mul_le_mul_left _ (by have := expand full τ l δ; omega)

theorem schedule (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], DeleteRate.Jump n d →
      ∀ {p : Fin n → Space} {q : Fin n → ℝ}, Prepared.Data p q → DeleteStart.Full p q →
      ∀ l, Account p q d (inverse (cut (bits n d))) l (inverse (errorBits (bits n d))) := by
  filter_upwards [JointWeakDeleteBits.eventual hd,eventually_ge_atTop 2] with n pay hn
  intro inst jump p q data full
  exact record hn jump data full (pos _) (one _) (pos _).le pay

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRecord
