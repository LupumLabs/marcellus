import Max.Hypotheses.PolyMax.Projective.Boundary.System
import Max.Hypotheses.PolyMax.Projective.Total

/-! # Counting real marks with one moment row missing -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Boundary

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ} {p : ℝ[X] × ℝ}

/-- Nonnegative monic polynomials, positive at every node, with a
distinguished real root. A real root can have any even multiplicity. -/
def points (t c : Fin (n+1) → ℝ) (α : ℝ) (a : ℕ) : Set (ℝ[X] × ℝ) :=
  {p | p.1.Monic ∧ p.1.natDegree = 2*a ∧ (∀ x, 0 ≤ p.1.eval x) ∧
    (∀ j, 0 < p.1.eval (t j)) ∧ p.1.eval p.2 = 0 ∧
    ∀ k : ℕ, k+1 < 2*a → ∑ j, c j * t j^k / p.1.eval (t j)^α = 0}

structure Represents (t c : Fin (n+1) → ℝ) (α : ℝ) (p : ℝ[X] × ℝ)
    (k : Fin (n+1)) (y : Fin (a+1) → ℂ) : Prop where
  fac : p.1.map Complex.ofRealHom = reconstruct (t 0) y
  mark : root (t 0) (y 0) = (p.2 : ℂ)
  pole : NoPole (offsets t) y
  eq : system (offsets t) (cut c k) (exponents a α) y = 0

theorem represent (ht : StrictMono t) (h : p ∈ points t c α (a+1)) :
    ∃ k, ∃ y : Fin (a+1) → ℂ, Represents t c α p k y := by
  obtain ⟨monic,size,good,pos,hit,mom⟩ := h
  obtain ⟨y,fac,real,mark⟩ := coordinates_marked monic size good (pos 0) hit
  obtain ⟨pole,k,eq⟩ := ordered (α := α) (c := c) ht monic size pos fac real
    (fun i hi => mom i (by omega))
  exact ⟨k,y,fac,mark,pole,eq⟩

/-- Count the full product of row orders even at collisions, once per pair. -/
theorem weighted (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (A : Finset (ℝ[X] × ℝ)) (k : (ℝ[X] × ℝ) → Fin (n+1))
    (y : (ℝ[X] × ℝ) → Fin (a+1) → ℂ)
    (rep : ∀ p ∈ A, Represents t c α p (k p) (y p)) :
    ∑ p ∈ A, orderProduct (offsets t) (cut c (k p)) (exponents a α) (y p) ≤
      (n+1)*n^(a+1) := by
  have inj : Set.InjOn y A := by
    intro p hp q hq eq
    apply Prod.ext
    · apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      rw [(rep p hp).fac,(rep q hq).fac,eq]
    apply Complex.ofReal_injective
    rw [← (rep p hp).mark,← (rep q hq).mark,eq]
  rw [← sum_fiberwise A k,show (n+1)*n^(a+1) =
      ∑ _ : Fin (n+1), n^(a+1) by simp]
  refine sum_le_sum fun i _ => ?_
  let r := exponents a α
  let f := orderProduct (offsets t) (cut c i) r
  let B := A.filter fun p => k p = i
  have finite := finite_solutions (offsets_strict ht).injective (offsets_zero t)
    (cut_ne nz i) (fun j : Fin (a+1) => nonneg ha j)
  have sub : B.image y ⊆ finite.toFinset := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact finite.mem_toFinset.mpr ⟨(rep _ h).pole,by rw [← e]; exact (rep _ h).eq⟩
  calc
    _ = ∑ p ∈ B, f (y p) := by
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = ∑ z ∈ B.image y, f z := (sum_image (inj.mono (fun _ hp => (mem_filter.mp hp).1))).symm
    _ ≤ ∑ z ∈ finite.toFinset, f z := sum_le_sum_of_subset sub
    _ = n^(a+1) := total (offsets_strict ht) (offsets_zero t) (cut_ne nz i)
      (fun j => nonneg ha j) _ (fun z => finite.mem_toFinset)

/-- With N nodes the real boundary has at most N(N−1)^a marked points.
The cuts before all nodes and after all nodes coincide up to a global sign. -/
theorem bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    (points t c α a).encard ≤ ((n+1)*n^a : ℕ) := by
  apply encard_of_samples
  intro A ok
  cases a with
  | zero =>
    suffices A = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨monic,size,_,_,hit,_⟩ := ok p hp
    have one := monic.coeff_natDegree
    rw [size,Nat.mul_zero] at one
    rw [eq_C_of_natDegree_eq_zero (show p.1.natDegree = 0 from size),one] at hit
    simp at hit
  | succ a =>
    choose! k y rep using fun p hp => represent ht (ok p hp)
    refine le_trans ?_ (weighted ht nz ha A k y rep)
    rw [← show ∑ _p ∈ A, (1 : ℕ) = A.card by simp]
    exact sum_le_sum fun p hp => orderProduct_pos (offsets_strict ht).injective
      ⟨0,cut_ne nz _ _⟩ (rep p hp).pole (rep p hp).eq

end
end Max.Hypotheses.PolyMax.Projective.Moments.Boundary
