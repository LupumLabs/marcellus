import Max.Hypotheses.PolyMax.Projective.Marked.Allocation

/-! # Counting common upper roots with two moment rows missing -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Marked

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ}
  {A : Finset (ℝ[X] × ℂ)} {z : ℝ[X] × ℂ → Fin a → ℂ}

private theorem fixed (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (ok : ∀ p ∈ A, p ∈ contacts t c α a)
    (rep : ∀ p ∈ A, Upper (z p) ∧ p.1.map Complex.ofRealHom = reconstruct (t 0) (z p))
    (i : Fin a) :
    ∑ p ∈ A, ∑ y ∈ atSlot (t 0) p.2 (z p) i,
      weightCount (offsets t) c (exponents i α) y ≤ (budget c).descFactorial a := by
  let f := fun p : ℝ[X] × ℂ => atSlot (t 0) p.2 (z p) i
  have read (p) (hp : p ∈ A) (y) (hy : y ∈ f p) :
      Upper y ∧ p.1.map Complex.ofRealHom = reconstruct (t 0) y ∧
      root (t 0) (y i) = p.2 := by
    obtain ⟨mem,tag⟩ := mem_filter.mp hy
    obtain ⟨e,_,rfl⟩ := mem_image.mp mem
    exact ⟨fun j => (rep p hp).1 (e j),
      (rep p hp).2.trans (reconstruct_perm (t 0) (z p) e).symm,tag⟩
  have dis : (↑A : Set (ℝ[X] × ℂ)).PairwiseDisjoint f := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro y h k
    obtain ⟨_,Q,u⟩ := read p hp y h
    obtain ⟨_,R,v⟩ := read q hq y k
    exact ne (Prod.ext (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      (Q.trans R.symm)) (u.symm.trans v))
  rw [← sum_biUnion dis]
  apply weighted_upper (offsets_strict ht) (offsets_zero t) nz (nonneg ha i)
  intro y hy
  obtain ⟨p,hp,mem⟩ := mem_biUnion.mp hy
  obtain ⟨up,eq,tag⟩ := read p hp y mem
  obtain ⟨_,size,pos,mom⟩ := solution (ok p hp)
  refine ⟨up,?_⟩
  unfold system
  rw [weights_at c α up tag]
  exact mom.ordered size pos eq up

/-- The cost is the product of the row binomials times the number of
occurrences of the marked root. Every choice of ordering works. -/
theorem weighted (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (ok : ∀ p ∈ A, p ∈ contacts t c α a)
    (rep : ∀ p ∈ A, Upper (z p) ∧ p.1.map Complex.ofRealHom = reconstruct (t 0) (z p)) :
    ∑ p ∈ A, contribution t c α p.2 (z p) ≤ a * (budget c).choose a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos a)
  rw [mul_sum]
  calc
    _ = ∑ p ∈ A, ∑ i, ∑ y ∈ atSlot (t 0) p.2 (z p) i,
        weightCount (offsets t) c (exponents i α) y :=
      sum_congr rfl fun p hp => marked_allocation t c α p.2 (rep p hp).1
    _ ≤ ∑ _i : Fin a, (budget c).descFactorial a := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => fixed ht nz ha ok rep i
    _ = _ := by simp [Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm]

theorem bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    (contacts t c α a).encard ≤ (a * (budget c).choose a : ℕ) := by
  apply encard_of_samples
  intro A ok
  have pick (p) (hp : p ∈ A) : ∃ y : Fin a → ℂ,
      Upper y ∧ p.1.map Complex.ofRealHom = reconstruct (t 0) y := by
    obtain ⟨monic,size,pos,_⟩ := ok p hp
    obtain ⟨y,up,eq,_⟩ := coordinates (t 0) monic size pos
    exact ⟨y,up,eq⟩
  choose! z hz using pick
  refine le_trans ?_ (weighted ht nz ha ok hz)
  rw [← show ∑ _p ∈ A, (1 : ℕ) = A.card by simp]
  exact sum_le_sum fun p hp => contribution_pos ht nz (ok p hp) (hz p hp).1 (hz p hp).2

end
end Max.Hypotheses.PolyMax.Projective.Moments.Marked
