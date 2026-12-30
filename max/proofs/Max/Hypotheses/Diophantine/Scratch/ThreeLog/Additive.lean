import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Orbit
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Bezout

/-! # Rational plane zero estimate for a sum of two finite sets

For each irreducible factor choose a translate relatively prime to that factor.
Bézout bounds the points lying on this factor by its degree times the original
degree. Partitioning the test set at each step gives the square bound without
choosing a generic linear combination of translates.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Additive

open MvPolynomial ThreeLogZeroAndDeterminantHypotheses Filtration Triangle
open Interpolate Translation Orbit

set_option autoImplicit false
noncomputable section

variable {p : Plane} {A B : Finset Point} {d e : ℕ}

theorem wide_mono (h : Wide A d) (he : e ≤ d) : Wide A e :=
  fun c hc => he.trans_lt (h c hc)

theorem nonempty (h : Wide A d) : A.Nonempty := by
  obtain ⟨_, hi⟩ := Finset.card_pos.mp
    (Nat.zero_le d |>.trans_lt (h (1, 0) (by simp)))
  obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hi
  exact ⟨x, hx⟩

/-- Restrict the possible simultaneous zeros to a single auxiliary plane curve. -/
theorem cut (hp : p ≠ 0) (hA : Wide A p.totalDegree)
    (hz : ∀ a ∈ A, ∀ b ∈ B, atPoint (a + b) p = 0) (g : Plane) :
    g ≠ 0 → ∀ s : Finset Point, s ⊆ B → (∀ x ∈ s, atPoint x g = 0) →
      s.card ≤ g.totalDegree * p.totalDegree := by
  have ha (a) (ha : a ∈ A) (x) (hx : x ∈ B) : atPoint x (translate2 a p) = 0 := by
    rw [eval_shift, add_comm x a]
    exact hz a ha x hx
  induction g using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => (h rfl).elim
  | h₂ g unit =>
    intro _ s _ hs
    have e : s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      exact (unit.map (atPoint x)).ne_zero (hs x hx)
    simp [e]
  | h₃ g f hg hf ih =>
    intro _ s sub hs
    obtain ⟨a, aA, cop⟩ := escape hp hA hf.irreducible
    have hf₀ (x) (hx : x ∈ s.filter (fun x => atPoint x f = 0)) : atPoint x f = 0 :=
      (Finset.mem_filter.mp hx).2
    have ht (x) (hx : x ∈ s.filter (fun x => atPoint x f = 0)) :
        atPoint x (translate2 a p) = 0 := ha a aA x (sub (Finset.mem_filter.mp hx).1)
    obtain ⟨nza, da⟩ := shift_degree a hp
    have h₁ := Bezout.plane hf.ne_zero nza cop hf₀ ht
    rw [da] at h₁
    have h₂ := ih hg (s.filter fun x => ¬ atPoint x f = 0)
      ((Finset.filter_subset ..).trans sub) (by
        intro x hx
        obtain ⟨hx, hn⟩ := Finset.mem_filter.mp hx
        have h := hs x hx
        rw [map_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hn)
    rw [totalDegree_mul_of_isDomain hf.ne_zero hg, add_mul,
      ← Finset.card_filter_add_card_filter_not (s := s) (fun x => atPoint x f = 0)]
    exact Nat.add_le_add h₁ h₂

/-- A nonzero plane polynomial vanishing on A+B, with every nonzero projection
of A larger than its degree, forces B to contain at most the squared degree points. -/
theorem bound (hp : p ≠ 0) (hA : Wide A p.totalDegree)
    (hz : ∀ a ∈ A, ∀ b ∈ B, atPoint (a + b) p = 0) :
    B.card ≤ p.totalDegree ^ 2 := by
  obtain ⟨a, ha⟩ := nonempty hA
  obtain ⟨hn, hd⟩ := shift_degree a hp
  have h := cut hp hA hz (translate2 a p) hn B (Finset.Subset.refl _) (by
    intro x hx
    rw [eval_shift, add_comm x a]
    exact hz a ha x hx)
  rwa [hd, ← sq] at h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Additive
