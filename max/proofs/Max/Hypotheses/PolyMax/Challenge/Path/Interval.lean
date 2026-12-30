import Max.Hypotheses.PolyMax.Challenge.Path.Trajectory
import Max.Hypotheses.PolyMax.Challenge.Gluing.Positive
import Max.Hypotheses.PolyMax.Challenge.Gluing.Maximum

/-! # Realizing all intermediate counts on one integer trajectory -/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Gluing

set_option autoImplicit false

variable {n k m : ℕ}

private theorem same_sign {x y z : ℝ} (a : 0 < x*y) (b : 0 < y*z) : 0 < x*z := by
  have pos := mul_pos a b
  rw [show x*y*(y*z) = x*z*y^2 by ring] at pos
  exact pos_of_mul_pos_left pos (sq_nonneg _)

/-- Preserve the individual charge signs and the sign of their sum.
All samples use the very same integer strengths. -/
theorem trajectory (A : Sample n k) (h : ℕ) :
    ∃ l ≤ n-1, ∃ (S : Trajectory n) (K : ℕ → ℕ), Walk n k l K ∧ S.Certified h K ∧
      (∀ i, 0 < A.q i * (S.weights i : ℝ)) ∧
      0 < (∑ i, A.q i) * (∑ i, (S.weights i : ℝ)) := by
  obtain ⟨q,sg,mass,l,le,c,f,s,H⟩ := descend A
  obtain ⟨a,b,K,walk,ray⟩ := H.ray s
  obtain ⟨S,ok,sign,net⟩ := ray.integer h
  exact ⟨l,le,S,K,walk,ok,fun i => same_sign (sg i) (sign i),same_sign mass net⟩

/-- A single arithmetic ray visits every count allowed by the record
and parity between n−1 and the record. -/
theorem record_trajectory (h : ℕ) (hn : 0 < n) :
    ∃ (S : Trajectory n) (K : ℕ → ℕ), S.Certified h K ∧
      (∃ l ≤ n-1, Walk n (maxCount n) l K) ∧
      ∀ m, n-1 ≤ m → m ≤ maxCount n → (m+1)%2 = n%2 → ∃ j, K j = m := by
  obtain ⟨C,v,p,s,net,count⟩ := maxCount_certified h hn
  obtain ⟨A,_,_⟩ := Sample.of_exact (show Exact h C from ⟨v,p,s,net,count⟩)
  obtain ⟨l,le,S,K,walk,ok,_⟩ := trajectory A h
  exact ⟨S,K,ok,⟨l,le,walk⟩,fun _ lo => walk.visit (le.trans lo)⟩

theorem certified (h : ℕ) (hn : 0 < n) (lo : n-1 ≤ m) (hi : m ≤ maxCount n)
    (parity : (m+1)%2 = n%2) : ∃ C : Certificate n m, Exact h C := by
  obtain ⟨S,K,ok,_,visits⟩ := record_trajectory h hn
  obtain ⟨j,rfl⟩ := visits _ lo hi parity
  obtain ⟨C,pass,_⟩ := ok j
  exact ⟨C,pass⟩

/-- One positive charge vector works for the entire lower interval. -/
theorem positive_trajectory (h : ℕ) (hn : 0 < n) :
    ∃ (S : Trajectory n) (K : ℕ → ℕ), S.Certified h K ∧
      (∀ i, 0 < S.weights i) ∧
      ∀ m, n-1 ≤ m → m ≤ n-1 + 20*((n-1)/4) → (m+1)%2 = n%2 → ∃ j, K j = m := by
  obtain ⟨L,big,C,exactC,pos⟩ := positive_linear h hn
  obtain ⟨A,_,eq⟩ := Sample.of_exact exactC
  obtain ⟨l,le,S,K,walk,ok,sign,_⟩ := trajectory A h
  refine ⟨S,K,ok,fun i => ?_,fun _ lo hi => walk.visit (le.trans lo) (hi.trans big)⟩
  rw [eq] at sign
  exact Int.cast_pos.mp (pos_of_mul_pos_right (sign i) (pos i).le)

end Max.Hypotheses.PolyMax.Challenge.Path
