import Max.Hypotheses.PolyMax.Challenge.Fixed
import Max.Hypotheses.PolyMax.Challenge.Neutral.Test

/-! # The neutral Maxwell record and the role of the dipole

For n ≥ 2, the neutral record lies between the unrestricted records at
n−1 and n sites, with strict inequality on the right. The neutral
integer test is equivalent to the full conjecture at the same exponent.

For n ≥ 2, one integer progression visits every count attained with a
nonzero dipole. Even prescribing a budget for all short relations other
than neutrality leaves that spectrum unchanged.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Neutral

open Electrostatics Fixed Path

set_option autoImplicit false
noncomputable section

variable {n k h : ℕ} {q : Fin n → ℝ} {p : Fin n → Space}

theorem constraints (hn : 2 ≤ n) (net : ∑ i, q i = 0) (r : Realizes p q k) :
    n-2 ≤ k ∧ k ≤ maximum n ∧ k%2 = n%2 := by
  have lo := r.lower
  have par := r.parity
  rw [baseline,if_pos net] at lo par
  exact ⟨lo,r.upper.trans (le_maximum r.active net),by omega⟩

theorem trajectory (hn : 2 ≤ n) (h : ℕ) :
    ∃ (S : Trajectory n) (K : ℕ → ℕ), Walk (n-1) (maximum n) (n-2) K ∧
      (∀ j, ∃ C : Certificate n (K j), Exact h C ∧ C.sites = S.sites j ∧ C.charges = S.weights) ∧
      ∀ m, (∃ j, K j = m) ↔ n-2 ≤ m ∧ m ≤ maximum n ∧ m%2 = n%2 := by
  obtain ⟨u,active,zero,d,eq⟩ := integer_maximum hn h
  obtain ⟨S,K,w,walk,each⟩ := integer_trajectory (by omega) u active
  have mass : ∑ i, (u i : ℝ) = 0 := by exact_mod_cast zero
  rw [eq,baseline,if_pos mass,show n-2+1 = n-1 by omega] at walk
  have samples (j) : ∃ C : Certificate n (K j),
      Exact h C ∧ C.sites = S.sites j ∧ C.charges = S.weights := by
    obtain ⟨C,v,a,b,gp,card⟩ := each j
    have same : charges C = fun i => (u i : ℝ) := by funext i; simp only [charges,b]
    exact ⟨C,⟨v,by rwa [same],by rwa [b],by rwa [same],by rwa [same]⟩,a,b.trans w.symm⟩
  refine ⟨S,K,walk,samples,fun m => ?_⟩
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨_,v,_⟩ := samples j
    exact constraints hn v.zero v.realizes
  rintro ⟨lo,hi,par⟩
  exact walk.visit lo hi (by omega)

theorem certified_spectrum (hn : 2 ≤ n) (h : ℕ) :
    (∃ C : Certificate n k, Exact h C) ↔ n-2 ≤ k ∧ k ≤ maximum n ∧ k%2 = n%2 := by
  constructor
  · rintro ⟨_,v⟩
    exact constraints hn v.zero v.realizes
  intro allowed
  obtain ⟨_,_,_,samples,visits⟩ := trajectory hn h
  obtain ⟨j,rfl⟩ := (visits k).mpr allowed
  obtain ⟨C,v,_⟩ := samples j
  exact ⟨C,v⟩

theorem spectrum (hn : 2 ≤ n) :
    (∃ (q : Fin n → ℝ) (p : Fin n → Space), (∑ i, q i) = 0 ∧ Realizes p q k) ↔
      n-2 ≤ k ∧ k ≤ maximum n ∧ k%2 = n%2 := by
  constructor
  · rintro ⟨_,_,net,r⟩
    exact constraints hn net r
  intro allowed
  obtain ⟨_,v⟩ := (certified_spectrum hn 0).mpr allowed
  exact ⟨_,_,v.zero,v.realizes⟩

end
end Max.Hypotheses.PolyMax.Challenge.Neutral
