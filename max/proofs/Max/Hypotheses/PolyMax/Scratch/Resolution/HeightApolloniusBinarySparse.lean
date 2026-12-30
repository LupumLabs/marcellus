import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryShared

/-! # A retained population with sparse polynomial zeros

Either the original sample has few zeros of every nonzero test,
or one irreducible equation contains many of its points. On that
part the two-equation bound controls every subsequent test at once.
This selection applies equally to static samples and transverse
ray arrivals, without assuming a prescribed supporting surface.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySparse

open HeightApolloniusBinaryFailure HeightApolloniusQuotient HeightApolloniusFactors
open HeightApolloniusRestriction HeightApolloniusJet MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {n d u w b : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {L : Finset (Option Space)} {S T : Set Space} {A P : Poly}

def Sparse (S : Set Space) (d b : ℕ) :=
  ∀ P : Poly, P.totalDegree ≤ d → (b : ℕ∞) < (S ∩ zeroSet P).encard → S ⊆ zeroSet P

structure Keep (S T : Set Space) (d u w b : ℕ) : Prop where
  sub : T ⊆ S
  big : (↑(2^(u+2) : ℕ) : ℕ∞) < T.encard
  margin : (↑(2^(w+1)*b) : ℕ∞) < T.encard
  sparse : Sparse T d b

theorem component (ev : Seen p q L S) (ir : Irreducible A) (da : A.totalDegree ≤ d) :
    Sparse (S ∩ zeroSet A) d (L.card*fee n d) := by
  intro P dp many
  by_cases div : A ∣ P
  · obtain ⟨Q,rfl⟩ := div
    intro x hx
    change read x (A*Q) = 0
    rw [map_mul,show read x A = 0 from hx.2,zero_mul]
  have both := zeros ev da dp (.inl (ir.isRelPrime_iff_not_dvd.mpr div))
  exfalso
  refine many.not_ge (le_trans (encard_mono ?_) both)
  exact fun _ h => ⟨h.1.1,h.1.2,h.2⟩

theorem select (ev : Seen p q L S) (d N : ℕ) :
    Sparse S d (d*N) ∨ ∃ T ⊆ S, (N : ℕ∞) < T.encard ∧ Sparse T d (L.card*fee n d) := by
  by_cases low : Sparse S d (d*N)
  · exact Or.inl low
  unfold Sparse at low
  push Not at low
  obtain ⟨P,deg,many,no⟩ := low
  have nz : P ≠ 0 := by
    intro e
    apply no
    intro x _
    change read x P = 0
    rw [e,map_zero]
  obtain ⟨F,size,good,hit⟩ := factors nz
  right
  by_contra! thin
  apply many.not_ge
  refine (HeightApolloniusAtlas.combine F zeroSet
    (fun x hx => hit x hx.2) ?_).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right N (size.trans deg)))
  intro A ha
  have a := component ev (good A ha).1
    ((totalDegree_le_of_dvd_of_isDomain (good A ha).2 nz).trans deg)
  refine le_trans (encard_mono (show _ ⊆ S ∩ zeroSet A from fun _ h => ⟨h.1.1,h.2⟩)) ?_
  exact le_of_not_gt fun big => thin _ inter_subset_left big a

theorem enough (take : Keep S T d u w b) (low : n ≤ 2^w) :
    (↑(2^(u+1)+n*b) : ℕ∞) < T.encard := by
  have margin := take.margin
  have big := take.big
  have size := Nat.mul_le_mul_right b low
  by_cases h : 2^(u+1) ≤ n*b
  · refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) margin
    rw [pow_succ 2 w,show 2^w*2*b = 2*(2^w*b) by ring]
    omega
  refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) big
  rw [pow_succ 2 (u+1)]
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySparse
