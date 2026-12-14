import Max.Hypotheses.Electrostatics.SixPairing

/-! # A common projective point on the three chords

A relation killing the third pair leaves a relation on two weighted
chord vectors. The first coordinate distinguishes a finite intersection
from parallel chords.
-/

namespace Max.Hypotheses.Electrostatics.SixPairing

open SevenSystem

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {σ : ι → ι}

def chord (p : ι → V) (q : ι → ℝ) (σ : ι → ι) (i : ι) : ℝ × V :=
  q (σ i) ^ 2 • ((1 : ℝ), p i) - q i ^ 2 • ((1 : ℝ), p (σ i))

omit [Fintype ι] in
theorem chord_ne (ne : ∀ i, σ i ≠ i) (hp : Function.Injective p)
    (hq : ∀ k, q k ≠ 0) (i : ι) : chord p q σ i ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  have first : q (σ i) ^ 2 = q i ^ 2 := by simpa using congrArg Prod.fst eq
  rw [first] at eq
  have last : q i ^ 2 • p i = q i ^ 2 • p (σ i) := congrArg Prod.snd eq
  exact ne i (hp (smul_right_injective V (pow_ne_zero 2 (hq i)) last.symm))

private theorem four (H : SixPairing p q σ) (size : Fintype.card ι = 6)
    (hq : ∀ k, q k ≠ 0) {i j : ι} (ji : j ≠ i) (nj : j ≠ σ i) :
    ∃ w ∈ zeroRelations p, w i = 1 ∧
      ∀ k, k ≠ i → k ≠ σ i → k ≠ j → k ≠ σ j → w k = 0 := by
  classical
  have ni : σ j ≠ i := fun h => nj (by rw [← h, H.involutive j])
  have nn := H.involutive.injective.ne ji
  let S : Finset ι := {i, σ i, j, σ j}
  have card : S.card = 4 := by
    simp [S, Ne.symm ji, (H.ne i).symm, (H.ne j).symm, Ne.symm nj, ni.symm, nn.symm]
  obtain ⟨b, _, out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < Finset.univ.card by rw [card, Finset.card_univ, size]; decide)
  simp [S] at out
  have ub : σ b ∉ S := by
    simp [S, H.involutive.injective.eq_iff, out]
    exact ⟨fun h => out.2.1 (by rw [← h, H.involutive b]),
      fun h => out.2.2.2 (by rw [← h, H.involutive b])⟩
  have cover : insert (σ b) (insert b S) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [H.ne b, ub]),
      Finset.card_insert_of_notMem (by simp [S, out]), card, size]
  obtain ⟨w, hw, wb, wi⟩ := H.separate b i (Ne.symm out.1)
    (fun h => out.2.1 (by rw [h, H.involutive b]))
  refine ⟨w, hw, wi, fun k ki nk kj mk => ?_⟩
  have hk := Finset.mem_univ k
  rw [← cover] at hk
  simp [S, ki, nk, kj, mk] at hk
  rcases hk with rfl | rfl
  · simpa [wb, hq] using H.law w hw b
  exact wb

theorem moments_sum (p : ι → V) (w : ι → ℝ) :
    moments p w = ∑ k, w k • ((1 : ℝ), p k) := by
  apply Prod.ext
  · change ∑ k, w k = LinearMap.fst ℝ ℝ V _
    rw [map_sum]
    simp
  change ∑ k, w k • p k = LinearMap.snd ℝ ℝ V _
  rw [map_sum]
  simp

omit [Fintype ι] in
theorem pair_sum (p : ι → V) {w : ι → ℝ} (k : ι) (n : q (σ k) ≠ 0)
    (h : q k ^ 2 * w k + q (σ k) ^ 2 * w (σ k) = 0) :
    w k • ((1 : ℝ), p k) + w (σ k) • ((1 : ℝ), p (σ k)) =
      (w k / q (σ k) ^ 2) • chord p q σ k := by
  have eq : w k / q (σ k) ^ 2 * q k ^ 2 = -w (σ k) := by
    field_simp [n]
    linear_combination h
  rw [chord, smul_sub, smul_smul, smul_smul, eq,
    div_mul_cancel₀ _ (pow_ne_zero 2 n), neg_smul, sub_neg_eq_add]

/-- The three lifted chords have the same projective direction. -/
theorem chord_proportional (H : SixPairing p q σ) (size : Fintype.card ι = 6)
    (hq : ∀ k, q k ≠ 0) (i j : ι) :
    ∃ a : ℝ, chord p q σ i = a • chord p q σ j := by
  classical
  by_cases ji : j = i
  · exact ⟨1, by rw [ji, one_smul]⟩
  by_cases nj : j = σ i
  · exact ⟨-1, by rw [nj, chord, chord, H.involutive i, neg_one_smul, neg_sub]⟩
  obtain ⟨w, hw, wi, zero⟩ := H.four size hq ji nj
  have ni : σ j ≠ i := fun h => nj (by rw [← h, H.involutive j])
  have nn := H.involutive.injective.ne ji
  let f (k : ι) := w k • ((1 : ℝ), p k)
  have sum : ∑ k ∈ ({i, σ i, j, σ j} : Finset ι), f k = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, zero k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2])]
    exact (moments_sum p w).symm.trans hw.1
  simp [Finset.sum_insert, Ne.symm ji, (H.ne i).symm, (H.ne j).symm,
    Ne.symm nj, ni.symm, nn.symm] at sum
  have factor (k) : f k + f (σ k) = (w k / q (σ k) ^ 2) • chord p q σ k :=
    pair_sum p k (hq _) (H.law _ hw k)
  rw [← add_assoc, factor, factor, wi, one_div] at sum
  refine ⟨-(q (σ i) ^ 2 * (w j / q (σ j) ^ 2)), ?_⟩
  rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left sum, smul_inv_smul₀
    (pow_ne_zero 2 (hq _))]

end
end Max.Hypotheses.Electrostatics.SixPairing
