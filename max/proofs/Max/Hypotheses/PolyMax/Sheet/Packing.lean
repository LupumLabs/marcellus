import Max.Hypotheses.PolyMax.Sheet.Packing.Blocks
import Max.Hypotheses.PolyMax.Sheet.Packing.Score
import Max.Hypotheses.PolyMax.Sheet.Packing.Weights

/-! # A fixed family of blocks for the positive-orthant test

Choose the nearest neighbors and the blocks before the observation point
and the softening parameter are given. For each observation discard the
one possible block containing a nearest site and average over the rest.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

private theorem cheap {C : ℝ} (hc : 1 ≤ C) (F : Finset (Finset (Fin n)))
    (pair : (F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (big : budget * C + 1 < F.card) (k : Fin n)
    (w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i)
    (bd : ∑ i ∈ univ.erase k, w i ≤ budget) :
    ∃ E ∈ F, k ∉ E ∧ ∑ i ∈ E, w i ≤ (1 : ℝ) / C := by
  let G := F.filter fun E => k ∉ E
  have one : (F.filter fun E => k ∈ E).card ≤ 1 := by
    refine card_le_one.mpr fun A hA B hB => ?_
    obtain ⟨ha, ka⟩ := mem_filter.mp hA
    obtain ⟨hb, kb⟩ := mem_filter.mp hB
    by_contra ne
    exact (Finset.disjoint_left.mp (pair ha hb ne) ka kb)
  have size : F.card ≤ 1 + G.card := by
    rw [← card_filter_add_card_filter_not (s := F) (fun E => k ∈ E)]
    exact Nat.add_le_add_right one _
  have size' : (F.card : ℝ) ≤ 1 + G.card := by exact_mod_cast size
  have pc := zero_lt_one.trans_le hc
  have many : budget ≤ (G.card : ℝ) * (1 / C) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ pc]
    linarith only [big, size']
  have ne : G.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0 : ℝ) < G.card by linarith [mul_pos budget_pos pc])
  have sub : G.biUnion id ⊆ univ.erase k := by
    intro i hi
    obtain ⟨E, hE, he⟩ := mem_biUnion.mp hi
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact (mem_filter.mp hE).2 he
  have dis : (G : Set (Finset (Fin n))).PairwiseDisjoint id :=
    fun _ ha _ hb => pair (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have le : (∑ E ∈ G, ∑ i ∈ E, w i) ≤ ∑ _ ∈ G, (1 : ℝ) / C := by
    rw [← sum_biUnion (t := fun E => E) (f := w) dis, sum_const, nsmul_eq_mul]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)).trans (bd.trans many)
  obtain ⟨E, hE, leE⟩ := exists_le_of_sum_le ne le
  exact ⟨E, (mem_filter.mp hE).1, (mem_filter.mp hE).2, leE⟩

/-- Large test blocks with external references and a uniform bound on the best score. -/
def Blocks (C : ℝ) (L : ℕ) : Prop :=
  ∀ n : ℕ, L ≤ n → ∀ p : Fin n → Space, Function.Injective p →
    ∀ j : Fin n, ∃ (h : Fin n → Fin n) (𝓔 : Finset (Finset (Fin n))),
      𝓔.card ≤ L ∧
      (∀ E ∈ 𝓔, j ∉ E ∧ n ≤ L * E.card ∧ ∀ i ∈ E, h i ∉ E) ∧
      ∀ (x : Space) (t : ℝ), 0 < t →
        ∃ E ∈ 𝓔, ∃ k : Fin n, k ∉ E ∧ (∀ i, d p t x k ≤ d p t x i) ∧
          ∑ i ∈ E, (‖p i - p (h i)‖ / d p t x i) ^ 6 *
            (d p t x k / d p t x i + d p t x k / d p t x (h i) +
              d p t x k ^ 2 / (d p t x i * d p t x (h i))) ^ 6 ≤ (1 : ℝ) / C

private theorem parts_pos {C : ℝ} (hc : 1 ≤ C) {b : ℕ} (big : budget * C + 1 < b) :
    0 < b := by
  exact_mod_cast (show (0 : ℝ) < b by linarith [mul_pos budget_pos (zero_lt_one.trans_le hc)])

theorem blocks_of_lt {C : ℝ} (hc : 1 ≤ C) {b : ℕ} (big : budget * C + 1 < b) :
    Blocks C (16*b) := by
  have pos := parts_pos hc big
  intro n hn p inj j
  obtain ⟨h, near⟩ := nearest p (by omega)
  obtain ⟨S, excluded, size, indep⟩ := independent h near.1 j
  have enough : n ≤ 8 * S.card := by omega
  have count : n ≤ 16 * b * (S.card / b) := by
    have less := Nat.lt_mul_div_succ S.card pos
    rw [Nat.mul_succ] at less
    rw [mul_assoc]
    omega
  have nonempty : 0 < S.card / b := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, mul_zero] at count
    omega
  obtain ⟨F, card, good, pair⟩ := divide S b (S.card / b) nonempty (Nat.mul_div_le _ _)
  refine ⟨h, F, by omega, ?_, ?_⟩
  · intro E hE
    obtain ⟨sub, eq⟩ := good E hE
    exact ⟨fun mem => excluded (sub mem), by rw [eq]; exact count,
      fun i hi mem => indep i (sub hi) (sub mem)⟩
  intro x t ht
  obtain ⟨k, -, low⟩ := exists_min_image univ (d p t x) ⟨j, mem_univ j⟩
  have least (i) := low i (mem_univ _)
  obtain ⟨E, hE, hk, le⟩ :=
    cheap hc F pair (by rwa [card]) k _ (fun _ => by positivity) (score_total inj near ht least)
  exact ⟨E, hE, k, hk, least, le⟩

theorem blocks (C : ℝ) (hc : 1 ≤ C) : ∃ L : ℕ, 1 ≤ L ∧ Blocks C L := by
  obtain ⟨b, big⟩ := exists_nat_gt (budget * C + 1)
  exact ⟨16 * b,Nat.mul_pos (by decide) (parts_pos hc big),blocks_of_lt hc big⟩

end
end Max.Hypotheses.PolyMax.Sheet.Packing
