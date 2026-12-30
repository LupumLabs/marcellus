import Max.Hypotheses.PolyMax.Sheet.Reference.Discrepancy

/-! # Covering the positive sheet by polynomial sign tests

Every block uses the same finite sample, encoded in its own variables.
The reference scales are fixed once for that block. The choice of a
block for a positive sample point can depend on its position.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E : Finset (Fin n)} {p : Fin n → Space} {j : Fin n}
    {t C : ℝ} {L : ℕ}
variable {J : Type*} [Fintype J] {χ : J → ℝ} {M : ℝ}

private theorem positive_signs (ht : 0 < t) {x : Space} {s : Signs n} (hs : s j = true)
    (pos : ∀ l, 0 < Relative.v j (Relative.lift p j t s x) l) : ∀ l, s l = true := by
  intro l
  have e := pos l
  rw [Relative.v_lift ht hs] at e
  have hp (u) : 0 < d p t x u := d_pos ht u
  rw [lt_div_iff₀ (hp l),zero_mul] at e
  have h := pos_of_mul_pos_left e (hp j).le
  cases b : s l with
  | false => norm_num [polarity,b] at h
  | true => rfl

/-- On the all-positive sheet at least one block accepts. Extra accepted
points are harmless, since their signed correction also contributes one. -/
theorem count {z : J → Relative.Point j} (ht : 0 < t)
    (graph : ∀ i, ∃ s x, s j = true ∧ z i = Relative.lift p j t s x ∧
      χ i = ∏ k : Relative.Ratio j, polarity (s k.val))
    (h : Fin n → Fin n) (𝓔 : Finset (Finset (Fin n))) (hc : 1 ≤ C)
    (blocks : ∀ E ∈ 𝓔, j ∉ E ∧ n ≤ L * E.card ∧ ∀ i ∈ E, h i ∉ E)
    (cover : ∀ (x : Space) (t : ℝ), 0 < t →
      ∃ E ∈ 𝓔, ∃ k : Fin n, k ∉ E ∧ (∀ i, d p t x k ≤ d p t x i) ∧
        ∑ i ∈ E, (‖p i - p (h i)‖ / d p t x i) ^ 6 *
          (d p t x k / d p t x i + d p t x k / d p t x (h i) +
            d p t x k ^ 2 / (d p t x i * d p t x (h i))) ^ 6 ≤ (1 : ℝ) / (2 * C))
    (weights : ∀ E ∈ 𝓔, ∃ a : Fin n → ℝ, (∀ i ∈ Eᶜ, i ≠ j → 0 < a i) ∧
      ∀ (x : Space) (t : ℝ), 0 < t → ∀ k ∈ Eᶜ, (∀ i, d p t x k ≤ d p t x i) →
        ∑ i ∈ Eᶜ, weight p j a t x i * d p t x i ^ 12 ≤
          C * d p t x k ^ 12 * ∑ i ∈ Eᶜ, weight p j a t x i)
    (bound : ∀ E ∈ 𝓔, Discrepancy j E (fun i => Monic.encode p j E t (z i)) χ M) :
    (∑ i, if ∀ l, 0 < Relative.v j (z i) l then (1 : ℝ) else 0) ≤ (𝓔.card : ℝ) * M := by
  choose! a _ moment using weights
  let hit (E) (i) := if 0 < detector p j E (a E) h t (Monic.encode p j E t (z i))
    then (1 : ℝ) else 0
  have nn (E i) : 0 ≤ hit E i := by unfold hit; split <;> norm_num
  have one (i) : (if ∀ l, 0 < Relative.v j (z i) l then (1 : ℝ) else 0) ≤
      ∑ E ∈ 𝓔, hit E i := by
    split
    · rename_i pos
      obtain ⟨s,x,hs,hz,_⟩ := graph i
      rw [hz] at pos
      obtain ⟨E,he,k,hk,least,small⟩ := cover x t ht
      obtain ⟨hj,_,ref⟩ := blocks E he
      have good := accepts ht hj (positive_signs ht hs pos) least hc
        (moment E he x t ht k (mem_compl.mpr hk) least) small
      refine le_trans (b := hit E i) ?_ (single_le_sum (fun F _ => nn F i) he)
      unfold hit
      rw [hz]
      exact le_of_eq (if_pos ((detector_lift ht hs hj ref).mpr good)).symm
    exact sum_nonneg fun E _ => nn E i
  refine (sum_le_sum (s := univ) fun i _ => one i).trans ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun E he =>
    block_count ht graph (blocks E he).1 (blocks E he).2.2 (a E) (bound E he)

end
end Max.Hypotheses.PolyMax.Sheet.Reference
