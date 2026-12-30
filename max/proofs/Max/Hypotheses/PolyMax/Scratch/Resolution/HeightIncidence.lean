import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLayers

/-! # A small equation for a rational image

Use the box construction of Height.Dependence.Simplex with a separate
degree allowance per coordinate. The average allowance is three.
The coefficient estimate retains the ratio between the number of
coefficient rows and the surplus of input columns, even after adjoining
the monomial shifts of H.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightIncidence

open Height Dependence Dependence.Simplex MvPolynomial Finset

set_option autoImplicit false
noncomputable section

def coefficient (m d B e : ℕ) :=
  HeightLayers.indexBits m e + HeightSurplus.cost (B * (m * HeightLayers.width m d))
    (HeightLayers.indexBits m e) (HeightLayers.loss m)

variable {σ : Type} [Fintype σ] {a d e B K : ℕ}

theorem product {P R : σ → Poly σ} (degree : σ → ℕ)
    (dp : ∀ i, (P i).totalDegree ≤ degree i) (dr : ∀ i, (R i).totalDegree ≤ degree i)
    (avg : ∑ i, degree i ≤ Fintype.card σ * 3) (u : Box σ K) :
    (pull P R u).totalDegree ≤ Fintype.card σ * (3 * K) := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [← mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_right K avg)
  rw [sum_mul]
  refine sum_le_sum fun i _ => (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (dp i)))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (dr i)))).trans_eq ?_
  rw [← add_mul, Nat.add_sub_of_le (u i).isLt.le, mul_comm]

theorem relation (P R : σ → Poly σ) (H : Poly σ) (s : σ → ℕ)
    (pos : ∀ j, 0 < s j) (le : ∀ j, s j ≤ a)
    (hm : 0 < Fintype.card σ) (hd : 0 < d)
    (upper : HeightLayers.width (Fintype.card σ) d ≤ 2 ^ e)
    (degree : σ → ℕ) (dp : ∀ i, (P i).totalDegree ≤ degree i)
    (dr : ∀ i, (R i).totalDegree ≤ degree i)
    (avg : ∑ i, degree i ≤ Fintype.card σ * 3)
    (sp : ∀ j, weight (P j) ≤ 2 ^ B) (sr : ∀ j, weight (R j) ≤ 2 ^ B)
    (ne : H ≠ 0) (dh : H.totalDegree ≤ d) (sh : weight H ≤ 2 ^ B) :
    let m := Fintype.card σ
    ∃ Q : Poly σ, Q ≠ 0 ∧ Q.totalDegree ≤ a * (m * HeightLayers.width m d) ∧
      weight Q ≤ 2 ^ coefficient m d B e ∧
      ∀ (x y : σ → ℝ), value H x = 0 → (∀ j, value (R j) x ≠ 0) →
        (∀ j, value (P j) x = value (R j) x * y j ^ s j) → value Q y = 0 := by
  classical
  let m := Fintype.card σ
  let K := HeightLayers.width m d
  let L := HeightLayers.ceiling m d
  let J := ↥(rows σ (L - d))
  let V := Box σ K ⊕ J
  let A (i : J) := monomial i.val (1 : ℤ) * H
  let T : V → Poly σ := Sum.elim (pull P R) A
  have card : Fintype.card V = HeightLayers.columns σ d := by
    rw [Fintype.card_sum, card_box, Fintype.card_coe]
    rfl
  obtain ⟨cols, more, ratio⟩ := HeightLayers.estimates hm hd upper
  have deg (v : V) : (T v).totalDegree ≤ L := by
    cases v with
    | inl u => exact product degree dp dr avg u
    | inr i =>
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add
        (totalDegree_monomial_le i.val (1:ℤ)) dh).trans ?_)
      rw [Finsupp.sum_fintype _ _ (by simp)]
      have low : d ≤ L :=
        (Nat.le_mul_of_pos_right d (Nat.pow_pos (by decide : 0 < 12))).trans
          ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_left _ hm))
      exact (Nat.add_le_add_right (mem_rows.mp i.2) _).trans_eq (Nat.sub_add_cancel low)
  have size (v : V) : weight (T v) ≤ 2 ^ (B * (m * K)) := by
    cases v with
    | inl u => exact pull_weight sp sr u
    | inr i =>
      exact (weight_mul_le _ _).trans ((show weight (monomial i.val (1:ℤ)) * weight H ≤ 2 ^ B
        by simpa using sh).trans (Nat.pow_le_pow_right (by decide)
          (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm (HeightLayers.positive hd m)))))
  obtain ⟨c, nz, bounded, null⟩ := HeightSurplus.kernel T (card.trans_le cols)
    (more.trans_eq card.symm) (by rw [card]; exact ratio) deg size
  rw [Fintype.sum_sum_type] at null
  simp only [T, Sum.elim_inl, Sum.elim_inr] at null
  let b := fun u : Box σ K => c (.inl u)
  have active : ∃ u, b u ≠ 0 := by
    by_contra! all
    have zero (u) : c (.inl u) = 0 := all u
    simp only [zero, map_zero, zero_mul, sum_const_zero, zero_add, A, ← mul_assoc,
      C_mul_monomial, mul_one, ← sum_mul] at null
    obtain ⟨u|i, h⟩ := nz
    · exact h (zero u)
    exact mul_ne_zero (independent Subtype.val_injective (fun j : J => c (.inr j)) ⟨i, h⟩) ne null
  refine ⟨build s b, independent (exponent_injective pos) b active, build_degree le b, ?_, ?_⟩
  · refine (weight_sum_le _ _).trans ?_
    simp only [weight_monomial]
    refine (sum_le_card_nsmul _ _ _ (fun u _ => bounded (.inl u))).trans ?_
    rw [card_univ, card_box, smul_eq_mul, coefficient, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans cols)
  intro x y hx denom eq
  apply clear eq denom
  have h := congrArg (fun f => value f x) null
  simp only [value_add, value_sum, value_mul, value_zero, A, hx, mul_zero, sum_const_zero,
    add_zero] at h
  simpa only [value_sum, value_mul, b] using h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightIncidence
