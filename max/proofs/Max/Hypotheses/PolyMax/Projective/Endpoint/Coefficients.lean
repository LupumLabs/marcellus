import Max.Hypotheses.PolyMax.Projective.Endpoint.Interpolation

/-! # Choosing the initial scale and propagating the coefficient signs -/

namespace Max.Hypotheses.PolyMax.Projective.Endpoint

open Finset Generic
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d c g : Fin (n+1) → ℝ} {S : Finset ℂ}

private theorem divisor_neg (hd : StrictMono d) (i : Fin n) :
    divisor d i.castSucc * divisor d i.succ < 0 := by
  let x := i.castSucc
  let y := i.succ
  have lt : x < y := Fin.castSucc_lt_succ
  have e₁ : y ∈ univ.erase x := mem_erase.mpr ⟨lt.ne',mem_univ _⟩
  have e₂ : x ∈ univ.erase y := mem_erase.mpr ⟨lt.ne,mem_univ _⟩
  have eq : (univ.erase y).erase x = (univ.erase x).erase y := by
    ext
    simp only [mem_erase]
    tauto
  change divisor d x * divisor d y < 0
  unfold divisor
  rw [← mul_prod_erase _ _ e₁,← mul_prod_erase (univ.erase y) _ e₂,eq,
    mul_mul_mul_comm,← prod_mul_distrib]
  apply mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (hd lt)) (sub_pos.mpr (hd lt)))
  apply prod_pos
  intro k hk
  obtain ⟨ne₁,hk⟩ := mem_erase.mp hk
  have ne₂ := (mem_erase.mp hk).1
  rcases lt_or_gt_of_ne ne₂ with h|h
  · exact mul_pos (sub_pos.mpr (hd h)) (sub_pos.mpr (hd (h.trans lt)))
  have hy : y < k := by
    refine lt_of_le_of_ne ?_ ne₁.symm
    exact Nat.succ_le_of_lt (show i.val < k.val from h)
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (hd h)) (sub_neg.mpr (hd hy))

/-- A nodal polynomial of value one at the first node can correct
the alternating signs of the barycentric weights. -/
theorem signed_scale (hd : StrictMono d) (hc : ∀ j, c j ≠ 0) (g0 : g 0 = 1)
    (alt : ∀ i : Fin n, c i.castSucc * c i.succ * (g i.castSucc * g i.succ) < 0) :
    ∀ j, 0 < c j * (c 0 * divisor d 0 * g j / divisor d j) := by
  let a := c 0 * divisor d 0
  let w (j) := a * g j / divisor d j
  have na : a ≠ 0 := mul_ne_zero (hc 0) (divisor_ne hd.injective 0)
  have first : w 0 = c 0 := by
    simp only [w,a,g0,mul_one,mul_div_cancel_right₀ _ (divisor_ne hd.injective 0)]
  intro j
  change 0 < c j * w j
  induction j using Fin.induction with
  | zero =>
    rw [first]
    exact mul_self_pos.mpr (hc _)
  | succ i ih =>
    apply (mul_pos_iff_of_pos_left ih).mp
    calc
      _ = (a^2 * (c i.castSucc * c i.succ * (g i.castSucc * g i.succ))) /
          (divisor d i.castSucc * divisor d i.succ) := by unfold w; ring
      _ > 0 := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero na)
        (alt i)) (divisor_neg hd i)

/-- The product over the prescribed roots is real at each node.
The signs of that product, corrected by the input orthant, alternate. -/
theorem coefficients (hd : StrictMono d) (zero : d 0 = 0) (hc : ∀ j, c j ≠ 0)
    (size : S.card = n)
    (hg : ∀ j, (g j : ℂ) = ∏ z ∈ S, form (d j) z)
    (alt : ∀ i : Fin n, c i.castSucc * c i.succ * (g i.castSucc * g i.succ) < 0) :
    ∃ w, (∀ j, 0 < c j * w j) ∧ (∀ z, z ∈ S ↔ Root d w z) ∧
      (∀ z ∈ S, cross d w z z ≠ 0) := by
  let a := c 0 * divisor d 0
  let w (j) := a * g j / divisor d j
  have g0 : g 0 = 1 := by simpa [zero,form] using hg 0
  have same : ∀ j, 0 < c j * w j := signed_scale hd hc g0 alt
  have off : ∀ z ∈ S, ∀ j, form (d j) z ≠ 0 := by
    intro z hz j eq
    have gz : g j = 0 := by
      apply Complex.ofReal_injective
      rw [hg,Complex.ofReal_zero]
      exact prod_eq_zero hz eq
    simpa [w,gz] using same j
  refine ⟨w,same,exact_roots hd.injective size off (right_ne_zero_of_mul (same 0).ne') (a := a) ?_⟩
  intro j
  rw [← hg]
  simp [w]

end
end Max.Hypotheses.PolyMax.Projective.Endpoint
