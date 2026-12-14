import Mhd.Kyp.Hall.Locality.Response

/-!
# Energy estimates for the Green response

The two output channels charged by the performance penalty receive an
inverse solve on the first two input channels and a differentiated solve
on the other two. Weighting the square completion by the frequency gap
retains the smaller cost of the differentiated solves.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

variable {m : ℕ} [NeZero (2*m)] {r : ℝ} {Z : Field m →ₗ[ℝ] Field m} {x : State m}

private theorem square_nonneg {ι : Type} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

private theorem square_pos {ι : Type} [Fintype ι] {v : ι → ℝ} (hn : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

/-- A weighted square completion with no division by the gap. -/
private theorem row_bound {ι : Type} [Fintype ι] {a b w : ι → ℝ} {A D : ℝ}
    (hr : 0 < r) (ha : r^4 * (a ⬝ᵥ a) ≤ A) (hb : r^2 * (b ⬝ᵥ b) ≤ D)
    (hw : w = a + (1/2 : ℝ) • b) :
    r^4 * (w ⬝ᵥ w) ≤ (1+r)*A + (1+r)*r/4*D := by
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+r by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ (1+r)*r/4 by positivity)
  have h3 := mul_nonneg (show 0 ≤ r^3/4 by positivity) (square_nonneg ((2*r) • a - b))
  rw [hw]
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm b a] at h3 ⊢
  linarith only [h1,h2,h3]

private theorem Green.negative_gradient_bound (g : Green Z r) {f : Field m} (hf : Balanced f) :
    r^2 * ((-C (Z f)) ⬝ᵥ (-C (Z f))) ≤ f ⬝ᵥ f := by
  rw [neg_dotProduct, dotProduct_neg, neg_neg]
  exact g.gradient_bound hf

/-- The differentiated solves cost a factor `r/4` relative to the main pair. -/
theorem Green.penalty_bound (g : Green Z r) (hr : 0 < r) (hx : Live x) :
    r^4 * (energy (response Z x) 2 + energy (response Z x) 3) ≤
      (1+r)*(energy x 0 + energy x 1) + (1+r)*r/4*(energy x 2 + energy x 3) := by
  have h := balanced_channel hx
  have h2 := row_bound (w := channel (response Z x) 2) hr (g.inverse_bound (h 0))
    (g.negative_gradient_bound (h 3)) (by
      funext i
      simp [response, channel, Matrix.cons_val]
      ring)
  have h3 := row_bound (w := channel (response Z x) 3) hr (g.velocity_bound (h 1))
    (g.gradient_bound (h 2)) (by
      funext i
      simp [response, channel, Matrix.cons_val]
      ring)
  unfold energy
  linarith only [h2,h3]

private theorem Green.first_pair_bound (g : Green Z r) (hr : 0 < r) (hx : Live x) :
    r^4 * (energy (response Z x) 0 + energy (response Z x) 1) ≤
      (1+r)*(energy x 2 + energy x 3) + (1+r)*r/4*(energy x 0 + energy x 1) := by
  have h := balanced_channel hx
  have h0 := row_bound (w := channel (response Z x) 0) hr (g.inverse_bound (h 2))
    (g.gradient_bound (h 1)) (by
      funext i
      simp [response, channel]
      ring)
  have h1 := row_bound (w := channel (response Z x) 1) hr (g.velocity_bound (h 3))
    (g.negative_gradient_bound (h 0)) (by
      funext i
      simp [response, channel]
      ring)
  unfold energy
  linarith only [h0,h1]

omit [NeZero (2*m)] in
private theorem energy_total (u : State m) :
    u ⬝ᵥ u = energy u 0 + energy u 1 + energy u 2 + energy u 3 := by
  exact dot_channels u u

/-- A uniform bound on the full response, including the unpenalized channels. -/
theorem Green.response_bound (g : Green Z r) (hr : 0 < r) (hu : r ≤ 1) (hx : Live x) :
    r^4 * (response Z x ⬝ᵥ response Z x) ≤ 5/2 * (x ⬝ᵥ x) := by
  have hk : (1+r) + (1+r)*r/4 ≤ 5/2 := by
    linarith only [hu,pow_le_pow_left₀ hr.le hu 2]
  have ht := mul_le_mul_of_nonneg_right hk (square_nonneg x)
  rw [energy_total] at ht
  rw [energy_total, energy_total x]
  linarith only [ht,g.first_pair_bound hr hx,g.penalty_bound hr hx]

/-- The rescaled offset stays strictly inside the storage window at gain
at most `7/10` when the rate times the squared gap is at least two. -/
theorem Green.storage_bounds (g : Green Z r) (hr : 0 < r) (hu : r ≤ 1)
    (hx : Live x) (hn : x ≠ 0) {q l : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 7/10)
    (hl : 0 < l) (hs : 2 ≤ l*r^2) :
    -(7/10)*(x ⬝ᵥ x) < q/l * (x ⬝ᵥ response Z x) ∧
      q/l * (x ⬝ᵥ response Z x) < 4/5*(x ⬝ᵥ x) := by
  have h := g.response_bound hr hu hx
  have h₁ := square_nonneg (x + r^2 • response Z x)
  have h₂ := square_nonneg (x - r^2 • response Z x)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (response Z x) x] at h₁ h₂
  have hp := square_pos hn
  have hk := mul_le_mul_of_nonneg_right hq' hp.le
  have ht := mul_le_mul_of_nonneg_right hs hp.le
  have hy := mul_le_mul_of_nonneg_left h hq
  rw [div_mul_eq_mul_div, lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor <;> apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  · linarith only [hp,hk,ht,hy,mul_nonneg hq h₁]
  · linarith only [hp,hk,ht,hy,mul_nonneg hq h₂]

end
end Mhd.Kyp.Hall.Model.Cycle
