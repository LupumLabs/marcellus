import Max.Hypotheses.PolyMax.Annulus.Probe.Cover

/-! # A quantitative covering bound for small Coulomb fields

`cover` places the small-field set inside at most `degree (n+10)` balls
of any prescribed radius in (0,1], with an explicit residual tolerance.
`packing` counts separated test points. Both results use a single marked
site of largest absolute charge and allow arbitrary signs and zero charges
at all other sites. The estimates require no lower bound on the Jacobian.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open WeakCore ComplexDegree

set_option autoImplicit false
noncomputable section

variable {M : ℝ}

/-- At the scale used for a weak tail, the transport radius is within the
covering tolerance at one eighth of the site separation. -/
theorem radius_le (big : 8 ≤ M) (n : ℕ) :
    radius n (M^14000) ≤ tolerance n M (1/(8*M)) := by
  let K := M^14000
  have one : 1 ≤ M := by linarith
  have large : M ≤ K := le_self_pow₀ one (by decide)
  have unit := one.trans large
  have pos : 0 < M := by linarith
  have high : 0 < K := pos.trans_le large
  have gap : 8*M ≤ K^8 := by
    calc
      _ ≤ K*K := mul_le_mul (big.trans large) large pos.le high.le
      _ = K^2 := (sq _).symm
      _ ≤ _ := pow_le_pow_right₀ unit (by decide)
  have base : K^120 / (1/(8*M)) ≤ K^128 := by
    rw [div_div_eq_mul_div,div_one]
    exact (mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ K^120)).trans_eq
      (pow_add K 120 8).symm
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) base _).trans ?_) (by positivity))
  exact pow_le_pow_right₀ (one_le_pow₀ unit) (degree_le_order (by omega))

/-- A single reference fiber controls all separated, small-force positions.
Each position may have a different correction on the ten probe sites. -/
theorem separated {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n}
    {J : Type*} [Fintype J] (scale : Scale p o M) (peak : |q o| = 1) (cap : ∀ i, |q i| ≤ 1)
    (x : J → Space) (small : ∀ j, Small p q M (radius n (M^14000)) (x j))
    (sep : ∀ i j, i ≠ j → 1 ≤ 2*M * ‖x i - x j‖) :
    Fintype.card J ≤ degree (n+10) := by
  have pos := scale.pos
  refine packing scale peak cap (η := 1/(8*M)) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith [scale.large]) x ?_ ?_
  · intro j
    exact ⟨(small j).size,(small j).off,(small j).force.trans (radius_le scale.large n)⟩
  intro i j ne
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith [sep i j ne]

end
end Max.Hypotheses.PolyMax.Annulus.Probe
