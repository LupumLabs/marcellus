import Max.Hypotheses.PolyMax.Height.Peak.Limit

/-! # Lowest nonzero coefficient in a parameter

A nonzero integer equation in the parameter and several moving coordinates
gives a nonzero equation for their limit, with no increase in weight.
-/

namespace Max.Hypotheses.PolyMax.Height.Quadratic

open MvPolynomial Finset Filter Topology Peak

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {Q : Poly (Option ι)}

def point (t : ℝ) (y : ι → ℝ) (i : Option ι) := i.elim t y

private theorem limit (y : ℝ → ι → ℝ) (cont : ∀ i, ContinuousAt (fun t => y t i) 0)
    (zero : ∀ t, value Q (point t (y t)) = 0)
    {d : ℕ} (low : ∀ e ∈ Q.support, d ≤ e none) :
    ∑ e ∈ Q.support, ((Q.coeff e : ℤ) : ℝ) * (∏ i, y 0 i ^ projection e i) *
      0^(e none - d) = 0 := by
  let f (e : Exponent ι) (t : ℝ) := ((Q.coeff e : ℤ) : ℝ) *
    (∏ i, y t i ^ projection e i) * t^(e none - d)
  have h : ContinuousAt (fun t => ∑ e ∈ Q.support, f e t) 0 := by
    change Tendsto _ (𝓝 (0 : ℝ)) (𝓝 (∑ e ∈ Q.support, f e 0))
    refine tendsto_finsetSum _ fun e _ => (tendsto_const_nhds.mul ?_).mul (tendsto_id.pow _)
    exact tendsto_finsetProd _ fun i _ => (cont i).tendsto.pow _
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ e ∈ Q.support, f e t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t pos
    apply mul_right_cancel₀ (pow_ne_zero d (show 0 < t from pos).ne')
    rw [zero_mul,← zero t, sum_mul]
    conv => rhs; arg 1; rw [Q.as_sum]
    rw [value_sum]
    refine sum_congr rfl fun e he => ?_
    dsimp only [f]
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel (low e he),value_monomial,Fintype.prod_option]
    simp only [point,Option.elim_none,Option.elim_some,projection_apply]
    ring
  exact tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hz.mono fun _ eq => eq.symm))

/-- Descent along every continuous family satisfying the equation. -/
theorem initial (ne : Q ≠ 0) :
    ∃ P : Poly ι, P ≠ 0 ∧ weight P ≤ weight Q ∧
      ∀ y : ℝ → ι → ℝ, (∀ i, ContinuousAt (fun t => y t i) 0) →
        (∀ t, value Q (point t (y t)) = 0) → value P (y 0) = 0 := by
  classical
  obtain ⟨u,hu,low⟩ := Q.support.exists_min_image (fun e => e none) (support_nonempty.mpr ne)
  let S := Q.support.filter (fun e => e none = u none)
  let P := ∑ e ∈ S, monomial (projection e) (Q.coeff e)
  refine ⟨P,?_,?_,?_⟩
  · have eq : P.coeff (projection u) = Q.coeff u := by
      unfold P
      rw [coeff_sum, sum_eq_single_of_mem u (show u ∈ S from mem_filter.mpr ⟨hu,rfl⟩),
        coeff_monomial, if_pos rfl]
      intro e he diff
      rw [coeff_monomial,if_neg]
      intro same
      apply diff
      ext i
      cases i with
      | none => exact (mem_filter.mp he).2
      | some i => exact DFunLike.congr_fun same i
    intro h
    exact (mem_support_iff.mp hu) (eq.symm.trans (by rw [h,coeff_zero]))
  · exact (weight_sum_le ..).trans (by simpa only [weight_monomial] using sum_le_weight Q S)
  intro y cont zero
  unfold P
  rw [value_sum]
  refine Eq.trans ?_ (limit y cont zero low)
  unfold S
  rw [sum_filter]
  refine sum_congr rfl fun e he => ?_
  split
  · rename_i eq
    rw [value_monomial,eq,tsub_self,pow_zero,mul_one]
  rename_i h
  rw [zero_pow (Nat.sub_pos_of_lt ((low e he).lt_of_ne (Ne.symm h))).ne',mul_zero]

end
end Max.Hypotheses.PolyMax.Height.Quadratic
