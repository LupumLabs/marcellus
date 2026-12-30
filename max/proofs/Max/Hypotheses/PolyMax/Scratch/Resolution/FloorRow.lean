import Max.Hypotheses.PolyMax.Scratch.Resolution.Floor

/-! # A common row for all values attained by local sections

The single-value argument of Height.Peak selects a row by minimizing
the degree in the ray variables. Here we choose the row before the
observable is specified. Its coefficients work simultaneously at all
values reached by a local section of the same polynomial equations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.FloorRow

open Height Peak MvPolynomial Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {Q : Poly (Option ι)} {v : ℝ}

private def headTerms (Q : Poly (Option ι)) (d : ℕ) (v : ℝ) : MvPolynomial ι ℝ :=
  ∑ e ∈ Q.support, monomial (projection e) (((Q.coeff e : ℤ) : ℝ) * v ^ e none * 0 ^ (order e - d))

private theorem vanishes {d : ℕ} (low : ∀ e ∈ Q.support, d ≤ order e) (h : Along Q v) :
    headTerms Q d v = 0 := by
  apply MvPolynomial.funext
  intro a
  obtain ⟨z, lim, zero⟩ := h a
  let f (e : Exponent ι) (t : ℝ) := ((Q.coeff e : ℤ) : ℝ) * z t ^ e none * t ^ (order e - d) *
    ∏ i, a i ^ projection e i
  have c : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun t => ∑ e ∈ Q.support, f e t) (𝓝[>] 0)
      (𝓝 (eval a (headTerms Q d v))) := by
    rw [headTerms, map_sum]
    apply tendsto_finsetSum
    intro e _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    exact ((tendsto_const_nhds.mul (lim.pow _)).mul (c.pow _)).mul tendsto_const_nhds
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
  filter_upwards [zero, self_mem_nhdsWithin] with t ht pt
  rw [map_zero]
  apply mul_right_cancel₀ (pow_ne_zero d (show 0 < t from pt).ne')
  rw [zero_mul, ← ht, sum_mul]
  conv => lhs; rw [Q.as_sum]
  rw [value_sum]
  refine sum_congr rfl fun e he => ?_
  rw [value_monomial, Fintype.prod_option]
  simp only [ray, Option.elim_none, Option.elim_some, mul_pow, prod_mul_distrib, f,
    projection_apply, prod_pow_eq_pow_sum]
  rw [show ∑ i, e (some i) = order e from rfl,
    show t ^ order e = t ^ (order e - d) * t ^ d by rw [← pow_add, Nat.sub_add_cancel (low e he)]]
  ring

theorem common (nz : Q ≠ 0) :
    ∃ S : Finset (Exponent ι), S.Nonempty ∧ S ⊆ Q.support ∧
      Set.InjOn (fun e => e none) (S : Set (Exponent ι)) ∧
      ∀ v, Along Q v → ∑ e ∈ S, ((Q.coeff e : ℤ) : ℝ) * v ^ e none = 0 := by
  classical
  obtain ⟨u, hu, low⟩ := Q.support.exists_min_image order (support_nonempty.mpr nz)
  refine ⟨Q.support.filter fun e => projection e = projection u,
    ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩, filter_subset .., ?_, ?_⟩
  · intro e he f hf eq
    have same := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    ext i
    cases i with
    | none => exact eq
    | some j => exact DFunLike.congr_fun same j
  intro v h
  have rel := congrArg (coeff (projection u)) (vanishes low h)
  rw [headTerms, coeff_sum, coeff_zero] at rel
  rw [sum_filter]
  refine Eq.trans ?_ rel
  refine sum_congr rfl fun e _ => ?_
  rw [coeff_monomial]
  split
  · rename_i he
    have eq : order e = order u := by simp only [order, he]
    rw [eq, tsub_self, pow_zero, mul_one]
  rfl

theorem along {P : Option ι → Poly ι} {G : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (inv : Floor.Section G x) (eq : ∀ y i, value (P (some i)) y = G y i)
    (rel : ∀ z, value Q (fun i => value (P i) z) = 0) : Along Q (value (P none) x) := by
  obtain ⟨g, lim, right⟩ := inv
  intro a
  have line : Tendsto (fun t : ℝ => t • a) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (continuous_id.smul (continuous_const (y := a))).tendsto (0 : ℝ)
  refine ⟨fun t => value (P none) (g (t • a)),
    (differentiable_value _).continuous.continuousAt.tendsto.comp (lim.comp line), ?_⟩
  filter_upwards [line.eventually right] with t ht
  refine Eq.trans ?_ (rel (g (t • a)))
  apply congrArg (value Q)
  funext i
  cases i with
  | none => rfl
  | some i => rw [eq, ht]; rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.FloorRow
