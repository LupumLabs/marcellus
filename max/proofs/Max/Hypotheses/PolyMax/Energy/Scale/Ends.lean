import Max.Hypotheses.PolyMax.Energy.Scale.Basic

/-! # Limits of the inverse distance moments

At a pole, exactly one distance ratio tends to one and all others
tend to zero. At infinity they all tend to one. The same calculation
therefore gives both limits.
-/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

/-- Normalized distances and their common asymptotic regime. -/
structure EndData (p : Fin n → Space) (c : Space) (l : Filter Space) (z : Fin n → ℝ) : Prop where
  off : ∀ᶠ x in l, ∀ i, x ≠ p i
  nz : ∀ᶠ x in l, x ≠ c
  ratio : ∀ i, Tendsto (fun x => dist x c / dist x (p i)) l (𝓝 (z i))
  dichotomy : ∀ i, z i = 0 ∨ z i = 1

theorem pole_data (hp : Function.Injective p) (i : Fin n) :
    EndData p (p i) (𝓝[≠] (p i)) (fun j => if j = i then 1 else 0) := by
  have nz : ∀ᶠ x in 𝓝[≠] (p i), x ≠ p i := self_mem_nhdsWithin
  refine ⟨eventually_all.mpr fun j => ?_, nz, fun j => ?_, fun j => by split <;> simp⟩
  · by_cases h : j = i
    · subst j
      exact nz
    exact (eventually_ne_nhds (hp.ne (Ne.symm h))).filter_mono nhdsWithin_le_nhds
  split_ifs with h
  · subst j
    apply tendsto_const_nhds.congr'
    filter_upwards [nz] with x hx using (div_self (dist_ne_zero.mpr hx)).symm
  have ct : ContinuousAt (fun x => dist x (p i) / dist x (p j)) (p i) :=
    (continuousAt_id.dist continuousAt_const).div (continuousAt_id.dist continuousAt_const)
      (dist_ne_zero.mpr (hp.ne (Ne.symm h)))
  simpa using ct.tendsto.mono_left (nhdsWithin_le_nhds (s := {p i}ᶜ))

theorem far_data (p : Fin n → Space) :
    EndData p 0 (cocompact Space) (fun _ => 1) := by
  have nz (a : Space) : ∀ᶠ x in cocompact Space, x ≠ a :=
    isCompact_singleton.compl_mem_cocompact
  refine ⟨eventually_all.mpr (fun i => nz (p i)), nz 0, fun i => ?_, fun _ => Or.inr rfl⟩
  simpa [Kelvin.potential, div_eq_mul_inv] using Flux.far_potential (fun _ : Fin 1 => p i) (fun _ => 1)

namespace EndData

variable {c : Space} {l : Filter Space} {z : Fin n → ℝ} {m : ℝ}

theorem power (h : EndData p c l z) (i : Fin n) {k : ℕ} (hk : k ≠ 0) :
    z i ^ k = z i := by
  rcases h.dichotomy i with a | a <;> simp [a, hk]

theorem moment_limit (h : EndData p c l z) (mass : ∑ i, q i * z i = m)
    {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun x => dist x c ^ k * moment k p q x) l (𝓝 m) := by
  rw [← mass]
  simp only [moment, Finset.mul_sum]
  apply tendsto_finsetSum
  intro i _
  have a := ((h.ratio i).pow k).const_mul (q i)
  rw [h.power i hk] at a
  apply a.congr
  intro x
  rw [div_pow]
  ring

theorem W_limit (h : EndData p c l z) (mass : ∑ i, q i * z i = m) (pos : 0 < m) :
    Tendsto (fun x => dist x c * W p q x) l (𝓝 1) := by
  have v := h.moment_limit mass (one_ne_zero : (1:ℕ) ≠ 0)
  simp only [pow_one, moment_one] at v
  have t := ((h.moment_limit mass (by decide : (3:ℕ) ≠ 0)).div v pos.ne').sqrt
  rw [div_self pos.ne', Real.sqrt_one] at t
  apply t.congr'
  filter_upwards [h.nz] with x hx
  change √(dist x c ^ 3 * moment 3 p q x / (dist x c * Kelvin.potential p q x)) =
    dist x c * √(moment 3 p q x / Kelvin.potential p q x)
  rw [show dist x c ^ 3 * moment 3 p q x / (dist x c * Kelvin.potential p q x) =
      dist x c ^ 2 * (moment 3 p q x / Kelvin.potential p q x) by
      rw [pow_succ, mul_comm (dist x c ^ 2), mul_assoc, mul_div_mul_left _ _
        (dist_ne_zero.mpr hx), mul_div_assoc],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq dist_nonneg]

theorem U_limit (h : EndData p c l z) (mass : ∑ i, q i * z i = m) (pos : 0 < m) :
    Tendsto (U p q) l (𝓝 (√m)⁻¹) := by
  have v := h.moment_limit mass (one_ne_zero : (1:ℕ) ≠ 0)
  simp only [pow_one, moment_one] at v
  have t := ((h.W_limit mass pos).div v pos.ne').sqrt
  rw [one_div, Real.sqrt_inv] at t
  apply t.congr'
  filter_upwards [h.nz, h.off] with x hx ox
  rw [Pi.div_apply, mul_div_mul_left _ _ (dist_ne_zero.mpr hx), U_eq q ox]

end EndData

variable [NeZero n]

theorem total_pos (pos : ∀ i, 0 < q i) : 0 < ∑ i, q i :=
  Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

omit [NeZero n] in
theorem W_pole_limit (hp : Function.Injective p) (pos : ∀ i, 0 < q i) (i : Fin n) :
    Tendsto (fun x => dist x (p i) * W p q x) (𝓝[≠] (p i)) (𝓝 1) :=
  (pole_data hp i).W_limit (by simp) (pos i)

theorem W_far_limit (p : Fin n → Space) (pos : ∀ i, 0 < q i) :
    Tendsto (fun x => dist x 0 * W p q x) (cocompact Space) (𝓝 1) :=
  (far_data p).W_limit (by simp) (total_pos pos)

theorem U_continuous (hp : Function.Injective p) (pos : ∀ i, 0 < q i) : Continuous (U p q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases a : ∃ i, x = p i
  · obtain ⟨i, rfl⟩ := a
    rw [continuousAt_iff_punctured_nhds, U_pole hp]
    exact (pole_data hp i).U_limit (by simp) (pos i)
  exact (U_smooth pos (not_exists.mp a)).continuousAt

end
end Max.Hypotheses.PolyMax.Energy.Scale
