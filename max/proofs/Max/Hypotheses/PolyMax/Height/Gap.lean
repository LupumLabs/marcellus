import Max.Hypotheses.PolyMax.Height.Peak.Relation

/-! # An explicit gap for a positive polynomial on the closed unit cube

A minimum below the boundary threshold can be approached by critical
points of every sufficiently small linear perturbation. The algebraic
relation then supplies a positive gap even for a degenerate minimum.
-/

namespace Max.Hypotheses.PolyMax.Height

open Filter Topology Sampling MvPolynomial

set_option autoImplicit false

variable {σ : Type} [Fintype σ]

private theorem perturbed_minimum {F : (σ → ℝ) → ℝ} (smooth : Differentiable ℝ F)
    (boundary : ∀ z, ‖z‖ = 1 → 1 ≤ F z)
    {x : σ → ℝ} (inside : ‖x‖ ≤ 1) (least : ∀ z, ‖z‖ ≤ 1 → F x ≤ F z)
    (low : F x < 1) (a : σ → ℝ) :
    ∃ y : ℝ → σ → ℝ, Tendsto (fun t => F (y t)) (𝓝[>] (0 : ℝ)) (𝓝 (F x)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ F (y t) = t • dot a := by
  let K := Metric.closedBall (0 : σ → ℝ) 1
  have compact : IsCompact K := isCompact_closedBall _ _
  have mem : x ∈ K := by simpa [K, Metric.mem_closedBall] using inside
  have cont (t : ℝ) : Continuous (F - t • ⇑(dot a)) :=
    smooth.continuous.sub ((dot a).continuous.const_smul t)
  choose y stay best using fun t => compact.exists_isMinOn ⟨x, mem⟩ (cont t).continuousOn
  have norm (t) : ‖y t‖ ≤ 1 := by simpa [K, Metric.mem_closedBall] using stay t
  let B := ∑ i, |a i|
  have le : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (y t) ≤ F x + 2*t*B := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have pos : 0 < t := ht
    have h : F (y t) - t * dot a (y t) ≤ F x - t * dot a x := best t mem
    have l : -B ≤ dot a x := (abs_le.mp (dot_abs_le a inside)).1
    have r : dot a (y t) ≤ B := (abs_le.mp (dot_abs_le a (norm t))).2
    linarith [mul_le_mul_of_nonneg_left l pos.le, mul_le_mul_of_nonneg_left r pos.le]
  have lim : Tendsto (fun t => F (y t)) (𝓝[>] (0 : ℝ)) (𝓝 (F x)) := by
    have aux : Continuous (fun t : ℝ => F x + 2*t*B) := by fun_prop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun t => least _ (norm t)) le
    simpa using (aux.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  refine ⟨y, lim, ?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds low)] with t lt
  have inner := (norm t).lt_of_ne fun eq => lt.not_ge (boundary _ eq)
  have nb : K ∈ 𝓝 (y t) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds inner)] with z hz
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.le)
  exact sub_eq_zero.mp (((best t).isLocalMin nb).hasFDerivAt_eq_zero
    ((smooth (y t)).hasFDerivAt.sub ((dot a).hasFDerivAt.const_smul t)))

/-- A positive integer polynomial which is at least one on the boundary
of the unit cube admits a uniform effective lower bound throughout it. -/
theorem box_gap {P : Poly σ} {d b : ℕ} (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b)
    (boundary : ∀ x, ‖x‖ = 1 → 1 ≤ value P x)
    (pos : ∀ x, ‖x‖ ≤ 1 → 0 < value P x) (x : σ → ℝ) (hx : ‖x‖ ≤ 1) :
    1 ≤ (2 : ℝ)^((b+d+8) * radius (Fintype.card σ + 1) d ^ 2) * value P x := by
  classical
  have smooth := differentiable_value P
  have mem {z : σ → ℝ} : z ∈ Metric.closedBall (0 : σ → ℝ) 1 ↔ ‖z‖ ≤ 1 := by
    simp [Metric.mem_closedBall]
  obtain ⟨u, hu, best⟩ := (isCompact_closedBall (0 : σ → ℝ) 1).exists_isMinOn
    ⟨x, mem.mpr hx⟩ smooth.continuous.continuousOn
  have least : ∀ z, ‖z‖ ≤ 1 → value P u ≤ value P z := fun _ h => best (mem.mpr h)
  by_cases high : 1 ≤ value P u
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (high.trans (least x hx))
  have live := pos u (mem.mp hu)
  obtain ⟨Q, nz, bound, rel⟩ := Peak.relation deg size
  refine (Peak.lower nz live.ne' ?_).trans (mul_le_mul (by exact_mod_cast bound)
    (by rw [abs_of_pos live]; exact least x hx) (abs_nonneg _) (by positivity))
  intro a
  obtain ⟨y, lim, crit⟩ := perturbed_minimum smooth boundary (mem.mp hu) least (lt_of_not_ge high) a
  refine ⟨_, lim, ?_⟩
  filter_upwards [crit] with t ht
  refine Eq.trans ?_ (rel (y t))
  apply congrArg (value Q)
  funext i
  cases i with
  | none => rfl
  | some j =>
    change t * a j = value (pderiv j P) (y t)
    rw [← fderiv_value_single, ht]
    simp

end Max.Hypotheses.PolyMax.Height
