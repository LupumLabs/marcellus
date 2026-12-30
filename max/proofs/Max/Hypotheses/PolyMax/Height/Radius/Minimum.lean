import Max.Hypotheses.PolyMax.Height.Sampling.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Least energy of a zero by compact minimization

Take a zero and a compact ball strictly containing its energy sublevel.
Minimize the energy first among the zeros there. For every perturbation
direction the penalized minima have energies converging to this same
number. No convergence of the points themselves is required.
-/

namespace Max.Hypotheses.PolyMax.Height.Radius

open Filter Set Topology Sampling

set_option autoImplicit false

variable {σ : Type} [Fintype σ]
  {F G : (σ → ℝ) → ℝ} {K : Set (σ → ℝ)} {x : σ → ℝ}

omit [Fintype σ] in
/-- Lower energy sublevels are compact and their images under `F` miss zero. -/
private theorem approach (cont : Continuous F) (energy : Continuous G)
    (compact : IsCompact K) (least : ∀ z ∈ K, F z = 0 → G x ≤ G z)
    {y : ℝ → σ → ℝ} (stay : ∀ t, y t ∈ K)
    (small : Tendsto (fun t => F (y t)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {b : ℝ → ℝ} (lim : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (G x)))
    (bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (y t) ≤ b t) :
    Tendsto (fun t => G (y t)) (𝓝[>] (0 : ℝ)) (𝓝 (G x)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have closed := ((compact.inter_right (isClosed_le energy (continuous_const (y := r)))).image
      cont).isClosed
    have out : (0 : ℝ) ∈ (F '' (K ∩ {z | G z ≤ r}))ᶜ := by
      rintro ⟨z, ⟨hz, rz⟩, eq⟩
      exact hr.not_ge ((least z hz eq).trans rz)
    filter_upwards [small (closed.isOpen_compl.mem_nhds out)] with t ht
    exact lt_of_not_ge fun h => ht ⟨y t, ⟨stay t, h⟩, rfl⟩
  · intro r hr
    filter_upwards [lim.eventually (gt_mem_nhds hr), bound] with t ht le
    exact le.trans_lt ht

private theorem comparison {p q r s t C f : ℝ} (pos : 0 < t)
    {c : ℝ} (ne : c ≠ 0) (hf : 0 ≤ f) (hq : 0 ≤ q)
    (best : f + (t*c)^2 * (q - t*s) ≤ (t*c)^2 * (p - t*r))
    (bound : |s - r| ≤ C) :
    f ≤ (t*c)^2 * (p + t*C) ∧ q ≤ p + t*C := by
  have h : f + (t*c)^2 * q ≤ (t*c)^2 * (p + t*C) := calc
    _ = f + (t*c)^2 * (q - t*s) + (t*c)^2 * (t*s) := by ring
    _ ≤ (t*c)^2 * (p - t*r) + (t*c)^2 * (t*s) := add_le_add_left best _
    _ = (t*c)^2 * (p + t*(s-r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (abs_le.mp bound).2 pos.le) _) (sq_nonneg _)
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hq)).trans h,
    (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (mul_ne_zero pos.ne' ne))).mp
      ((le_add_of_nonneg_left hf).trans h)⟩

/-- The minimizers of `F + (tc)² (G - t a·x)` converge in energy to
the least energy of a zero in the compact set. -/
private theorem penalized (cont : Continuous F) (energy : Continuous G)
    (fpos : ∀ z, 0 ≤ F z) (gpos : ∀ z, 0 ≤ G z)
    (compact : IsCompact K) (inside : x ∈ K) (live : F x = 0)
    (least : ∀ z ∈ K, F z = 0 → G x ≤ G z) (a : σ → ℝ)
    {c : ℝ} (ne : c ≠ 0) :
    ∃ y : ℝ → σ → ℝ, Tendsto (fun t => G (y t)) (𝓝[>] (0 : ℝ)) (𝓝 (G x)) ∧
      ∀ t : ℝ, IsMinOn (F + (t*c)^2 • (G - t • ⇑(dot a))) K (y t) := by
  have nonempty : K.Nonempty := ⟨x, inside⟩
  have aux (t : ℝ) : Continuous (F + (t*c)^2 • (G - t • ⇑(dot a))) :=
    cont.add ((energy.sub ((dot a).continuous.const_smul t)).const_smul ((t*c)^2))
  choose y stay best using fun t => compact.exists_isMinOn nonempty (aux t).continuousOn
  obtain ⟨w, _, high⟩ := compact.exists_isMaxOn nonempty
    (((dot a).continuous.sub (continuous_const (y := dot a x))).abs.continuousOn)
  let C := |dot a w - dot a x|
  have compare : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F (y t) ≤ (t*c)^2 * (G x + t*C) ∧ G (y t) ≤ G x + t*C := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have opt := best t inside
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, live, zero_add] at opt
    exact comparison ht ne (fpos _) (gpos _) opt (high (stay t))
  have h₁ : Tendsto (fun t => G x + t*C) (𝓝[>] (0 : ℝ)) (𝓝 (G x)) := by
    have h : Continuous (fun t : ℝ => G x + t*C) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have h₂ : Tendsto (fun t => (t*c)^2 * (G x + t*C)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (t*c)^2 * (G x + t*C)) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have small : Tendsto (fun t => F (y t)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
      (Eventually.of_forall fun t => fpos (y t)) (compare.mono fun _ h => h.1)
  exact ⟨y, approach cont energy compact least stay small h₁ (compare.mono fun _ h => h.2), best⟩

/-- Perturb around the same minimizing value in every direction. Requiring
`‖z‖ ≤ G z + 1` keeps the minimizers away from the boundary of the ball. -/
theorem minimum [DecidableEq σ] (smooth : Differentiable ℝ F) (energy : Differentiable ℝ G)
    (fpos : ∀ z, 0 ≤ F z) (gpos : ∀ z, 0 ≤ G z) (grow : ∀ z, ‖z‖ ≤ G z + 1)
    (zero : ∃ z, F z = 0) :
    ∃ x, F x = 0 ∧ ∀ (a : σ → ℝ) (c : ℝ), c ≠ 0 → ∃ y : ℝ → σ → ℝ,
      Tendsto (fun t => G (y t)) (𝓝[>] (0 : ℝ)) (𝓝 (G x)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
        fderiv ℝ F (y t) (Pi.single i 1) + (t*c)^2 * fderiv ℝ G (y t) (Pi.single i 1) =
          (t*c)^2 * (t * a i) := by
  obtain ⟨z, hz⟩ := zero
  let K := Metric.closedBall (0 : σ → ℝ) (G z + 2)
  have compact : IsCompact K := isCompact_closedBall _ _
  have sub := compact.inter_right (isClosed_eq smooth.continuous (continuous_const (y := 0)))
  have inside : z ∈ K := by
    unfold K
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [grow z]
  obtain ⟨x, ⟨hx, hit⟩, least⟩ := sub.exists_isMinOn ⟨z, inside, hz⟩ energy.continuous.continuousOn
  have le : G x ≤ G z := least ⟨inside, hz⟩
  refine ⟨x, hit, fun a c ne => ?_⟩
  obtain ⟨y, lim, best⟩ := penalized smooth.continuous energy.continuous fpos gpos
    compact hx hit (fun u hu zero => least ⟨hu, zero⟩) a ne
  refine ⟨y, lim, ?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds (show G x < G z + 1 by linarith))] with t ht i
  have nb : K ∈ 𝓝 (y t) := by
    have inner : ‖y t‖ < G z + 2 := by
      change G (y t) < _ at ht
      linarith [grow (y t)]
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds inner)] with u hu
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hu.le)
  have crit := ((best t).isLocalMin nb).hasFDerivAt_eq_zero
    ((smooth (y t)).hasFDerivAt.add (((energy (y t)).hasFDerivAt.sub
      ((dot a).hasFDerivAt.const_smul t)).const_smul ((t*c)^2)))
  have entry := DFunLike.congr_fun crit (Pi.single i 1)
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, dot_single, zero_apply] at entry
  linarith

end Max.Hypotheses.PolyMax.Height.Radius
