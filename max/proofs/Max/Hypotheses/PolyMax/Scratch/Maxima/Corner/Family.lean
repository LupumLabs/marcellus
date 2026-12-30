import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Cubic

/-! # Exact counterexamples to Probe's cubic conjecture C1

For 1 ≤ t < 2 the background passes the entire weighted trace test and has no
nondegenerate local maximum. Subtracting the reciprocal distance to the origin
creates a strict nondegenerate local maximum at (0,1). Everything here concerns
the polynomial model, with no assertion about a realization by charges.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Family

open Cubic Local Filter Topology
open scoped Gradient

set_option autoImplicit false
noncomputable section

/-- Horizontal coordinate vector. -/
def ex : Plane := !₂[1, 0]

/-- Vertical coordinate vector and the candidate maximum. -/
def ey : Plane := !₂[0, 1]

theorem ex_ne : ex ≠ 0 := by
  intro h
  have a := congrArg (fun v : Plane => v 0) h
  norm_num [ex] at a

theorem ey_ne : ey ≠ 0 := by
  intro h
  have a := congrArg (fun v : Plane => v 1) h
  norm_num [ey] at a

/-- The weighted trace of the actual second Fréchet derivative in the plane. -/
def weightedTrace (f : Plane → ℝ) (z : Plane) : ℝ :=
  iteratedFDeriv ℝ 2 f z ![ex, ex] + 2 * iteratedFDeriv ℝ 2 f z ![ey, ey]

/-- Every cubic background of the corner form has constant weighted trace. -/
theorem trace_poly (p : Data) (z : Plane) : weightedTrace (poly p) z = p.a + 2 * p.d := by
  unfold weightedTrace
  simp only [iteratedFDeriv_two_apply]
  change hess (poly p) z ex ex + 2 * hess (poly p) z ey ey = _
  rw [poly_hess, poly_hess]
  norm_num [form, ex, ey]
  ring

/-- The weighted trace test alone rules out nondegenerate maxima of a C² function. -/
theorem not_max_of_trace {f : Plane → ℝ} {z : Plane} (sm : ContDiffAt ℝ 2 f z)
    (tr : 0 ≤ weightedTrace f z) : ¬NondegenerateLocalMax f z := by
  intro hm
  unfold weightedTrace at tr
  simp only [iteratedFDeriv_two_apply] at tr
  change 0 ≤ hess f z ex ex + 2 * hess f z ey ey at tr
  linarith only [tr, hess_neg sm hm ex ex_ne, hess_neg sm hm ey ey_ne]

/-- Coefficients of the family in the order c, h₁, h₂, h₃, l₁, l₂. -/
def family (t : ℝ) : Data := ⟨1, -2, 3, t, -3 / 2, -(t + 1)⟩

/-- Polynomial background. -/
def P (t : ℝ) := poly (family t)

/-- Corner potential. -/
def g (t : ℝ) := model (family t)

/-- The background in the original scalar coordinates. -/
theorem P_eq (t x y : ℝ) : P t !₂[x, y] =
    x ^ 3 - 3 / 2 * x * y ^ 2 - x ^ 2 + 3 * x * y + t / 2 * y ^ 2 -
      3 / 2 * x - (t + 1) * y := by
  norm_num [P, poly, family]
  ring

/-- The model uses the ordinary Euclidean distance and unit pole strength. -/
theorem g_eq (t x y : ℝ) : g t !₂[x, y] = P t !₂[x, y] - 1 / Real.sqrt (x ^ 2 + y ^ 2) := by
  simp [g, P, model, radius]

/-- The exact trace, including the zero boundary t = 1. -/
theorem trace_P (t : ℝ) (z : Plane) : weightedTrace (P t) z = 2 * t - 2 := by
  rw [P, trace_poly]
  unfold family
  dsimp
  ring

/-- The background has no nondegenerate local maximum anywhere in the plane. -/
theorem no_background_max {t : ℝ} (ht : 1 ≤ t) (z : Plane) :
    ¬NondegenerateLocalMax (P t) z := by
  apply not_max_of_trace (f := P t) (poly_smooth (family t) z)
  rw [trace_P]
  linarith

/-- The first Fréchet derivative vanishes at the proposed point for every parameter. -/
theorem critical (t : ℝ) : fderiv ℝ (g t) ey = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [g, model_deriv _ ey_ne, poly_deriv, dot, radius]
  norm_num [family, dx, dy, ey]

/-- The genuine planar gradient is zero at the proposed point. -/
theorem grad_zero (t : ℝ) : ∇ (g t) ey = 0 := by
  simp [gradient, critical]

/-- The Hessian at the proposed point is diagonal with entries -1 and t − 2. -/
theorem diagonal (t : ℝ) (u v : Plane) :
    iteratedFDeriv ℝ 2 (g t) ey ![u, v] = -u 0 * v 0 + (t - 2) * u 1 * v 1 := by
  rw [iteratedFDeriv_two_apply]
  change hess (model (family t)) ey u v = _
  rw [model_hess _ ey_ne, poly_hess, dot, dot, dot, radius]
  norm_num [form, ey, family]
  ring

/-- The Hessian is negative definite for t < 2. -/
theorem negative {t : ℝ} (ht : t < 2) (v : Plane) (hv : v ≠ 0) :
    hess (g t) ey v v < 0 := by
  have h := diagonal t v v
  rw [iteratedFDeriv_two_apply] at h
  change hess (g t) ey v v = _ at h
  rw [h]
  have nonneg : 0 ≤ (2 - t) * v 1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro eq
      exact hv (PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, eq⟩))
    have lt := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero h1)
    rw [h0]
    linarith
  linarith only [nonneg, sq_pos_of_ne_zero h0]

/-- Exact parameter range for a nondegenerate maximum at this point. -/
theorem max_iff (t : ℝ) : NondegenerateLocalMax (g t) ey ↔ t < 2 := by
  rw [nondegenerate_iff (f := g t) (model_smooth (family t) ey_ne)]
  refine ⟨fun h => ?_, fun ht => ⟨critical t, negative ht⟩⟩
  have h₂ := diagonal t ey ey
  rw [iteratedFDeriv_two_apply] at h₂
  change hess (g t) ey ey ey = _ at h₂
  have neg := (h₂.symm.trans_lt (h.2 ey ey_ne))
  norm_num [ey] at neg
  linarith

/-- The entire counterexample family, including strict local maximality. -/
theorem counterexample {t : ℝ} (lo : 1 ≤ t) (hi : t < 2) :
    (∀ z, weightedTrace (P t) z = 2 * t - 2 ∧ 0 ≤ weightedTrace (P t) z) ∧
    (∀ z, ¬NondegenerateLocalMax (P t) z) ∧ ∇ (g t) ey = 0 ∧
    (∀ u v, iteratedFDeriv ℝ 2 (g t) ey ![u, v] = -u 0 * v 0 + (t - 2) * u 1 * v 1) ∧
    NondegenerateLocalMax (g t) ey ∧ ∀ᶠ z in 𝓝 ey, z ≠ ey → g t z < g t ey := by
  refine ⟨fun z => ⟨trace_P t z, ?_⟩, no_background_max lo, grad_zero t, diagonal t,
    (max_iff t).mpr hi, strict_of_hess_neg (model_smooth (family t) ey_ne)
      (critical t) (negative hi)⟩
  rw [trace_P]
  linarith

/-- Probe's cubic C1, even with the additional background exclusion as a hypothesis. -/
def C1 : Prop :=
  ∀ p : Data, (p.c = 1 ∨ p.c = -1) → 0 ≤ p.a + 2 * p.d →
    (∀ z, ¬NondegenerateLocalMax (poly p) z) →
    ∀ z ≠ 0, ¬NondegenerateLocalMax (model p) z

/-- The member t = 5/4 refutes C1 with strictly positive weighted trace. -/
theorem not_C1 : ¬C1 := by
  intro claim
  have lo : (1 : ℝ) ≤ 5 / 4 := by norm_num
  exact claim (family (5 / 4)) (.inl rfl) (by norm_num [family])
    (no_background_max lo) ey ey_ne ((max_iff (5 / 4)).mpr (by norm_num))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Family
