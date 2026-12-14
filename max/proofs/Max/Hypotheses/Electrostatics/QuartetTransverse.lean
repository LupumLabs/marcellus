import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-! # Transverse uniqueness at a singular quartet

In the anchored plane with weights (a, -a, c, -c), write the coordinates
as (0, w, u, v). Factor the constraint exactly by s² (u - v). The remaining
factor has a nonzero limit even if u and v agree at some samples.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false
noncomputable section

open Filter Topology Asymptotics

variable {ι : Type*} {l : Filter ι} {f : ℂ → ℂ} {s u v w : ι → ℂ} {a c h p : ℂ}

/-- Secant slope extended on the diagonal by the derivative at the base point. -/
def secant (g : ℂ → ℂ) (x y : ℂ) : ℂ :=
  deriv g 0 + (g x - g y - (x - y) * deriv g 0) / (x - y)

theorem secant_mul (g : ℂ → ℂ) (x y : ℂ) :
    (x - y) * secant g x y = g x - g y := by
  by_cases h : x = y
  · simp [h]
  rw [secant, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
  ring

theorem secant_limit {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {x y : ι → ℂ}
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i => secant g (x i) (y i)) l (𝓝 (deriv g 0)) := by
  have little : (fun z : ℂ × ℂ => g z.1 - g z.2 - (z.1 - z.2) * deriv g 0)
      =o[𝓝 ((0, 0) : ℂ × ℂ)] (fun z => z.1 - z.2) :=
    hg.hasStrictDerivAt.hasStrictFDerivAt.isLittleO
  have lim := (isLittleO_iff_tendsto (by
    intro z hz
    simp [sub_eq_zero.mp hz])).mp little
  simpa only [secant, add_zero, Function.comp_def] using
    (lim.comp (hx.prodMk_nhds hy)).const_add (deriv g 0)

private theorem slope_mul (f : ℂ → ℂ) (x : ℂ) :
    x * dslope f 0 x = f x - f 0 := by
  simpa only [smul_eq_mul, sub_zero] using sub_smul_dslope f 0 x

private theorem second (f : ℂ → ℂ) (hg : AnalyticAt ℂ (dslope f 0) 0) :
    deriv (deriv f) 0 = 2 * deriv (dslope f 0) 0 := by
  let g := dslope f 0
  have eq : f = fun x => x * g x + f 0 := by
    funext x
    rw [show x * g x = _ from slope_mul f x, sub_add_cancel]
  have d : deriv f =ᶠ[𝓝 0] fun x => g x + x * deriv g x := by
    filter_upwards [hg.eventually_analyticAt] with x hx
    have dg := ((hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt).add_const (f 0)
    conv_lhs => rw [eq]
    simpa only [g, one_mul] using! dg.deriv
  rw [d.deriv_eq]
  have dd := hg.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' 0).mul hg.deriv.differentiableAt.hasDerivAt)
  simpa only [g, one_mul, zero_mul, add_zero, two_mul] using! dd.deriv

private def remainder (f : ℂ → ℂ) (s w u v : ℂ) : ℂ :=
  (u - w) * secant (dslope f 0) (s * u) (s * w) +
    v * secant (dslope f 0) (s * u) (s * v)

private theorem factor (f : ℂ → ℂ) (s w u v : ℂ) (mass : a * w = c * (u - v)) :
    c * (f (s * u) - f (s * v)) - a * (f (s * w) - f 0) =
      c * s ^ 2 * (u - v) * remainder f s w u v := by
  let g := dslope f 0
  unfold remainder
  linear_combination
    -c * slope_mul f (s * u) + c * slope_mul f (s * v) + a * slope_mul f (s * w) -
    s * g (s * w) * mass - c * s * (u - v) * secant_mul g (s * u) (s * w) -
    c * s * v * secant_mul g (s * u) (s * v)

/-- Only convergence of the samples is needed. -/
theorem transverse (hf : AnalyticAt ℂ f 0) (curved : deriv (deriv f) 0 ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0)
    (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ i in l, s i ≠ 0)
    (hw : Tendsto w l (𝓝 0)) (hu : Tendsto u l (𝓝 h)) (hv : Tendsto v l (𝓝 h))
    (mass : ∀ᶠ i in l, a * w i = c * (u i - v i))
    (law : ∀ᶠ i in l, a * (f (s i * w i) - f 0) = c * (f (s i * u i) - f (s i * v i))) :
    ∀ᶠ i in l, w i = 0 ∧ u i = v i := by
  obtain ⟨p, hp⟩ := hf
  have hg : AnalyticAt ℂ (dslope f 0) 0 := ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have su := hs.mul hu
  have sv := hs.mul hv
  have sw := hs.mul hw
  rw [zero_mul] at su sv sw
  have lim := ((hu.sub hw).mul (secant_limit hg su sw)).add (hv.mul (secant_limit hg su sv))
  rw [sub_zero, ← mul_add, ← two_mul, ← second f hg] at lim
  filter_upwards [lim.eventually_ne (mul_ne_zero hh curved), hs', mass, law] with i hn hi hm he
  have eq := factor f (s i) (w i) (u i) (v i) hm
  rw [he, sub_self] at eq
  have nz := (mul_eq_zero.mp eq.symm).resolve_right hn
  have same := sub_eq_zero.mp ((mul_eq_zero.mp nz).resolve_left (mul_ne_zero hc (pow_ne_zero _ hi)))
  rw [same, sub_self, mul_zero] at hm
  exact ⟨(mul_eq_zero.mp hm).resolve_left ha, same⟩

def branch (p z : ℂ) : ℂ := (1 + z) ^ p

@[simp] theorem branch_zero (p : ℂ) : branch p 0 = 1 := by simp [branch]

theorem branch_analytic (p : ℂ) : AnalyticAt ℂ (branch p) 0 :=
  (analyticAt_const.add analyticAt_id).cpow analyticAt_const
    (by simp)

theorem branch_deriv (p : ℂ) {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    HasDerivAt (branch p) (p * branch (p - 1) z) z := by
  simpa only [branch, mul_one] using!
    (((hasDerivAt_id' z).const_add 1).cpow_const (c := p) hz)

theorem branch_second (p : ℂ) : deriv (deriv (branch p)) 0 = p * (p - 1) := by
  have near : ∀ᶠ z : ℂ in 𝓝 0, 1 + z ∈ Complex.slitPlane :=
    (continuousAt_const.add continuousAt_id).eventually
      (Complex.isOpen_slitPlane.eventually_mem (by simp))
  have d : deriv (branch p) =ᶠ[𝓝 0] fun z => p * branch (p - 1) z :=
    near.mono fun _ hz => (branch_deriv p hz).deriv
  rw [d.deriv_eq]
  simpa using ((branch_deriv (p - 1) (z := 0)
    (by simp)).const_mul p).deriv

/-- Both quartet exponents are covered, with s equal to t² or t³. -/
theorem branch_transverse (hp : p ≠ 0) (hp' : p ≠ 1)
    (ha : a ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0)
    (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ i in l, s i ≠ 0)
    (hw : Tendsto w l (𝓝 0)) (hu : Tendsto u l (𝓝 h)) (hv : Tendsto v l (𝓝 h))
    (mass : ∀ᶠ i in l, a * w i = c * (u i - v i))
    (law : ∀ᶠ i in l, a * (branch p (s i * w i) - 1) =
      c * (branch p (s i * u i) - branch p (s i * v i))) :
    ∀ᶠ i in l, w i = 0 ∧ u i = v i :=
  transverse (branch_analytic p) (by rw [branch_second]; exact mul_ne_zero hp (sub_ne_zero.mpr hp'))
    ha hc hh hs hs' hw hu hv mass (by simpa only [branch_zero] using law)

/-- At a zero base profile a different pairing can persist for every exponent. -/
theorem zero_base (p : ℂ) :
    ∃ w u v : ℂ → ℂ,
      Tendsto w (𝓝[≠] 0) (𝓝 0) ∧ Tendsto u (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto v (𝓝[≠] 0) (𝓝 0) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), w s = u s - v s ∧
        branch p (s * w s) - 1 = branch p (s * u s) - branch p (s * v s) ∧ u s ≠ v s := by
  refine ⟨id, id, fun _ => 0, nhdsWithin_le_nhds, nhdsWithin_le_nhds, tendsto_const_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa using (show s ≠ 0 from hs)

end
end Max.Hypotheses.Electrostatics.Quartet
