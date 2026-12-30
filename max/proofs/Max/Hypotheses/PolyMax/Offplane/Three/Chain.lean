import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Derivatives of a derivative along a curve

E and G are real normed spaces, not assumed complete. For f : E → G write Df z for
`fderiv ℝ f z` and D²f z for `fderiv ℝ (fderiv ℝ f) z`. For a function g of one real
variable, g'' 0 is `iteratedDeriv 2 g 0`.

The derivative along a curve (`Chain.hasDerivAt`). Let f be C² at x ψ, and let x, κ : ℝ → E
have derivatives x', κ' at ψ. Then t ↦ Df (x t) (κ t) has derivative
D²f (x ψ) x' (κ ψ) + Df (x ψ) κ' at ψ. The map z ↦ Df z is differentiable at x ψ, and
evaluation (L, v) ↦ L v is bilinear and continuous.

The second derivative along a line (`Chain.line`). Let f be C² at y and κ ∈ E. Then the
second derivative at 0 of t ↦ f (y + t κ) is D²f y κ κ. Near 0 the first derivative of that
function is t ↦ Df (y + t κ) κ, and the derivative of this at 0 is given by `Chain.hasDerivAt`.

A curve that moves along κ (`Chain.cusp`). Let f be C² at x ψ, let x : ℝ → E have derivative
a κ ψ at ψ for a real a, and let κ : ℝ → E have derivative κ' at ψ. Then t ↦ Df (x t) (κ t)
has derivative a g'' 0 + Df (x ψ) κ' at ψ, where g t = f (x ψ + t κ ψ).

A combination (`Chain.combo`). Let μ : E → ℝ and F : E → G be C² at y, let κ ∈ E, let ℓ be a
continuous linear functional on G, and let b, c be real. Along t ↦ y + t κ, the second
derivative at 0 of μ - c (ℓ ∘ F - b) is that of μ minus c times ℓ of that of F.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Chain

open Filter Topology

set_option autoImplicit false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If g : ℝ → G has derivative D t at each t near 0 and D has derivative d at 0, then the
second derivative of g at 0 is d. -/
private lemma two {g D : ℝ → G} {d : G} (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (D t) t)
    (hD : HasDerivAt D d 0) : iteratedDeriv 2 g 0 = d := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [Filter.EventuallyEq.deriv_eq (hg.mono fun t h => h.deriv)]
  exact hD.deriv

/-- Let f be C² at x ψ, and let x, κ : ℝ → E have derivatives x', κ' at ψ. Then
t ↦ Df (x t) (κ t) has derivative D²f (x ψ) x' (κ ψ) + Df (x ψ) κ' at ψ. -/
theorem hasDerivAt {f : E → G} {x κ : ℝ → E} {x' κ' : E} {ψ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x ψ)) (hx : HasDerivAt x x' ψ) (hκ : HasDerivAt κ κ' ψ) :
    HasDerivAt (fun t => fderiv ℝ f (x t) (κ t))
      (fderiv ℝ (fderiv ℝ f) (x ψ) x' (κ ψ) + fderiv ℝ f (x ψ) κ') ψ := by
  have d2 : DifferentiableAt ℝ (fderiv ℝ f) (x ψ) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (d2.hasFDerivAt.comp_hasDerivAt ψ hx).clm_apply hκ

/-- Let f be C² at y and κ ∈ E. At each t near 0, t ↦ f (y + t κ) has derivative
Df (y + t κ) κ, and t ↦ Df (y + t κ) κ has derivative D²f y κ κ at 0. -/
private lemma along {f : E → G} {y κ : E} (hf : ContDiffAt ℝ 2 f y) :
    (∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ => f (y + t • κ)) (fderiv ℝ f (y + t • κ) κ) t) ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • κ) κ) (fderiv ℝ (fderiv ℝ f) y κ κ) 0 := by
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • κ) κ t := fun t => by
    simpa using HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id t) κ)
  have tc : Tendsto (fun t : ℝ => y + t • κ) (𝓝 0) (𝓝 y) := by
    simpa using (hc 0).continuousAt.tendsto
  refine ⟨?_, ?_⟩
  · have d1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
      (hf.eventually (by simp)).mono fun z h => h.differentiableAt two_ne_zero
    filter_upwards [tc.eventually d1] with t h
    exact h.hasFDerivAt.comp_hasDerivAt t (hc t)
  · have := hasDerivAt (κ := fun _ => κ) (ψ := 0) (by simpa using hf) (hc 0)
      (hasDerivAt_const 0 κ)
    simpa using this

/-- Let f be C² at y and κ ∈ E. The second derivative at 0 of t ↦ f (y + t κ) is
D²f y κ κ. -/
theorem line {f : E → G} {y κ : E} (hf : ContDiffAt ℝ 2 f y) :
    iteratedDeriv 2 (fun t : ℝ => f (y + t • κ)) 0 = fderiv ℝ (fderiv ℝ f) y κ κ :=
  two (along hf).1 (along hf).2

/-- Let f be C² at x ψ, let x : ℝ → E have derivative a κ ψ at ψ, and let κ : ℝ → E have
derivative κ' at ψ. Then t ↦ Df (x t) (κ t) has derivative a g'' 0 + Df (x ψ) κ' at ψ, where
g t = f (x ψ + t κ ψ). -/
theorem cusp {f : E → G} {x κ : ℝ → E} {κ' : E} {a : ℝ} {ψ : ℝ}
    (hf : ContDiffAt ℝ 2 f (x ψ)) (hx : HasDerivAt x (a • κ ψ) ψ) (hκ : HasDerivAt κ κ' ψ) :
    HasDerivAt (fun t => fderiv ℝ f (x t) (κ t))
      (a • iteratedDeriv 2 (fun t : ℝ => f (x ψ + t • κ ψ)) 0 + fderiv ℝ f (x ψ) κ') ψ := by
  have := hasDerivAt hf hx hκ
  rwa [map_smul, smul_apply, ← line hf] at this

/-- Let μ : E → ℝ and F : E → G be C² at y, let κ ∈ E, let ℓ be a continuous linear
functional on G, and let b, c be real. Along t ↦ y + t κ, the second derivative at 0 of
μ - c (ℓ ∘ F - b) is that of μ minus c times ℓ of that of F. -/
theorem combo {μ : E → ℝ} {F : E → G} {y κ : E} (hμ : ContDiffAt ℝ 2 μ y)
    (hF : ContDiffAt ℝ 2 F y) (ℓ : G →L[ℝ] ℝ) (b c : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => μ (y + t • κ) - c * (ℓ (F (y + t • κ)) - b)) 0 =
      iteratedDeriv 2 (fun t : ℝ => μ (y + t • κ)) 0 -
        c * ℓ (iteratedDeriv 2 (fun t : ℝ => F (y + t • κ)) 0) := by
  obtain ⟨dμ, dμ'⟩ := along (κ := κ) hμ
  obtain ⟨dF, dF'⟩ := along (κ := κ) hF
  rw [line hμ, line hF]
  refine two ?_ (HasDerivAt.sub dμ' (HasDerivAt.const_mul c
    (ℓ.hasFDerivAt.comp_hasDerivAt 0 dF')))
  filter_upwards [dμ, dF] with t h1 h2
  exact HasDerivAt.sub h1 (HasDerivAt.const_mul c
    (HasDerivAt.sub_const b (ℓ.hasFDerivAt.comp_hasDerivAt t h2)))

end Max.Hypotheses.PolyMax.Offplane.Chain
