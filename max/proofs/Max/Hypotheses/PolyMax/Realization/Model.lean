import Max.Hypotheses.PolyMax.Realization.Profile
import Max.Hypotheses.PolyMax.Realization.Pullback
import Max.Hypotheses.PolyMax.JetMoments
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # A common local problem for direct and inverted clusters

Keep the chart separate from the scaling. Two charts may use exactly
the same physical sites and charges at each scale.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- At zero scale the normalized potential is the nested polynomial.
The identity with the physical potential is needed only off that scale. -/
structure LimitProfile (D : ℕ) (t : ℝ) (U : ℝ → Space → ℝ) where
  scale : ℝ
  positive : 0 < scale
  mass : ℝ
  value : ℝ × Space → ℝ
  smooth : ∀ {x : Space}, x ≠ 0 → ContDiffAt ℝ 2 value (0,x)
  limit : ∀ x : Space, value (0,x) = HarmonicJet.nested D t (fun j => x j)
  realizes : ∀ {x : Space}, x ≠ 0 → ∀ᶠ z : ℝ × Space in 𝓝 (0,x), z.1 ≠ 0 →
    scale * U z.1 (z.1 • z.2) = mass + z.1^D * value z

/-- The physical sites need only be continuous at zero. All higher
regularity is required of the rescaled potential in the chosen chart. -/
structure Model (D N : ℕ) (t : ℝ) where
  p : ℝ → Fin N → Space
  continuous : ContinuousAt p 0
  charges : ℝ → Fin N → ℝ
  chart : Space → Space
  inj : Function.Injective chart
  regular : ContDiffAt ℝ 2 chart 0
  bijective : ∀ᶠ y in 𝓝 0, Function.Bijective (fderiv ℝ chart y)
  off : ∀ i, chart 0 ≠ p 0 i
  data : LimitProfile D t (fun s y => Kelvin.potential (p s) (charges s) (chart y))

variable {N D : ℕ} {t : ℝ}

def Family.data (F : Family D N t) :
    LimitProfile D t (fun s => Kelvin.potential F.p (F.charges s)) where
  scale := 1
  positive := one_pos
  mass := F.mass
  value := F.profile
  smooth := F.smooth
  limit := F.limit
  realizes hx := by simpa only [one_mul] using F.realizes hx

def LimitProfile.direct {p : ℝ → Fin N → Space} {q : ℝ → Fin N → ℝ}
    (F : LimitProfile D t (fun s => Kelvin.potential (p s) (q s)))
    (cont : ContinuousAt p 0) (unit : ∀ i, ‖p 0 i‖ = 1) : Model D N t where
  p := p
  continuous := cont
  charges := q
  chart := id
  inj := Function.injective_id
  regular := contDiffAt_id
  bijective := Eventually.of_forall fun x => by simp [fderiv_id, Function.bijective_id]
  off i := by
    change (0 : Space) ≠ p 0 i
    rw [ne_comm]
    exact norm_ne_zero_iff.mp (by rw [unit]; norm_num)
  data := F

def Family.direct (F : Family D N t) : Model D N t :=
  LimitProfile.direct (p := fun _ => F.p) F.data continuousAt_const F.unit

namespace Model

variable (F : Model D N t)

def force (s : ℝ) := pull F.chart F.data.scale (field (F.p s) (F.charges s))

theorem potential_deriv {y : Space} (s : ℝ) (h : ContDiffAt ℝ 2 F.chart y)
    (off : ∀ i, F.chart y ≠ F.p s i) :
    HasFDerivAt (fun u => F.data.scale * Kelvin.potential (F.p s) (F.charges s) (F.chart u))
      (-(innerSL ℝ (F.force s y))) y := by
  have left := ((potential_smooth off (F.charges s)).differentiableAt (by norm_num)).hasFDerivAt
  rw [fderiv_kelvin_potential off] at left
  have der := (left.comp y (h.differentiableAt (by norm_num)).hasFDerivAt).fun_const_smul F.data.scale
  convert! der using 1
  ext v
  simp only [force, pull, neg_apply, innerSL_apply_apply,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, mul_neg]

theorem transfer {y : Space} (s : ℝ) (h : ContDiffAt ℝ 2 F.chart y)
    (bij : Function.Bijective (fderiv ℝ F.chart y)) (off : ∀ i, F.chart y ≠ F.p s i)
    (zero : F.force s y = 0) :
    Equilibrium (F.p s) (F.charges s) (F.chart y) ∧ DifferentiableAt ℝ (F.force s) y ∧
      (fderiv ℝ (F.force s) y).det =
        (F.data.scale^3 * (fderiv ℝ F.chart y).det^2) *
          (fderiv ℝ (field (F.p s) (F.charges s)) (F.chart y)).det := by
  obtain ⟨eq, hd, det⟩ := pull_regular h bij F.data.positive
    (hasStrictFDerivAt_field off).hasFDerivAt.differentiableAt zero
  exact ⟨⟨off, eq⟩, hd, det⟩

end Model
end
end Max.Hypotheses.PolyMax.Realization
