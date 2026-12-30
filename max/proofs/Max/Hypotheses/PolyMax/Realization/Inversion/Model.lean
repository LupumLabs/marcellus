import Max.Hypotheses.PolyMax.Realization.Inversion
import Max.Hypotheses.PolyMax.Realization.Model

/-! # A single choice of physical charges for both inversion charts

The two chart factors agree on the sites. Zero background mass is
essential here. Multiplying a constant by a variable conformal factor
would introduce lower-order terms into the potential.
-/

namespace Max.Hypotheses.PolyMax.Realization.Inversion

open Electrostatics Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {a : ℝ} {Φ : Space → Space} {h : Space → ℝ}
  {D N : ℕ} {t : ℝ}

/-- The weight on a site depends only on the common sphere map. -/
def weights (a : ℝ) (p : Fin N → Space) (q : Fin N → ℝ) : Fin N → ℝ :=
  fun i => q i / hJ a (p i)

variable (ha : 0 < a) (h1 : a < 1) (C : Chart a Φ h)
include ha h1 C

theorem Chart.transformed (N : ℕ) :
    ∀ᶠ y in 𝓝 (0 : Space), ∀ p : Fin N → Space, (∀ i, ‖p i‖ = 1) → ∀ q : Fin N → ℝ,
      Kelvin.potential p (weights a p q) (Φ y) =
        Kelvin.potential (J a ∘ p) q y / h y := by
  filter_upwards [C.dist] with y hy p unit q
  unfold Kelvin.potential
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hy _ (unit i), weights, Function.comp_apply]
  have ne := (hJ_pos ha h1 (unit i)).ne'
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- The original and image sites may move with the scale. Both charts
use the same input rule and the same physical charge transformation. -/
def Chart.model {p u : ℝ → Fin N → Space} {w : ℝ → Fin N → ℝ}
    (cont : ContinuousAt p 0) (unit : ∀ᶠ s in 𝓝 0, ∀ i, ‖p s i‖ = 1)
    (F : LimitProfile D t (fun s => Kelvin.potential (u s) (w s)))
    (sites : ∀ᶠ s in 𝓝 0, u s = J a ∘ p s) (mass : F.mass = 0) :
    Model D N t where
  p := p
  continuous := cont
  charges s := weights a (p s) (w s)
  chart := Φ
  inj := C.inj
  regular := C.smooth
  bijective := C.deriv
  off i := by
    have hi := unit.self_of_nhds i
    have pos : 0 < Dist.dist (Φ 0) (p 0 i) := by
      rw [C.dist.self_of_nhds (p 0 i) hi, dist_zero_left, J_unit ha h1 hi, mul_one]
      exact div_pos C.pos (hJ_pos ha h1 hi)
    exact dist_pos.mp pos
  data := {
    scale := h 0 * F.scale
    positive := mul_pos C.pos F.positive
    mass := 0
    value z := h 0 * F.value z / h (z.1 • z.2)
    smooth {x} hx := by
      have hd : ContDiffAt ℝ 2 (fun z : ℝ × Space => h (z.1 • z.2)) (0,x) :=
        ContDiffAt.comp (f := fun z : ℝ × Space => z.1 • z.2) _ (by simpa using C.factor)
          (contDiffAt_fst.smul contDiffAt_snd)
      exact (contDiffAt_const.mul (F.smooth hx)).div hd (by simpa using C.pos.ne')
    limit x := by rw [zero_smul, mul_div_cancel_left₀ _ C.pos.ne', F.limit]
    realizes {x} hx := by
      have toZero : Tendsto (fun z : ℝ × Space => z.1 • z.2) (𝓝 (0,x)) (𝓝 (0 : Space)) := by
        simpa using ((continuous_fst.smul continuous_snd :
          Continuous (fun z : ℝ × Space => z.1 • z.2)).continuousAt (x := (0,x))).tendsto
      filter_upwards [toZero.eventually (C.transformed ha h1 N), F.realizes hx,
        continuousAt_fst.eventually (unit.and sites)] with z hq he ⟨un, image⟩ hs
      rw [hq _ un, ← image, mul_assoc, ← mul_div_assoc, he hs, mass, zero_add, zero_add]
      ring }

end
end Max.Hypotheses.PolyMax.Realization.Inversion
