import Max.Hypotheses.PolyMax.Splitting.Principal
import Mathlib.Analysis.Complex.Basic

/-! # A transverse disk for a homogeneous field

The chart takes the plane at height one to an affine slice. On this
slice the projected field starts with a nonconstant complex power.
-/

namespace Max.Hypotheses.PolyMax

open Filter Topology Asymptotics

set_option autoImplicit false

structure PowerSection (H : Space → Space) (b : Space) where
  chart : (ℝ × ℂ) ≃L[ℝ] Space
  proj : Space →L[ℝ] ℂ
  ker : ∀ y, proj y = 0 ↔ ∃ t : ℝ, y = t • b
  order : ℕ
  pos : 0 < order
  error : (fun z : ℂ => proj (H (chart (1,z))) - z ^ order) =o[𝓝 0]
    (fun z : ℂ => ‖z‖ ^ order)

end Max.Hypotheses.PolyMax
