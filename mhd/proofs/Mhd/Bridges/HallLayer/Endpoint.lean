import Mhd.Bridges.HallLayer.Decode
import Mhd.Bridges.HallLayer.Producer

/-! From a successful extracted line scan to the unique full-grid endpoint. -/

namespace Mhd.LayerCertificate

open Mhd.Generated.HallLayer
open HallAdjoint (Triple)
open HallAdjoint.Periodic (cartesian)
open NativeHallGuide HallMidpoint HallLayer

/-- The physical units, guide and grid identify the problem represented by
the input line. No separately supplied residual or stress bound is required. -/
theorem endpoint {p : Parameters} {line : Aeneas.Std.Slice Layer} {b : Bounds}
    {ny nz : ℕ} {m : Grid (Site line.length ny nz)} {F K : ℝ}
    (run : produce p line = Aeneas.Std.Result.ok (.Ok b))
    (hw : m.wraps = cartesian line.length ny nz) (hny : 0 < ny) (hnz : 0 < nz)
    (hF : 0 < F) (hK : 0 < K) (g : Triple) (h : ℝ)
    (hg : g.1 = F * p.guide.val)
    (hs : h * K * F / (8 * m.spacing.1 ^ 2) = (p.numerator.val : ℝ) / p.denominator.val)
    (hxy : m.spacing.1 ≤ p.aspect.val * m.spacing.2.1)
    (hxz : m.spacing.1 ≤ p.aspect.val * m.spacing.2.2) :
    let x := values line
    ∃ v, faradayResidual m (decodedMaterial ny nz K x) h (initialField ny nz F x + constant g) v = 0 ∧
      densityL2 ((2 : ℝ) • trialField ny nz F x - initialField ny nz F x + constant g - v) ^ 2 ≤
        4 * (ny : ℝ) * nz * (F * b.radius.val / p.denominator.val) ^ 2 ∧
      ∀ w, faradayResidual m (decodedMaterial ny nz K x) h
        (initialField ny nz F x + constant g) w = 0 → w = v := by
  have cert := accepted run
  obtain ⟨u, v, hm, he, _, _, hc⟩ := cert.root hw hny hnz hF hK g h hg hs hxy hxz
  obtain ⟨_, hq, _, _, _, _, _, fin⟩ := cert
  have hp := fin.positive
  exact endpoint_of_root hm he hc (by positivity)

end Mhd.LayerCertificate
