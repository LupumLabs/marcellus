import Mhd.Kyp.Hall.Contact.System
import Mhd.Certificates.Arithmetic.Bounds

/-! Bounds for the exact contact and every point of the secant box. -/

namespace Mhd.HallContrast.Continuation

open Mhd.Certificates

structure BaseBounds (A : SplitContact) : Prop where
  x : Bounds A.p.X 0.2568477417 0.2568477418
  y : Bounds A.p.Y (-0.3393639378) (-0.3393639377)
  j : Bounds A.q.X 0.25 0.25
  h : Bounds A.q.Y (-0.3362670646) (-0.3362670645)
  z : Bounds A.p.Z 0.5068612484 0.5068612485
  l : Bounds A.p.L 0.3384886232 0.3384886233
  r : Bounds A.r 1.3539544928 1.3539544929

structure PointBounds (P : SplitDesign) (c ε : ℝ) : Prop where
  x : Bounds P.slow.X 0.25684774 0.25685067
  y : Bounds P.slow.Y (-0.33936394) (-0.33936358)
  j : Bounds P.fastX 0.25 0.25000428
  h : Bounds P.fastY (-0.33626707) (-0.33626521)
  z : Bounds P.slow.Z 0.50686124 0.50688093
  l : Bounds P.slow.L 0.33846641 0.33848863
  e : Bounds ε 0 0.00003925
  r : Bounds (ratio c) 1.35388782 1.3539545

theorem null_diagonal {M : Block} {t : ℝ} (h : M.Weak) (he : M.eval 1 t = 0) :
    M.a = M.b * t^2 := by
  have hr := SplitContact.null_row h he
  unfold Block.eval at he
  linear_combination he - 2*t*hr

theorem base_bounds (A : SplitContact) (ha : A.Enclosure) : BaseBounds A := by
  have hz := ha.z
  have hr := ha.r
  have hy := ha.y
  have hu := ha.u
  have ht := null_diagonal A.slowLeft.1 A.slowLeft_zero
  norm_num [left, Block.penalize, A.hz] at ht
  have hu2 := hu.sq
  have hb : NonnegBounds (7/5 + 4*A.p.Y) 0.0425442488 0.0425442490 := by
    constructor <;> linarith only [hy.lo, hy.hi]
  have hp := hb.mul hu2
  have hm := hr.mul hz
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hp.hi, ht, hz.lo]
  · linarith only [hp.lo, ht, hz.hi]
  all_goals linarith only [hy.lo, hy.hi, A.hx, A.hy, A.hw, A.hz, A.hl, hm.lo, hm.hi,
    hz.lo, hz.hi, hr.lo, hr.hi]

theorem point_bounds (A : SplitContact) (ha : A.Enclosure) (δ : ℝ) (hd : 0 < δ)
    (hu : δ ≤ 0.0001) (v : Vec) (hv : InBox v) :
    PointBounds (design A δ v) (A.contrast - δ) (δ * v 6) := by
  have hb := base_bounds A ha
  have h (i : Fin 7) : δ * (center i - 0.001) ≤ δ * v i ∧
      δ * v i ≤ δ * (center i + 0.001) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hv i)
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hd.le,
      mul_le_mul_of_nonneg_left (by linarith) hd.le⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  change δ * (0.0282668 - 0.001) ≤ δ * v 0 ∧ δ * v 0 ≤ δ * (0.0282668 + 0.001) at h0
  change δ * (0.0025733 - 0.001) ≤ δ * v 1 ∧ δ * v 1 ≤ δ * (0.0025733 + 0.001) at h1
  change δ * (0.0417561 - 0.001) ≤ δ * v 2 ∧ δ * v 2 ≤ δ * (0.0417561 + 0.001) at h2
  change δ * (0.0175392 - 0.001) ≤ δ * v 3 ∧ δ * v 3 ≤ δ * (0.0175392 + 0.001) at h3
  change δ * (0.1957544 - 0.001) ≤ δ * v 4 ∧ δ * v 4 ≤ δ * (0.1957544 + 0.001) at h4
  change δ * (-0.2211308 - 0.001) ≤ δ * v 5 ∧ δ * v 5 ≤ δ * (-0.2211308 + 0.001) at h5
  change δ * (0.3914248 - 0.001) ≤ δ * v 6 ∧ δ * v 6 ≤ δ * (0.3914248 + 0.001) at h6
  constructor <;> constructor <;> try dsimp only [design, ratio, SplitContact.contrast]
  · linarith only [hd, hu, h0, hb.x.lo]
  · linarith only [hd, hu, h0, hb.x.hi]
  · linarith only [hd, hu, h1, hb.y.lo]
  · linarith only [hd, hu, h1, hb.y.hi]
  · linarith only [hd, hu, h2, hb.j.lo]
  · linarith only [hd, hu, h2, hb.j.hi]
  · linarith only [hd, hu, h3, hb.h.lo]
  · linarith only [hd, hu, h3, hb.h.hi]
  · linarith only [hd, hu, h4, hb.z.lo]
  · linarith only [hd, hu, h4, hb.z.hi]
  · linarith only [hd, hu, h5, hb.l.lo]
  · linarith only [hd, hu, h5, hb.l.hi]
  · linarith only [hd, hu, h6]
  · linarith only [hd, hu, h6]
  · linarith only [hd, hu, hb.r.lo]
  · linarith only [hd, hu, hb.r.hi]

end Mhd.HallContrast.Continuation
