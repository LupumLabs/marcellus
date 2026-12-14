import Mhd.Frontiers.RankOneKypRotationCell

/-! A single separating vector across a coefficient cell and a closed ratio interval. -/

namespace Mhd.RankOneKypRotation

open RankOneKypCostSaturation RankOneKypSparseLift Matrix

noncomputable section

/-- The maximum of a linear functional on a closed interval. -/
def support (w l h : ℝ) := w * (if w < 0 then l else h)

private theorem le_support (w : ℝ) {l h t : ℝ} (hl : l ≤ t) (hh : t ≤ h) :
    w * t ≤ support w l h := by
  unfold support
  split
  · exact mul_le_mul_of_nonpos_left hl (by assumption : w < 0).le
  · exact mul_le_mul_of_nonneg_left hh (by linarith)

/-- The chord bounds the allowable scale. The sign is crucial because the
test vector may have a nonzero scale component. -/
private theorem scale_chord {ρ q cap : ℝ} (hl : 1 ≤ ρ) (hh : ρ ≤ 11 / 10)
    (hn : 0 ≤ cap) (hc : coefficient ρ * q ≤ cap / 10) :
    q ≤ (1 - 10 * (ρ - 1)) * (cap / 640) + 10 * (ρ - 1) * (cap / 528) := by
  let t := 10 * (ρ - 1)
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : 0 ≤ 1 - t := by unfold t; linarith
  have h := mul_nonneg (mul_nonneg (mul_nonneg hn ht) ht')
    (show 0 ≤ 41 / 6600 + 7 / 13200 * t by positivity)
  apply le_of_mul_le_mul_left _ (coefficient_pos hl (by linarith))
  unfold coefficient at hc ⊢
  unfold t at h
  linarith only [hc, h]

structure Direction where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Direction

variable (d : Direction)

/-- Coordinates of the box and the cut are integer numerators in units of 1/n.
The rate is 80 times the ratio. -/
def upper14 (c : Cell) (r : ℝ) :=
  support (r * d.x * d.x + 150 * d.x * d.z) c.lo.Z c.hi.Z +
    support (r * d.x * d.y) c.lo.H c.hi.H -
    r * d.x * d.x * c.lo.P - r * d.y * d.y * c.lo.B

def upper23 (c : Cell) (r : ℝ) :=
  r * d.x * d.x * c.hi.P + support (r * d.x * d.y) c.lo.K c.hi.K +
    r * d.y * d.y * (c.hi.B - c.lo.Z) + support (150 * d.x * d.z) c.lo.V c.hi.V

def base (n cut : ℝ) :=
  n * (28 * d.y * d.y - 20 * d.x * d.x) - 150 * (d.y * d.z) * cut

def Separates (f : ℝ → ℝ) (n cap cut : ℝ) : Prop :=
  640 * (d.base n cut + f 80) + 75 * n * cap * d.z * d.z < 0 ∧
  528 * (d.base n cut + f 88) + 75 * n * cap * d.z * d.z < 0

variable {s : Slice} {c : Cell} {n cap cut ρ q Y : ℝ}

private theorem negative {f : ℝ → ℝ} (h : d.Separates f n cap cut)
    (hn : 0 < n) (hp : 0 ≤ cap) (hl : 1 ≤ ρ) (hh : ρ ≤ 11 / 10)
    (hc : coefficient ρ * q ≤ cap / 10) (hy : d.y * d.z * cut ≤ d.y * d.z * (n * Y))
    {a b : ℝ} (h₁ : a + 80 * b ≤ f 80) (h₂ : a + 88 * b ≤ f 88) :
    d.base n (n * Y) + (a + 80 * ρ * b) + 75 * n * q * d.z ^ 2 < 0 := by
  have hs := scale_chord hl hh hp hc
  have hq := mul_le_mul_of_nonneg_left hs (show 0 ≤ 75 * n * d.z ^ 2 by positivity)
  have hl' : d.base n cut + (a + 80 * b) + 75 * n * (cap / 640) * d.z ^ 2 < 0 :=
    by linarith only [h.1, h₁]
  have hh' : d.base n cut + (a + 88 * b) + 75 * n * (cap / 528) * d.z ^ 2 < 0 :=
    by linarith only [h.2, h₂]
  have hm := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1 - 10 * (ρ - 1) by linarith) hl'.le
  rcases hl.eq_or_lt with rfl | ht
  · unfold base at hl' ⊢
    linarith only [hl', hq, hy]
  have hk := mul_neg_of_pos_of_neg (show 0 < 10 * (ρ - 1) by linarith) hh'
  unfold base at hk hm ⊢
  linarith only [hm, hk, hq, hy]

private theorem nonneg {m : Block} (hm : (m.matrix q).PosSemidef) :
    0 ≤ m.d₁ * d.x ^ 2 + 2 * m.off * d.x * d.y + m.d₂ * d.y ^ 2 +
      15 / 4 * (2 * (m.u * d.x + m.v * d.y) * d.z + q * d.z ^ 2) := by
  have h := hm.dotProduct_mulVec_nonneg ![d.x, d.y, d.z]
  simp [Block.matrix, star_trivial, dotProduct, mulVec, Fin.sum_univ_three, cons_val_two] at h
  linarith only [h]

/-- Express the physical slice in grid units for the support evaluations. -/
def numerators (s : Slice) (n : ℝ) : Slice :=
  ⟨n * s.Z, n * s.V, n * s.P, n * s.B, n * s.H, n * s.K⟩

theorem excludes (h : d.Separates (d.upper14 c) n cap cut ∨ d.Separates (d.upper23 c) n cap cut)
    (hn : 0 < n) (hp : 0 ≤ cap) (hl : 1 ≤ ρ) (hh : ρ ≤ 11 / 10)
    (hc : coefficient ρ * q ≤ cap / 10) (hy : d.y * d.z * cut ≤ d.y * d.z * (n * Y))
    (hs : c.Contains (numerators s n)) : ¬ s.lifted Y ρ q := by
  intro ha
  rcases hs with ⟨⟨hz, hv, hP, hb, hH, hK⟩, ⟨hz', hv', hP', hb', hH', hK'⟩⟩
  simp only [numerators] at hz hv hP hb hH hK hz' hv' hP' hb' hH' hK'
  rcases h with h | h
  · have bound (r : ℝ) (hr : 0 ≤ r) :
        150 * d.x * d.z * (n * s.Z) +
        r * (d.x ^ 2 * (n * s.Z - n * s.P) + d.x * d.y * (n * s.H) - d.y ^ 2 * (n * s.B))
          ≤ d.upper14 c r := by
      unfold upper14
      linarith only [le_support (r * d.x * d.x + 150 * d.x * d.z) hz hz',
        le_support (r * d.x * d.y) hH hH',
        mul_le_mul_of_nonneg_left hP (mul_nonneg hr (sq_nonneg d.x)),
        mul_le_mul_of_nonneg_left hb (mul_nonneg hr (sq_nonneg d.y))]
    have hfail := d.negative h hn hp hl hh hc hy (bound 80 (by norm_num)) (bound 88 (by norm_num))
    have hpass := mul_nonneg hn.le (d.nonneg ha.1)
    unfold base at hfail
    simp only [Slice.block14] at hpass
    linarith only [hfail, hpass]
  · have bound (r : ℝ) (hr : 0 ≤ r) :
        150 * d.x * d.z * (n * s.V) +
        r * (d.x ^ 2 * (n * s.P) + d.x * d.y * (n * s.K) + d.y ^ 2 * (n * s.B - n * s.Z))
          ≤ d.upper23 c r := by
      unfold upper23
      linarith only [le_support (150 * d.x * d.z) hv hv',
        le_support (r * d.x * d.y) hK hK',
        mul_le_mul_of_nonneg_left hP' (mul_nonneg hr (sq_nonneg d.x)),
        mul_le_mul_of_nonneg_left (sub_le_sub hb' hz) (mul_nonneg hr (sq_nonneg d.y))]
    have hfail := d.negative h hn hp hl hh hc hy (bound 80 (by norm_num)) (bound 88 (by norm_num))
    have hpass := mul_nonneg hn.le (d.nonneg ha.2)
    unfold base at hfail
    simp only [Slice.block23] at hpass
    linarith only [hfail, hpass]

end Direction
end
end Mhd.RankOneKypRotation
