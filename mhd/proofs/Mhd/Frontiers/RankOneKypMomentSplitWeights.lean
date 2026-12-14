import Mhd.Frontiers.RankOneKypMomentSplitTests
import Mhd.Frontiers.RankOneKypMomentSurvivorsData

/-! Rational endpoint allocations, affine corrections and trace reserves. -/

namespace Mhd.RankOneKypMomentRigidity

open RankOneKypCollisionBase Survivors

noncomputable section

namespace Split

def V₁ : Sym := ⟨0.004134, 0.019230, 0.179200⟩
def V₂ : Sym := ⟨0.002315, -0.023059, 0.941641⟩
def H₁ : Sym := ⟨-0.338, -0.325, -0.315⟩
def H₂ : Sym := ⟨-0.247, 0.4735, 0.453⟩

def Q₁u : Sym := ⟨0.005353, 0.030333, 2.784655⟩
def Q₂u : Sym := ⟨0.012776, 0.152465, 2.992334⟩
def Q₁l : Sym := ⟨5 - Q₁u.top, -1 - Q₁u.off, 3 - Q₁u.bot⟩
def Q₂l : Sym := ⟨5 - Q₂u.top, -Q₂u.off, 3 - Q₂u.bot⟩

theorem V₁_psd : V₁.PSD := by constructor <;> norm_num [V₁]
theorem V₂_psd : V₂.PSD := by constructor <;> norm_num [V₂]
theorem Q₁u_psd : Q₁u.PSD := by constructor <;> norm_num [Q₁u]
theorem Q₂u_psd : Q₂u.PSD := by constructor <;> norm_num [Q₂u]
theorem Q₁l_psd : Q₁l.PSD := by constructor <;> norm_num [Q₁l, Q₁u]
theorem Q₂l_psd : Q₂l.PSD := by constructor <;> norm_num [Q₂l, Q₂u]

end Split

/-- Freeze the Y and mixed directions at the seed, including the reciprocal pivot. -/
structure SplitSeed where
  d : Dual
  p : Point ℝ
  t₀ : ℝ
  v : ℝ

namespace SplitSeed

open Split

def anchor (c : Root) : SplitSeed :=
  ⟨seed (collision c) (c.w / c.z) (15 / (4 * c.W ^ 2)), collision c, c.w / c.z, 15 / (4 * c.W ^ 2)⟩

variable (w : SplitSeed) (t : ℝ)

def x₁ := w.v * w.p.Z
def x₂ := w.v * (w.t₀ * w.p.Z)
def y := -(w.v * w.p.Y)

def α₁ := 1 + 2.414 * (t - w.t₀)
def α₂ := -w.d.μ + 0.724 * (t - w.t₀)

/-- Subtract the upper allocation and the affine correction from the seed. -/
def lower14 : Split.Sym :=
  ⟨w.d.a - V₁.top - (t - w.t₀) * H₁.top, -w.d.e / 2 - V₁.off - (t - w.t₀) * H₁.off,
   w.d.b - V₁.bot - (t - w.t₀) * H₁.bot⟩

def lower23 : Split.Sym :=
  ⟨w.d.f - V₂.top - (t - w.t₀) * H₂.top, -w.d.g / 2 - V₂.off - (t - w.t₀) * H₂.off,
   w.d.j - V₂.bot - (t - w.t₀) * H₂.bot⟩

structure Valid (ε : ℝ) : Prop where
  first : 0 ≤ w.α₁ t
  second : w.α₂ t ≤ 0
  left : ((w.lower14 t).reserve ε).PSD
  right : ((w.lower23 t).reserve ε).PSD

variable {w t} {ε : ℝ}

private theorem bounds {f : Split.Sym} {a b e : ℝ} (ha : a ≤ f.top) (hb : b ≤ f.bot)
    (hl : -e ≤ f.off) (hu : f.off ≤ e) (ha' : 0 ≤ a) (hb' : 0 ≤ b) (he : e ^ 2 ≤ a * b) :
    f.PSD :=
  ⟨ha'.trans ha, hb'.trans hb,
    (sq_le_sq.mpr ((abs_le.mpr ⟨hl, hu⟩).trans (le_abs_self e))).trans
      (he.trans (mul_le_mul ha hb hb' (ha'.trans ha)))⟩

/-- A single guard covers both rectangles. -/
theorem valid_of_enclosed (hd : w.d.Enclosed) (ht : |t - w.t₀| ≤ 1 / 25)
    (hε : ε + |t - w.t₀| / 2 ≤ 41 / 1000) : w.Valid t ε := by
  have hl := neg_le_abs (t - w.t₀)
  have hu := le_abs_self (t - w.t₀)
  constructor
  · unfold α₁
    linarith only [ht, hl]
  · unfold α₂
    linarith only [ht, hu, hd.μ]
  · apply bounds (a := 1.9) (b := 0.024) (e := 0.21) _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num)
    all_goals simp only [Split.Sym.reserve, lower14, V₁, H₁]
    · linarith only [hd.a, hl, hu, hε]
    · linarith only [hd.b, hl, hu, hε]
    · linarith only [hd.e.2, hl, ht]
    · linarith only [hd.e.1, hu, ht]
  · apply bounds (a := 1.7) (b := 0.024) (e := 0.20) _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num)
    all_goals simp only [Split.Sym.reserve, lower23, V₂, H₂]
    · linarith only [hd.f, hl, hu, hε]
    · linarith only [hd.j, hl, hu, hε]
    · linarith only [hd.g.2, hu, ht]
    · linarith only [hd.g.1, hl, ht]

theorem anchor_small (c : Root) (h : |t - c.w / c.z| ≤ 1 / 1000) :
    (anchor c).Valid t (1 / 25) := by
  apply valid_of_enclosed (seed_valid c).2
  all_goals simp only [anchor]; linarith only [h]

theorem anchor_large (c : Root) (h : |t - c.w / c.z| ≤ 1 / 25) :
    (anchor c).Valid t (1 / 50) := by
  apply valid_of_enclosed (seed_valid c).2 h
  simp only [anchor]
  linarith only [h]

end SplitSeed

end
end Mhd.RankOneKypMomentRigidity
