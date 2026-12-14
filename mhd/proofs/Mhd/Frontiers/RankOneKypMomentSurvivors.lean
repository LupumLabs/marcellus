import Mhd.Frontiers.RankOneKypMomentSurvivorsModel
import Mhd.Frontiers.RankOneKypMomentSurvivorsPivot
import Mhd.Frontiers.RankOneKypMomentSurvivorsData
import Mhd.Frontiers.RankOneKypMomentSurvivorsTests

/-!
A global supporting inequality for degree-two moments at fixed
collision parameters. The error is measured about the benchmark, including
any displacement of the means. The functional need not have a measure.
-/

namespace Mhd.RankOneKypMomentRigidity

open Matrix RankOneKypCollisionBase
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Survivors

variable (p : Point ℝ) (t v : ℝ) (w : Point E) (o : E)

def error : ℝ := ⟪w.X,w.X⟫ + ⟪w.Y,w.Y⟫ + ⟪w.Z,w.Z⟫ +
  ⟪w.P,w.P⟫ + ⟪w.B,w.B⟫ + ⟪w.H,w.H⟫ + ⟪w.K,w.K⟫

namespace Dual

variable (d : Dual)

def residual : ℝ :=
  ⟪w.X,w.X⟫ + d.yy p v*⟪w.Y,w.Y⟫ + d.zz p t v*⟪w.Z,w.Z⟫ +
  48*⟪w.P,w.P⟫ + 4*⟪w.B,w.B⟫ + ⟪w.H,w.H⟫ + 4*⟪w.K,w.K⟫ +
  t*(1-d.μ)*⟪w.X,w.Y⟫ + t*⟪w.X,w.H⟫ + ⟪w.X,w.K⟫ +
  (4-d.μ)*⟪w.Y,w.H⟫ - d.μ*t*⟪w.Y,w.K⟫ +
  d.yz p t v*⟪w.Y,w.Z⟫ + zp p t v*⟪w.Z,w.P⟫ +
  d.μ*(1-t*t)*⟪w.Z,w.B⟫ - 20*⟪w.P,w.B⟫

private theorem pair (x y : E) (k c : ℝ) (h : -c ≤ k ∧ k ≤ c) :
    0 ≤ k*⟪x,y⟫ + c/2*(⟪x,x⟫+⟪y,y⟫) := by
  have hp := mul_nonneg (show 0 ≤ c+k by linarith only [h.1]) (real_inner_self_nonneg (x := x+y))
  have hm := mul_nonneg (sub_nonneg.mpr h.2) (real_inner_self_nonneg (x := x-y))
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm x y] at hp hm
  linarith only [hp,hm]

variable {p t v d}

set_option maxHeartbeats 800000 in
/-- Two squares absorb the largest cross terms. The rest use the ordinary
two-vector Cauchy bound. -/
theorem coercive (h : d.Valid p t v) : error w / 8 ≤ d.residual p t v w := by
  obtain ⟨ht,ht'⟩ := h.ratio
  obtain ⟨hu,hu'⟩ := h.products
  have htμ := mul_le_mul ht hu (by norm_num) (by linarith only [ht] : 0 ≤ t)
  have htμ' := mul_le_mul ht' hu' (by linarith only [hu]) (by norm_num)
  have ht₂ := mul_le_mul ht ht (by norm_num) (by linarith only [ht] : 0 ≤ t)
  have ht₂' := mul_le_mul ht' ht' (by linarith only [ht]) (by norm_num)
  have h₁ := pair w.X w.Y (t*(1-d.μ)+3/2) (1/10)
    (by constructor <;> linarith only [htμ,htμ',ht,ht'])
  have h₂ := pair w.X w.H (t-3/10) (1/10) (by constructor <;> linarith only [ht,ht'])
  have h₃ := pair w.Y w.H (43/10-d.μ) 1 (by constructor <;> linarith only [hu,hu'])
  have h₄ := pair w.Y w.K (1-d.μ*t) (9/10) (by constructor <;> linarith only [htμ,htμ'])
  have h₅ := pair w.H w.K (-1/5) (1/5) (by norm_num)
  have h₆ := pair w.P w.B (-26/100) (3/10) (by norm_num)
  have h₇ := pair w.Z w.P (zp p t v + 1927/100) (3/10)
    (by constructor <;> linarith only [h.top.1,h.top.2])
  have h₈ := pair w.Z w.B (d.μ*(1-t*t)-40467/10000) (8/10) (by
    have hl := mul_le_mul hu (sub_le_sub_left ht₂' 1) (by norm_num) (by linarith only [hu])
    have hr := mul_le_mul hu' (sub_le_sub_left ht₂ 1) (by linarith only [ht₂']) (by norm_num)
    constructor <;> linarith only [hl,hr])
  have h₉ := pair w.Y w.Z (d.yz p t v) (1/2) (by simpa only [neg_div] using h.cross)
  have sx := real_inner_self_nonneg (x := w.X-w.Y+(1/5 : ℝ) • w.H+(2/3 : ℝ) • w.K)
  have sp := real_inner_self_nonneg (x := w.P-(205/1000 : ℝ) • w.Z-(21/100 : ℝ) • w.B)
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm w.X w.Y, real_inner_comm w.X w.H,
    real_inner_comm w.X w.K, real_inner_comm w.Y w.H, real_inner_comm w.Y w.K,
    real_inner_comm w.H w.K, real_inner_comm w.Z w.P, real_inner_comm w.Z w.B,
    real_inner_comm w.P w.B] at sx sp
  have hy := mul_le_mul_of_nonneg_right h.y_diag (real_inner_self_nonneg (x := w.Y))
  have hz := mul_le_mul_of_nonneg_right h.z_diag (real_inner_self_nonneg (x := w.Z))
  unfold residual error
  linarith only [sx,sp,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hy,hz,
    real_inner_self_nonneg (x := w.X), real_inner_self_nonneg (x := w.Y),
    real_inner_self_nonneg (x := w.Z), real_inner_self_nonneg (x := w.P),
    real_inner_self_nonneg (x := w.B), real_inner_self_nonneg (x := w.H),
    real_inner_self_nonneg (x := w.K)]

variable (p t v d)

def prices : ℝ :=
  d.a*(left w).A o p.Z v + d.b*(left w).B o w.Y p.Y v - d.e*(left w).C o w.Y p.Z p.Y v +
  d.f*(right t w).A o (t*p.Z) v + d.j*(right t w).B o w.Y p.Y v -
  d.g*(right t w).C o w.Y (t*p.Z) p.Y v +
  (left w).plane o p.Z p.Y v/4 + (right t w).plane o (t*p.Z) p.Y v +
  5*(left w).U o w.Y p.Z p.Y v + 3*(left w).V o w.Y p.Y v - 2*(left w).W o w.Y p.Z p.Y v +
  5*(right t w).U o w.Y (t*p.Z) p.Y v + 3*(right t w).V o w.Y p.Y v +
  3*⟪(left w).top p.Z v, (right t w).top (t*p.Z) v⟫ +
  ⟪(left w).bot w.Y p.Y v, (right t w).bot w.Y p.Y v⟫/4

private def firstVariation :=
  (2*p.X + p.K + t*(p.Y+p.H) - d.μ*t*p.Y)*⟪w.X,o⟫ +
  (t*p.X - d.μ*(2*p.Y+p.H+t*(p.X+p.K)))*⟪w.Y,o⟫ +
  (1-t*t)*(d.μ*p.B-p.P)*⟪w.Z,o⟫ -
  (1-t*t)*p.Z*⟪w.P,o⟫ + d.μ*(1-t*t)*p.Z*⟪w.B,o⟫ +
  (t*p.X-d.μ*p.Y)*⟪w.H,o⟫ + (p.X-d.μ*t*p.Y)*⟪w.K,o⟫

private def secondVariation :=
  ⟪w.X,w.X+w.K+t • (w.Y+w.H)⟫ - (1-t^2)*⟪w.Z,w.P⟫ -
  d.μ*(⟪w.Y,w.Y+w.H+t • (w.X+w.K)⟫ - (1-t^2)*⟪w.Z,w.B⟫)

variable {p t v d w o}

private theorem prices_nonneg (hd : d.Valid p t v) (h : Checks p t v w o) :
    0 ≤ d.prices p t v w o := by
  have L := h.first
  have R := h.second
  unfold prices
  linarith only [mul_nonneg (sub_nonneg.mpr hd.a_pos) L.upper,
    mul_nonneg (sub_nonneg.mpr hd.b_pos) L.lower, mul_nonneg hd.e_pos L.tilted,
    mul_nonneg (sub_nonneg.mpr hd.f_pos) R.upper, mul_nonneg (sub_nonneg.mpr hd.j_pos) R.lower,
    mul_nonneg hd.g_pos R.tilted, L.minor, R.minor, L.first, L.second, L.third,
    R.first, R.second, h.top, h.bot]

variable (w o)

set_option maxHeartbeats 900000 in
private theorem price_identity (hd : (d.total p t v).Balanced p t v) :
    d.firstVariation p t w o + d.secondVariation t w =
      d.prices p t v w o + d.residual p t v w := by
  obtain ⟨hx,hh,hk,hp,hb,hy,hz⟩ := hd
  simp only [total] at hx hh hk hp hb hy hz
  simp only [prices, residual, firstVariation, secondVariation, yy, yz, zz, zp,
    Face.A, Face.B, Face.C, Face.plane, Face.U, Face.V, Face.W, Face.top, Face.bot,
    Face.off, left, right, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm w.Y o, real_inner_comm w.Z o,
    real_inner_comm w.P o, real_inner_comm w.B o, real_inner_comm w.H o,
    real_inner_comm w.X w.Y, real_inner_comm w.Y w.Z, real_inner_comm w.Z w.P,
    real_inner_comm w.Z w.B, real_inner_comm w.Y w.B]
  linear_combination ⟪w.X,o⟫ * hx - ⟪w.H,o⟫ * hh - ⟪w.K,o⟫ * hk -
    ⟪w.P,o⟫ * hp + ⟪w.B,o⟫ * hb - ⟪w.Y,o⟫ * hy + ⟪w.Z,o⟫ * hz

private theorem variation (s : Moments E) (d : Dual) (p : Point ℝ) (t : ℝ) :
    s.g₁ t - p.g₁ t - d.μ * (s.g₂ t - p.g₂ t) =
    d.firstVariation p t (shift s p) s.one + d.secondVariation t (shift s p) := by
  simp only [Moments.g₁, Point.g₁, Moments.g₂, Point.g₂, firstVariation, secondVariation,
    shift, inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, s.unit, real_inner_comm s.X s.one,
    real_inner_comm s.Y s.one, real_inner_comm s.P s.one,
    real_inner_comm s.B s.one, real_inner_comm s.H s.one, real_inner_comm s.K s.one]
  ring

/-- The exact identity before applying the product tests. -/
theorem decompose (s : Moments E) (hd : (d.total p t v).Balanced p t v) :
    s.g₁ t - p.g₁ t - d.μ * (s.g₂ t - p.g₂ t) =
      d.prices p t v (shift s p) s.one + d.residual p t v (shift s p) := by
  rw [variation, price_identity _ _ hd]

variable {s : Moments E} {β : ℝ}

/-- Global support about any zero pair with valid multipliers. -/
theorem bound (hd : d.Valid p t v) (hp : p.ZeroBlocks β 1 t) (hi : v*β = 1) (hb : 0 < β)
    (h : s.Tests β 1 t)
    (hw : (withY s (s.L14 β 1)).PosSemidef) (hw' : (withY s (s.L23 β 1 t)).PosSemidef) :
    error (shift s p) / 8 ≤ s.g₁ t - p.g₁ t - d.μ * (s.g₂ t - p.g₂ t) := by
  rw [decompose s hd.balanced]
  exact (coercive _ hd).trans (le_add_of_nonneg_left
    (prices_nonneg hd (checks hp hi hb h hw hw')))

end Dual

end Survivors

open Survivors

/-- A single multiplier works for every normalized Gram realization, including
moments whose means are on the previously unexposed sides of the collision. -/
theorem support_at_collision (c : Root) :
    ∃ μ : ℝ, 527/100 ≤ μ ∧ μ ≤ 528/100 ∧ ∀ s : Moments E,
      s.Tests (4*c.W^2/15) 1 (c.w/c.z) →
      (withY s (s.L14 (4*c.W^2/15) 1)).PosSemidef →
      (withY s (s.L23 (4*c.W^2/15) 1 (c.w/c.z))).PosSemidef →
      error (shift s (collision c)) / 8 ≤ s.g₁ (c.w/c.z) - μ*s.g₂ (c.w/c.z) := by
  obtain ⟨d, hd⟩ := exists_dual c
  refine ⟨d.μ, hd.products.1, hd.products.2, ?_⟩
  intro s h hw hw'
  have := c.W_pos
  have hi : 15/(4*c.W^2)*(4*c.W^2/15) = 1 := by field_simp
  simpa only [(collision_products c).1, (collision_products c).2, sub_zero] using
    Dual.bound hd (collision_zero c) hi (by positivity) h hw hw'

variable {s : Moments E}

/-- At fixed collision parameters, the three pencil tensors and two Y tests
force the benchmark matrix. Both compatibility expectations can be one-sided. -/
theorem collision_rigidity (c : Root)
    (h : s.Tests (4*c.W^2/15) 1 (c.w/c.z))
    (hg : s.g₁ (c.w/c.z) ≤ 0) (hg' : 0 ≤ s.g₂ (c.w/c.z))
    (hw : (withY s (s.L14 (4*c.W^2/15) 1)).PosSemidef)
    (hw' : (withY s (s.L23 (4*c.W^2/15) 1 (c.w/c.z))).PosSemidef) :
    s.Evaluates (collision c) := by
  obtain ⟨μ,hμ,_,hs⟩ := support_at_collision (E := E) c
  have he := (hs s h hw hw').trans (sub_nonpos.mpr (hg.trans
    (mul_nonneg (by linarith only [hμ] : 0 ≤ μ) hg')))
  let w := shift s (collision c)
  change error w / 8 ≤ 0 at he
  unfold error at he
  have hz : w.Z = 0 := by
    apply real_inner_self_nonpos.mp
    linarith only [he, real_inner_self_nonneg (x := w.X), real_inner_self_nonneg (x := w.Y),
      real_inner_self_nonneg (x := w.P), real_inner_self_nonneg (x := w.B),
      real_inner_self_nonneg (x := w.H), real_inner_self_nonneg (x := w.K)]
  have heq : s.Z = (collision c).Z • s.one := sub_eq_zero.mp hz
  apply rigidity_at_collision_of_Z c h _ hg hg' hw hw'
  simp only [Moments.mean, heq, real_inner_smul_left, s.unit, mul_one, collision, le_refl]

/-- On the fixed transverse slice, no positive pivot below the collision
pivot is feasible, even for the five-test subsystem. -/
theorem collision_pivot (c : Root) {β : ℝ} (hb : 0 < β)
    (h : s.Tests β 1 (c.w/c.z))
    (hg : s.g₁ (c.w/c.z) ≤ 0) (hg' : 0 ≤ s.g₂ (c.w/c.z))
    (hw : (withY s (s.L14 β 1)).PosSemidef)
    (hw' : (withY s (s.L23 β 1 (c.w/c.z))).PosSemidef) : 4*c.W^2/15 ≤ β := by
  by_contra! hβ
  obtain ⟨hu,hl,hr⟩ := h.raise_pivot hb hβ.le hw hw'
  have he := (collision_rigidity c hu hg hg' hl hr).matrix
  let p := collision c
  have hz : s.mean s.Z = p.Z := by
    have := congrArg (fun S => S 3 0) he
    change ⟪s.Z,s.one⟫ = p.Z*1 at this
    exact this.trans (mul_one _)
  have hzz : ⟪s.Z,s.Z⟫ = p.Z^2 := by
    rw [sq]
    exact congrArg (fun S => S 3 3) he
  have h₁ := ((h.directions p).budgets).1
  rw [hz, hzz] at h₁
  have h₂ := (collision_zero c).budgets.1
  change (1+(c.w/c.z)^2)*p.Z^2 = (4*c.W^2/15)*(4*1*p.Z-2) at h₂
  have hZ : 0 < p.Z := mul_pos c.W_pos c.z_pos
  have hpos : 0 < 4*1*p.Z-2 :=
    pos_of_mul_pos_right ((by positivity : 0 < (1+(c.w/c.z)^2)*p.Z^2).trans_le h₁) hb.le
  exact (mul_lt_mul_of_pos_right hβ hpos).not_ge (h₂.symm.trans_le h₁)

/-- The full relaxation at ρ = 1 and t = t★ attains its minimum at the
benchmark, with a unique moment matrix at that price. -/
theorem full_minimum (c : Root) :
    (pointMass (collision c)).Full c.W (c.w/c.z) ∧
    ∀ (W : ℝ) (s : Moments E), s.Full W (c.w/c.z) →
      64*c.W^2 < 64*W^2 ∨ (W = c.W ∧ s.Evaluates (collision c)) := by
  refine ⟨full_attainment c, ?_⟩
  intro W s h
  obtain ⟨hl,hr⟩ := h.withY
  have hw := h.positive
  have he := collision_pivot c (by positivity : 0 < 4*W^2/15) h.pencils h.first.le h.second.ge hl hr
  rcases lt_or_eq_of_le he with hlt|heq
  · exact Or.inl (by linarith only [hlt])
  · have hW : W = c.W := by nlinarith only [heq,hw,c.W_pos]
    subst W
    exact Or.inr ⟨rfl, collision_rigidity c h.pencils h.first.le h.second.ge hl hr⟩

end
end Mhd.RankOneKypMomentRigidity
