import Mhd.Frontiers.RankOneKypMomentPencils

/-! Exact rank-two controls for the conditional moment rigidity results. -/

namespace Mhd.RankOneKypMomentRigidity

open Matrix RankOneKypCollisionBase
open scoped RealInnerProductSpace MatrixOrder Kronecker

noncomputable section

variable {p : Point ℝ} {β r t : ℝ}

namespace Mixture

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pair (a b : ℝ) : Plane := !₂[5 / 13 * a, 12 / 13 * b]

private theorem pair_inner (a b c d : ℝ) :
    ⟪pair a b, pair c d⟫ = 25 / 169 * (a * c) + 144 / 169 * (b * d) := by
  simp [pair, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
  ring

private theorem pair_sub (a b c d : ℝ) : pair a b - pair c d = pair (a - c) (b - d) := by
  ext i
  fin_cases i <;> simp [pair] <;> ring

private theorem pair_smul (a b c : ℝ) : c • pair a b = pair (c * a) (c * b) := by
  ext i
  fin_cases i <;> simp [pair] <;> ring

private theorem pair_neg (a b : ℝ) : -pair a b = pair (-a) (-b) := by
  simpa using pair_smul a b (-1)

/-- Masses 25/169 and 144/169. The two coordinates are weighted by their square roots. -/
def mix (p q : Point ℝ) : Moments Plane :=
  ⟨⟨pair p.X q.X, pair p.Y q.Y, pair p.Z q.Z, pair p.P q.P, pair p.B q.B,
    pair p.H q.H, pair p.K q.K⟩, pair 1 1, by rw [pair_inner]; norm_num⟩

private def combine (A B : Pencil ℝ) : Pencil Plane := Matrix.of fun i j => pair (A i j) (B i j)

private theorem combine_psd {A B C D : Pencil ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef) :
    (tensor (combine A B) (combine C D)).PosSemidef := by
  have he : tensor (combine A B) (combine C D) =
      (25 / 169 : ℝ) • (A ⊗ₖ C) + (144 / 169 : ℝ) • (B ⊗ₖ D) := by
    ext i j
    exact pair_inner _ _ _ _
  rw [he]
  exact ((ha.kronecker hc).smul (by norm_num)).add ((hb.kronecker hd).smul (by norm_num))

variable {q : Point ℝ}

theorem tests (hp : p.ZeroBlocks β r t) (hq : q.ZeroBlocks β r t) (hb : 0 < β) :
    (mix p q).Tests β r t := by
  have hl : (mix p q).L14 β r = combine (p.M14 β r) (q.M14 β r) := by
    simp only [Moments.L14, mix, pair_sub, pair_smul, pair_neg, mul_one]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  have hr : (mix p q).L23 β r t = combine (p.M23 β r t) (q.M23 β r t) := by
    simp only [Moments.L23, mix, pair_sub, pair_smul, pair_neg, mul_one]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨ha, hc⟩ := hp.psd hb
  obtain ⟨hd, he⟩ := hq.psd hb
  constructor
  · rw [hl]
    exact combine_psd ha hd ha hd
  · rw [hl, hr]
    exact combine_psd ha hd hc he
  · rw [hr]
    exact combine_psd hc he hc he

theorem products (p q : Point ℝ) (t : ℝ) :
    (mix p q).g₁ t = 25 / 169 * p.g₁ t + 144 / 169 * q.g₁ t ∧
    (mix p q).g₂ t = 25 / 169 * p.g₂ t + 144 / 169 * q.g₂ t := by
  simp only [Moments.g₁, Moments.g₂, mix, Point.g₁, Point.g₂, inner_add_right,
    real_inner_smul_right, pair_inner]
  constructor <;> ring

theorem rank_two_of_minor (s : Moments Plane) (f : Fin 2 → Fin 8)
    (hd' : IsUnit (s.S.submatrix f f)) : s.S.rank = 2 := by
  let v := ![s.one, s.X, s.Y, s.Z, s.P, s.B, s.H, s.K]
  let A : Matrix (Fin 2) (Fin 8) ℝ := Matrix.of fun i j => v j i
  have he : s.S = Aᴴ * A := by
    ext i j
    change ⟪v i, v j⟫ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, mul_apply]
    simp [dotProduct, A, mul_comm]
  have hu : s.S.rank ≤ 2 :=
    he ▸ (rank_mul_le_left Aᴴ A).trans (rank_le_width _)
  have hl := s.S.rank_submatrix_le f f
  rw [rank_of_isUnit _ hd', Fintype.card_fin] at hl
  exact le_antisymm hu hl

theorem rank_two (h : p.X ≠ q.X) : (mix p q).S.rank = 2 := by
  let s := mix p q
  let f : Fin 2 → Fin 8 := ![0, 1]
  have hd : (s.S.submatrix f f).det = (3600 / 28561) * (p.X - q.X) ^ 2 := by
    rw [det_fin_two]
    change ⟪pair 1 1, pair 1 1⟫ * ⟪pair p.X q.X, pair p.X q.X⟫ -
      ⟪pair 1 1, pair p.X q.X⟫ * ⟪pair p.X q.X, pair 1 1⟫ = _
    simp only [pair_inner]
    ring
  have hd' : IsUnit (s.S.submatrix f f) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hd]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr h))
  exact rank_two_of_minor s f hd'

/-- Flipping X, Y, H and K simultaneously preserves both products and both
zero blocks. It reverses the signs selected by the positive branch. -/
def reflect (p : Point ℝ) : Point ℝ := { p with X := -p.X, Y := -p.Y, H := -p.H, K := -p.K }

private theorem reflection (h : p.ZeroBlocks β r t) : (reflect p).ZeroBlocks β r t := by
  constructor <;> simp only [reflect] <;>
    linarith only [h.top14, h.bot14, h.off14, h.top23, h.bot23, h.off23]

private theorem reflected_products (p : Point ℝ) (t : ℝ) :
    (mix (reflect p) p).g₁ t = p.g₁ t ∧ (mix (reflect p) p).g₂ t = p.g₂ t := by
  rw [(products _ _ t).1, (products _ _ t).2]
  simp only [Point.g₁, Point.g₂, reflect]
  constructor <;> ring

private theorem rejected (hp : p.ZeroBlocks β r t) (hy : 0 < p.Y) :
    ¬(withY (mix (reflect p) p) ((mix (reflect p) p).L14 β r)).PosSemidef := by
  intro h
  have ht := (h.submatrix ![1, 2]).det_nonneg
  rw [det_fin_two] at ht
  let s := mix (reflect p) p
  change 0 ≤ ⟪s.Y, (7 / 5 : ℝ) • s.one - (4 * r) • s.B⟫ * ⟪s.Y, β • s.one⟫ -
    ⟪s.Y, -s.Y⟫ * ⟪s.Y, -s.Y⟫ at ht
  simp only [s, mix, reflect, inner_sub_right, real_inner_smul_right, inner_neg_right, pair_inner] at ht
  linarith only [ht, congrArg (fun x => p.Y ^ 2 * x) hp.bot14, pow_pos hy 4]

/-- At the actual collision, even E[Z] = Z* and E[Y²] = Y*² leave a rank-two
solution to the three tensor tests and both compatibility equalities.
The Y times L14 test explicitly rejects it, so this is no gap for full R. -/
theorem collision_rank_two (c : Root) :
    ∃ s : Moments Plane, s.Tests (4 * c.W ^ 2 / 15) 1 (c.w / c.z) ∧
      s.g₁ (c.w / c.z) = 0 ∧ s.g₂ (c.w / c.z) = 0 ∧
      s.mean s.Z = (collision c).Z ∧ ⟪s.Y, s.Y⟫ = (collision c).Y ^ 2 ∧
      s.mean s.Y = 119 / 169 * (collision c).Y ∧ s.S.rank = 2 ∧
      ¬(withY s (s.L14 (4 * c.W ^ 2 / 15) 1)).PosSemidef := by
  let p := collision c
  have hw := c.W_pos
  have hx : 0 < p.X := mul_pos hw c.x_pos
  have hy : 0 < p.Y := neg_pos.mpr (mul_neg_of_pos_of_neg hw c.y_neg)
  have hh := collision_zero c
  obtain ⟨h₁, h₂⟩ := reflected_products p (c.w / c.z)
  obtain ⟨hg, hg'⟩ := collision_products c
  refine ⟨mix (reflect p) p, tests (reflection hh) hh (by positivity), h₁.trans hg,
    h₂.trans hg', ?_, ?_, ?_, rank_two (show -p.X ≠ p.X by linarith), rejected hh hy⟩ <;>
    simp only [Moments.mean, mix, reflect, p, pair_inner] <;> ring

/-- Exact equality point of the zero-ratio diagnostic. Here β = 49/48
corresponds to q = 245/64 and hence C = 245 at ρ = 1. -/
def zeroRatio : Point ℝ :=
  let y := Real.sqrt (343 / 1440)
  ⟨Real.sqrt (7 / 48), y, 7 / 12, 1 / 4, 7 / 24, -(2 / 7) * y, 0⟩

theorem zeroRatio_spec :
    zeroRatio.ZeroBlocks (49 / 48) 1 0 ∧ zeroRatio.g₁ 0 = 0 ∧ zeroRatio.g₂ 0 = 0 := by
  have hx := Real.sq_sqrt (show (0 : ℝ) ≤ 7 / 48 by norm_num)
  have hy := Real.sq_sqrt (show (0 : ℝ) ≤ 343 / 1440 by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [zeroRatio, Point.g₁, Point.g₂] <;> linarith only [hx, hy]

/-- When t = 0 the three tests and both products allow X variance even
with every other coordinate deterministic. The diagnostic is above C = 231. -/
theorem zero_ratio_rank_two :
    ∃ s : Moments Plane, s.Tests (49 / 48) 1 0 ∧ s.g₁ 0 = 0 ∧ s.g₂ 0 = 0 ∧
      s.mean s.Z = zeroRatio.Z ∧ s.mean s.Y = zeroRatio.Y ∧
      s.mean s.X = 119 / 169 * zeroRatio.X ∧ s.S.rank = 2 := by
  let p := { zeroRatio with X := -zeroRatio.X }
  obtain ⟨hp, h₁, h₂⟩ := zeroRatio_spec
  have hq : p.ZeroBlocks (49 / 48) 1 0 := by
    exact ⟨hp.top14, hp.bot14, hp.off14, hp.top23, hp.bot23, hp.off23⟩
  have hx : 0 < zeroRatio.X := by simp only [zeroRatio]; positivity
  have h₁' : p.g₁ 0 = zeroRatio.g₁ 0 := by simp only [Point.g₁, p, zeroRatio]; ring
  have h₂' : p.g₂ 0 = zeroRatio.g₂ 0 := by simp only [Point.g₂, p]; ring
  refine ⟨mix p zeroRatio, tests hq hp (by norm_num), ?_, ?_, ?_, ?_, ?_,
    rank_two (show -zeroRatio.X ≠ zeroRatio.X by linarith)⟩
  · rw [(products _ _ _).1, h₁', h₁]
    ring
  · rw [(products _ _ _).2, h₂', h₂]
    ring
  all_goals simp only [Moments.mean, mix, p, pair_inner]; ring

end Mixture

end
end Mhd.RankOneKypMomentRigidity
