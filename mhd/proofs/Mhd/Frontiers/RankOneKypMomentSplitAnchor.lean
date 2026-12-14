import Mhd.Frontiers.RankOneKypMomentSplitDual
import Mhd.Frontiers.RankOneKypMomentSurvivors

/-! At the benchmark the repaired residual is exactly the fixed-ratio quadratic. -/

namespace Mhd.RankOneKypMomentRigidity

open RankOneKypCollisionBase Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {β v : ℝ}

namespace Survivors.Face

variable (f : Face E) (o y : E) (x Y : ℝ)

private theorem schur_eq (hi : v * β = 1) :
    Split.schur (f.pencil o y x Y β v) β =
      ⟨f.A o x v, f.C o y x Y v, f.B o y Y v⟩ := by
  have hb : β ≠ 0 := right_ne_zero_of_mul_eq_one hi
  have hv : v = β⁻¹ := eq_inv_of_mul_eq_one_left hi
  rw [hv]
  simp only [Split.schur, Split.Sym.mk.injEq, pencil, block, of_apply, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, A, B, C, top, off, bot,
    inner_sub_left, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm f.u o, real_inner_comm y o]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem plane_eq (β v : ℝ) :
    Split.plane (f.pencil o y x Y β v) = f.plane o x Y v := by
  simp only [Split.plane, plane, pencil, block, of_apply, cons_val_zero, cons_val_one,
    inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm f.b o, real_inner_comm f.e o]
  ring

private theorem top_eq (hi : v * β = 1) :
    compress (f.pencil o y x Y β v) 0 1 (v * x) = f.top x v := by
  change ((1 : ℝ) ^ 2) • ((v*x^2) • o + f.a) - (1 * (v*x)) •
    (x • o + f.u + (x • o + f.u)) + ((v*x) ^ 2) • β • o = _
  rw [smul_smul ((v*x) ^ 2), show (v*x) ^ 2 * β = v*x^2 by linear_combination v*x^2 * hi]
  unfold top
  module

private theorem bot_eq (hi : v * β = 1) :
    compress (f.pencil o y x Y β v) 1 1 (-(v * Y)) = f.bot y Y v := by
  change ((1 : ℝ) ^ 2) • ((v*Y^2) • o + f.b) - (1 * -(v*Y)) •
    (-(Y • o + y) + -(Y • o + y)) + ((-(v*Y)) ^ 2) • β • o = _
  rw [smul_smul ((-(v*Y)) ^ 2), show (-(v*Y)) ^ 2 * β = v*Y^2 by linear_combination v*Y^2 * hi]
  unfold bot
  module

private theorem y_eq {s : Moments E} (hi : v * β = 1) (hs : s.Y = Y • o + y) :
    Split.compressedY s (f.pencil o y x Y β v) (v*x) (-(v*Y)) =
      ⟨f.U o y x Y v, f.W o y x Y v, f.V o y Y v⟩ := by
  unfold Split.compressedY
  rw [hs, f.top_eq o y x Y hi, f.bot_eq o y x Y hi]
  congr 2
  change (-v*x*Y) • o + f.e - (-(v*Y)) • (x • o + f.u) -
    (v*x) • (-(Y • o + y)) + (v*x * -(v*Y)) • β • o = f.off y x Y v
  rw [smul_smul (v*x * -(v*Y)), show v*x * -(v*Y) * β = -v*x*Y by
    linear_combination -v*x*Y * hi]
  unfold off
  module

end Survivors.Face

namespace Moments

variable (s : Moments E) {p : Point ℝ} {t : ℝ} {d : Dual}

/-- Coincident endpoints recover the full prices, including both off-diagonals. -/
theorem psi_at_seed (d : Dual) (hp : p.ZeroBlocks β 1 t) (hi : v * β = 1) :
    s.psi ⟨d, p, t, v⟩ β 1 t = d.prices p t v (shift s p) s.one := by
  have hy : s.Y = p.Y • s.one + (shift s p).Y := by simp [shift]
  simp only [psi, splitSchur, splitY, splitMixed, SplitSeed.x₁, SplitSeed.x₂, SplitSeed.y,
    left_eq (s := s) hp hi, right_eq (s := s) hp hi, Face.schur_eq _ _ _ _ _ hi,
    Face.plane_eq, Face.y_eq _ _ _ _ _ hi hy, Face.top_eq _ _ _ _ _ hi, Face.bot_eq _ _ _ _ _ hi,
    SplitSeed.lower14, SplitSeed.lower23, Split.Sym.pair, Split.Q₁l, Split.Q₂l, Dual.prices]
  ring

/-- The equality holds for every normalized Gram realization, before any tests. -/
theorem residual_at_seed (hd : d.Valid p t v) (hp : p.ZeroBlocks β 1 t)
    (hi : v * β = 1) (hg : p.g₁ t = 0 ∧ p.g₂ t = 0) :
    s.residual ⟨d, p, t, v⟩ β 1 t = d.residual p t v (shift s p) := by
  have h := Dual.decompose s hd.balanced
  rw [hg.1, hg.2] at h
  simp only [residual, SplitSeed.α₁, SplitSeed.α₂, s.psi_at_seed d hp hi]
  linarith only [h]

/-- The retained error coefficient at the benchmark is exactly 1/8. -/
theorem anchor_lower (c : Root) :
    error (shift s (collision c)) / 8 ≤
      s.residual (SplitSeed.anchor c) (4 * c.W ^ 2 / 15) 1 (c.w / c.z) := by
  have := c.W_pos
  have hi : 15 / (4 * c.W ^ 2) * (4 * c.W ^ 2 / 15) = 1 := by field_simp
  unfold SplitSeed.anchor
  rw [s.residual_at_seed (seed_valid c).1 (collision_zero c) hi (collision_products c)]
  exact Dual.coercive _ (seed_valid c).1

end Moments

end
end Mhd.RankOneKypMomentRigidity
