import Mhd.Frontiers.RankOneKypMomentControls

/-! Rank-two controls for the mixed tensor and the two product signs. -/

namespace Mhd.RankOneKypMomentRigidity.Noise

open Matrix RankOneKypCollisionBase
open Mixture (Plane)
open scoped RealInnerProductSpace MatrixOrder Kronecker

noncomputable section

def pair (a b : ℝ) : Plane := !₂[a, b]

theorem dot (a b c d : ℝ) : ⟪pair a b, pair c d⟫ = a * c + b * d := by
  simp [pair, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two, mul_comm]

theorem add (a b c d : ℝ) : pair a b + pair c d = pair (a + c) (b + d) := by
  ext i; fin_cases i <;> rfl

theorem sub (a b c d : ℝ) : pair a b - pair c d = pair (a - c) (b - d) := by
  ext i; fin_cases i <;> rfl

theorem scale (a b c : ℝ) : c • pair a b = pair (c * a) (c * b) := by
  ext i; fin_cases i <;> rfl

theorem neg (a b : ℝ) : -pair a b = pair (-a) (-b) := by
  ext i; fin_cases i <;> rfl

/-- Independent of the mean direction, a single extra Gram coordinate. -/
def perturb (p : Point ℝ) (x u v : ℝ) : Moments Plane :=
  ⟨⟨pair p.X x, pair p.Y 0, pair p.Z 0, pair p.P u, pair p.B v,
    pair p.H 0, pair p.K 0⟩, pair 1 0, by rw [dot]; norm_num⟩

private def lift (M D : Pencil ℝ) : Pencil Plane := Matrix.of fun i j => pair (M i j) (D i j)

private def spike (u v : ℝ) : Pencil ℝ := diagonal ![4 * u, 4 * v, 0]

private theorem self {M D : Pencil ℝ} (hm : M.PosSemidef) (hd : D.PosSemidef) (e : ℝ) :
    (tensor (lift M (e • D)) (lift M (e • D))).PosSemidef := by
  have he : tensor (lift M (e • D)) (lift M (e • D)) = M ⊗ₖ M + (e^2) • (D ⊗ₖ D) := by
    ext i j
    simp only [tensor, lift, of_apply, dot, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      kroneckerMap_apply]
    ring
  rw [he]
  exact (hm.kronecker hm).add ((hd.kronecker hd).smul (sq_nonneg _))

variable {p : Point ℝ} {β t x u v : ℝ}

private theorem weighted {M : Pencil ℝ} (hm : M.PosSemidef) (hy : 0 ≤ p.Y) (D : Pencil ℝ) :
    (withY (perturb p x u v) (lift M D)).PosSemidef := by
  have he : withY (perturb p x u v) (lift M D) = p.Y • M := by
    ext i j
    simp only [withY, perturb, lift, of_apply, dot, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero]
  rw [he]
  exact hm.smul hy

private theorem left (p : Point ℝ) (x u v β : ℝ) :
    (perturb p x u v).L14 β 1 = lift (p.M14 β 1) ((-1 : ℝ) • spike u v) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Moments.L14, perturb, lift, Point.M14, block, spike, diagonal_apply,
        cons_val_two, sub, scale, neg]

private theorem right (p : Point ℝ) (x u v β t : ℝ) :
    (perturb p x u v).L23 β 1 t = lift (p.M23 β 1 t) ((1 : ℝ) • spike u v) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Moments.L23, perturb, lift, Point.M23, block, spike, diagonal_apply,
        cons_val_two, sub, scale, neg]

/-- These tests cannot see the sign of the correlated perturbations. -/
structure Separate (s : Moments Plane) (p : Point ℝ) (β t : ℝ) : Prop where
  means : ∀ j, s.S j 0 = p.vec j
  left : (tensor (s.L14 β 1) (s.L14 β 1)).PosSemidef
  right : (tensor (s.L23 β 1 t) (s.L23 β 1 t)).PosSemidef
  weighted14 : (withY s (s.L14 β 1)).PosSemidef
  weighted23 : (withY s (s.L23 β 1 t)).PosSemidef

theorem separate (hp : p.ZeroBlocks β 1 t) (hb : 0 < β) (hy : 0 ≤ p.Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : Separate (perturb p x u v) p β t := by
  have hl := left p x u v β
  have hr := right p x u v β t
  have hd : (spike u v).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [cons_val_two] <;> positivity
  obtain ⟨hl', hr'⟩ := hp.psd hb
  constructor
  · intro j
    fin_cases j
    · exact (perturb p x u v).normalized
    all_goals simp [Moments.S, perturb, Point.vec, gram, dot, cons_val_two, cons_val_three]
  · rw [hl]; exact self hl' hd _
  · rw [hr]; exact self hr' hd _
  · rw [hl]; exact weighted hl' hy _
  · rw [hr]; exact weighted hr' hy _

theorem products (p : Point ℝ) (t x u v : ℝ) :
    (perturb p x u v).g₁ t = p.g₁ t + x^2 ∧ (perturb p x u v).g₂ t = p.g₂ t := by
  simp only [Moments.g₁, Moments.g₂, perturb, Point.g₁, Point.g₂, add, scale, dot]
  constructor <;> ring

private theorem rank (s : Moments Plane) (j : Fin 8) {a d : ℝ} (hd : d ≠ 0)
    (h : s.S j j = a ^ 2 + d ^ 2) (hl : s.S j 0 = a) (hr : s.S 0 j = a) :
    s.S.rank = 2 := by
  apply Mixture.rank_two_of_minor s ![0, j]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
  change s.S 0 0 * s.S j j - s.S 0 j * s.S j 0 ≠ 0
  rw [s.normalized, h, hl, hr, one_mul, ← pow_two, add_sub_cancel_left]
  exact pow_ne_zero 2 hd

/-- Arbitrarily small P variance preserves all means, the two exact products,
both self tensors and both Y tests. The mixed tensor rejects every such lift. -/
theorem without_mixed (c : Root) {d : ℝ} (hd : 0 < d) :
    let p := collision c
    let s := perturb p 0 d 0
    let β := 4 * c.W ^ 2 / 15
    let t := c.w / c.z
    Separate s p β t ∧ s.g₁ t = 0 ∧ s.g₂ t = 0 ∧ s.S.rank = 2 ∧
      ¬(tensor (s.L14 β 1) (s.L23 β 1 t)).PosSemidef := by
  intro p s β t
  have hb : 0 < β := by unfold β; have := c.W_pos; positivity
  have hy : 0 ≤ p.Y := (neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)).le
  have hs : Separate s p β t := separate (collision_zero c) hb hy hd.le le_rfl
  obtain ⟨h₁, h₂⟩ := products p t 0 d 0
  have he : s.S 4 4 = p.P ^ 2 + d ^ 2 := by
    change ⟪pair p.P d, pair p.P d⟫ = _
    rw [dot, pow_two, pow_two]
  refine ⟨hs, ?_, h₂.trans (collision_products c).2, rank s 4 hd.ne' he (hs.means 4) ?_, ?_⟩
  · simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using h₁.trans
      (congrArg (· + (0 : ℝ)^2) (collision_products c).1)
  · change ⟪pair 1 0, pair p.P d⟫ = _
    rw [dot, one_mul, zero_mul, add_zero]
  · intro hm
    have ht : s.Tests β 1 t := ⟨hs.left, hm, hs.right⟩
    have hz : s.Z = p.Z • s.one := by
      change pair p.Z 0 = p.Z • pair 1 0
      rw [scale, mul_one, mul_zero]
    have hP := (ht.directions p).upper_diagonal (collision_zero c) hb zero_lt_one hz
    change ⟪s.P, s.P⟫ = _ at he
    rw [hP, real_inner_smul_left, real_inner_smul_right, s.unit] at he
    linarith only [he, sq_pos_of_pos hd]

private theorem vary_x (hp : p.ZeroBlocks β 1 t) (hb : 0 < β) (hy : 0 ≤ p.Y)
    {d : ℝ} (hd : 0 < d) :
    let s := perturb p d 0 0
    Separate s p β t ∧ s.Tests β 1 t ∧ s.S.rank = 2 := by
  intro s
  have hs : Separate s p β t := separate hp hb hy le_rfl le_rfl
  have he : s.S 1 1 = p.X ^ 2 + d ^ 2 := by
    change ⟪pair p.X d, pair p.X d⟫ = _
    rw [dot, pow_two, pow_two]
  refine ⟨hs, ⟨hs.left, ?_, hs.right⟩, rank s 1 hd.ne' he (hs.means 1) ?_⟩
  · obtain ⟨hl, hr⟩ := hp.psd hb
    have hm : tensor (s.L14 β 1) (s.L23 β 1 t) = p.M14 β 1 ⊗ₖ p.M23 β 1 t := by
      unfold s
      have hz : spike 0 0 = 0 := by simp [spike, show (![0, 0, 0] : Fin 3 → ℝ) = 0 by
        ext i; fin_cases i <;> rfl]
      rw [left, right, hz, smul_zero, smul_zero]
      ext i j
      simp only [tensor, lift, of_apply, dot, Matrix.zero_apply, zero_mul, add_zero, kroneckerMap_apply]
    rw [hm]
    exact hl.kronecker hr
  · change ⟪pair 1 0, pair p.X d⟫ = _
    rw [dot, one_mul, zero_mul, add_zero]

/-- The pencils do not involve X. Varying it alone defeats the reversed first
product inequality even with the full mixed tensor and the exact second product. -/
theorem without_first (c : Root) {d : ℝ} (hd : 0 < d) :
    let p := collision c
    let s := perturb p d 0 0
    let β := 4 * c.W ^ 2 / 15
    let t := c.w / c.z
    Separate s p β t ∧ s.Tests β 1 t ∧ s.g₁ t = d ^ 2 ∧ s.g₂ t = 0 ∧ s.S.rank = 2 := by
  intro p s β t
  have hb : 0 < β := by unfold β; have := c.W_pos; positivity
  have hy : 0 ≤ p.Y := (neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)).le
  obtain ⟨hs, ht, hr⟩ := vary_x (collision_zero c) hb hy hd
  obtain ⟨h₁, h₂⟩ := products p t d 0 0
  refine ⟨hs, ht, ?_, h₂.trans (collision_products c).2, hr⟩
  rw [show s.g₁ t = p.g₁ t + d ^ 2 from h₁, show p.g₁ t = 0 from (collision_products c).1,
    zero_add]

/-- Reduce the X mean and restore the first product with precisely the lost
second moment. The second product detects every positive displacement. -/
theorem without_second (c : Root) {d : ℝ} (hd : 0 < d) (hu : d < (collision c).X) :
    let p := collision c
    let t := c.w / c.z
    let β := 4 * c.W ^ 2 / 15
    ∃ s : Moments Plane, Separate s {p with X := p.X - d} β t ∧ s.Tests β 1 t ∧
      s.g₁ t = 0 ∧ s.g₂ t = -(p.Y * t * d) ∧ s.g₂ t < 0 ∧ s.S.rank = 2 := by
  intro p t β
  let q := {p with X := p.X - d}
  let m := p.X + p.K + t * (p.Y + p.H)
  have hx : 0 < p.X := hd.trans hu
  have hy : 0 < p.Y := neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)
  have hb : 0 < β := by unfold β; have := c.W_pos; positivity
  have ht : 0 < t := div_pos c.w_pos c.z_pos
  have ht' : t < 1 := (div_lt_one c.z_pos).mpr (by linarith only [c.w_bounds.2, c.z_bounds.1])
  have h₁ : p.g₁ t = 0 := (collision_products c).1
  have h₂ : p.g₂ t = 0 := (collision_products c).2
  have hm : 0 < m := by
    have hp : 0 < p.P := mul_pos c.A_pos c.x_pos
    have hz : 0 < p.Z := mul_pos c.W_pos c.z_pos
    have ht₂ : 0 < 1 - t ^ 2 := by linarith only [mul_lt_mul_of_pos_left ht' ht, ht']
    exact pos_of_mul_pos_right (show 0 < p.X * m from
      (sub_eq_zero.mp h₁).trans_gt (mul_pos (mul_pos ht₂ hz) hp)) hx.le
  let e := Real.sqrt (d * (p.X - d + m))
  have hn := mul_pos hd (add_pos (show 0 < p.X - d from sub_pos.mpr hu) hm)
  have he : 0 < e := Real.sqrt_pos.mpr hn
  have hq : q.ZeroBlocks β 1 t := by
    have hp := collision_zero c
    exact ⟨hp.top14, hp.bot14, hp.off14, hp.top23, hp.bot23, hp.off23⟩
  obtain ⟨hs, hl, hr⟩ := vary_x hq hb hy.le he
  have heq : (perturb q e 0 0).g₂ t = -(p.Y * t * d) := by
    rw [(products q t e 0 0).2]
    unfold Point.g₂ at h₂ ⊢
    dsimp only [q]
    linarith only [h₂]
  refine ⟨perturb q e 0 0, hs, hl, ?_, heq,
    heq.trans_lt (neg_neg_of_pos (mul_pos (mul_pos hy ht) hd)), hr⟩
  rw [(products q t e 0 0).1, show e ^ 2 = d * (p.X - d + m) from Real.sq_sqrt hn.le]
  unfold Point.g₁ at h₁ ⊢
  dsimp only [q, m]
  linarith only [h₁]

end
end Mhd.RankOneKypMomentRigidity.Noise
