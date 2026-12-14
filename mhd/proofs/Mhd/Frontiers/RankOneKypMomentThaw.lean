import Mhd.Frontiers.RankOneKypMomentSplitPrice
import Mhd.Frontiers.RankOneKypMomentSplitSlope

/-! Quantitative transverse transport with moving compression directions. -/

namespace Mhd.RankOneKypMomentRigidity.Moments

open RankOneKypCollisionBase Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Thaw

/-- The moving part of the second top compression is t² times this vector. -/
private def move (β x : ℝ) (u : Point E) (o : E) :=
  (x^2 * β) • o - (2*x) • u.Z

private def leftTop (β x : ℝ) (u : Point E) (o : E) :=
  (4 : ℝ) • (u.Z - u.P) - o + move β x u o

private def lin (d : Dual) (β : ℝ) (u v : Point E) :=
  ⟪u.X, v.Y + v.H⟫ - d.μ * ⟪u.Y, v.X + v.K⟫ + (d.g / β) * ⟪u.Z, v.Y⟫

private def quad (d : Dual) (β x : ℝ) (u v : Point E) (o e : E) :=
  ⟪u.Z, v.P⟫ - d.μ * ⟪u.Z, v.B⟫ + (d.f / β) * ⟪u.Z, v.Z⟫ -
  5 * ⟪u.Y, move β x v e⟫ - 3 * ⟪leftTop β x u o, move β x v e⟫

private def slope (d : Dual) (β x k : ℝ) (u v : Point E) (o e : E) :=
  lin d β u v + k * quad d β x u v o e

set_option maxHeartbeats 600000 in
/-- Centering at t removes the affine corrections. Only the two
compatibility products, the right Schur block and the top compression move. -/
private theorem expansion (s : Moments E) (w : SplitSeed) (β t : ℝ) :
    s.residual {w with t₀ := t} β 1 t - s.residual w β 1 w.t₀ =
      (t-w.t₀) * slope w.d β w.x₁ (t+w.t₀) s.toPoint s.toPoint s.one s.one := by
  simp only [residual, psi, splitSchur, splitY, splitMixed, g₁, g₂, Split.Sym.pair,
    Split.schur, Split.compressedY, Split.plane, SplitSeed.α₁, SplitSeed.α₂,
    SplitSeed.lower14, SplitSeed.lower23, SplitSeed.x₁, SplitSeed.x₂, SplitSeed.y, Split.Q₂l,
    slope, lin, quad, leftTop, move, compress, L14, L23, block, of_apply,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, sub_self, mul_zero, zero_mul,
    one_pow, one_mul, mul_one, add_zero, sub_zero]
  ring

private def base (p : Point ℝ) (o : E) : Point E :=
  ⟨p.X • o, p.Y • o, p.Z • o, p.P • o, p.B • o, p.H • o, p.K • o⟩

private theorem expand_shift (s : Moments E) (p : Point ℝ) (d : Dual) (β x k r : ℝ) :
    let a := base p s.one
    let e := shift s p
    slope d β x k s.toPoint s.toPoint s.one s.one =
      slope d β x k e e 0 0 + slope d β x k a e s.one 0 + slope d β x k e a 0 s.one +
        slope d β x r a a s.one s.one + (k-r) * quad d β x a a s.one s.one := by
  simp only [slope, lin, quad, leftTop, move, base, shift, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_zero_left, inner_zero_right]
  ring

private theorem stationary (s : Moments E) (c : Root) :
    let w := SplitSeed.anchor c
    let a := base (collision c) s.one
    slope w.d (4*c.W^2/15) w.x₁ (2*w.t₀) a a s.one s.one = 0 := by
  let β := 4*c.W^2/15
  let w := SplitSeed.anchor c
  let p := collision c
  let a := base p s.one
  have := c.W_pos
  have := c.z_pos
  have h₀ : Split.slope p w.t₀ w.v w.d = 0 :=
    Split.slope_zero (seed_valid c).1 (by simp only [w, SplitSeed.anchor]; field_simp)
      (by simp only [w, SplitSeed.anchor]; field_simp)
  have hi : w.v * β = 1 := by simp only [w, SplitSeed.anchor, β]; field_simp
  have hx : w.x₁ = w.v * p.Z := rfl
  have hm : move β w.x₁ a s.one = (-(w.v*p.Z^2)) • s.one := by
    simp only [move, a, base, smul_smul, ← sub_smul, hx]
    congr 1
    linear_combination w.v*p.Z^2 * hi
  have ht : leftTop β w.x₁ a s.one = 0 := by
    have hb : β * (4 * 1 * (p.Z-p.P)-1) = p.Z^2 := (collision_zero c).top14
    have he : 4 * (p.Z-p.P)-1-w.v*p.Z^2 = 0 := by
      linear_combination w.v * hb - (4*(p.Z-p.P)-1) * hi
    rw [leftTop, hm]
    change (4:ℝ) • (p.Z • s.one - p.P • s.one) - s.one + _ = _
    calc
      _ = (4*(p.Z-p.P)-1-w.v*p.Z^2) • s.one := by module
      _ = 0 := by rw [he, zero_smul]
  change slope w.d β w.x₁ (2*w.t₀) a a s.one s.one = 0
  rw [slope, lin, quad, ht, hm]
  simp only [inner_zero_left, a, base, real_inner_smul_left,
    real_inner_smul_right, inner_add_right, s.unit, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left hi]
  unfold Split.slope at h₀
  linarith only [h₀]

/-- A common radius for the constant and all seven chart coordinates. -/
private structure Rows (u : Point E) (o : E) (a : ℝ) : Prop where
  one : ‖o‖ ≤ a
  X : ‖u.X‖ ≤ a
  Y : ‖u.Y‖ ≤ a
  Z : ‖u.Z‖ ≤ a
  P : ‖u.P‖ ≤ a
  B : ‖u.B‖ ≤ a
  H : ‖u.H‖ ≤ a
  K : ‖u.K‖ ≤ a

private theorem base_rows (s : Moments E) (c : Root) : Rows (base (collision c) s.one) s.one 1 := by
  have ho : ‖s.one‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← real_inner_self_eq_norm_sq, s.unit, one_pow]
  have h (a : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) : ‖a • s.one‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_one₀ (abs_le.mpr ha) (norm_nonneg _) ho
  have hW : c.W ≤ 2 := by linarith only [c.W_bounds.2]
  have hA : c.A ≤ 2 := by linarith only [c.A_bounds.2]
  have hB : c.B ≤ 2 := by linarith only [c.B_bounds.2]
  have hx : c.x ≤ 1/4 := by linarith only [c.x_bounds.2]
  have hy : -c.y ≤ 1/4 := by linarith only [c.y_bounds.1]
  have hz : c.z ≤ 1/2 := by linarith only [c.z_bounds.2]
  have hw : c.w ≤ 1/4 := by linarith only [c.w_bounds.2]
  have hb {a b t : ℝ} (ha : 0 < a) (ha' : a ≤ 2) (ht : 0 < b) (ht' : b ≤ t) :
      0 ≤ a*b ∧ a*b ≤ 2*t :=
    ⟨mul_nonneg ha.le ht.le, mul_le_mul ha' ht' ht.le (by norm_num)⟩
  have h₁ := hb c.W_pos hW c.x_pos hx
  have h₂ := hb c.W_pos hW (neg_pos.mpr c.y_neg) hy
  have h₃ := hb c.W_pos hW c.z_pos hz
  have h₄ := hb c.A_pos hA c.x_pos hx
  have h₅ := hb c.B_pos hB (neg_pos.mpr c.y_neg) hy
  have h₆ := hb c.B_pos hB c.z_pos hz
  have h₇ := hb c.A_pos hA c.w_pos hw
  have h₈ := hb c.A_pos hA c.z_pos hz
  have h₉ := hb c.B_pos hB c.w_pos hw
  refine ⟨ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [base, collision] <;> apply h <;> constructor <;>
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

private theorem radius (s : Moments E) (p : Point ℝ) :
    ∃ r : ℝ, Rows (shift s p) 0 r ∧ r^2 = error (shift s p) := by
  let u := shift s p
  have he : 0 ≤ error u := by
    unfold error
    repeat' first | apply add_nonneg | exact real_inner_self_nonneg
  let r := Real.sqrt (error u)
  have hr : r^2 = error u := Real.sq_sqrt he
  have hp : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨r, ?_, hr⟩
  change Rows u 0 r
  refine ⟨by simpa only [norm_zero] using hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply le_of_sq_le_sq _ hp <;> rw [hr, ← real_inner_self_eq_norm_sq] <;> unfold error <;>
    linarith only [real_inner_self_nonneg (x := u.X), real_inner_self_nonneg (x := u.Y),
      real_inner_self_nonneg (x := u.Z), real_inner_self_nonneg (x := u.P),
      real_inner_self_nonneg (x := u.B), real_inner_self_nonneg (x := u.H),
      real_inner_self_nonneg (x := u.K)]

variable {d : Dual} {a b β x k : ℝ} {u v : Point E} {o e : E}

private structure Bounds (d : Dual) (β x : ℝ) : Prop where
  pivot : 0 ≤ β ∧ β ≤ 1
  direction : |x| ≤ 1
  mu : |d.μ| ≤ 6
  f : |d.f / β| ≤ 4
  g : |d.g / β| ≤ 2

private theorem bounds (c : Root) :
    Bounds (SplitSeed.anchor c).d (4*c.W^2/15) (SplitSeed.anchor c).x₁ := by
  have hw := c.W_pos
  have hβ : 1/2 ≤ 4*c.W^2/15 := by nlinarith only [c.W_bounds.1]
  have hp : 0 < 4*c.W^2/15 := by positivity
  have hd : (SplitSeed.anchor c).d.Enclosed := (seed_valid c).2
  have hμ : (SplitSeed.anchor c).d.μ ≤ 528/100 := (seed_valid c).1.products.2
  refine ⟨⟨hp.le, ?_⟩, ?_, ?_, ?_, ?_⟩
  · nlinarith only [c.W_bounds.2,hw]
  · have hx : (SplitSeed.anchor c).x₁ = 15*c.z/(4*c.W) := by
      simp only [SplitSeed.anchor, SplitSeed.x₁, collision]
      field_simp
    have hz := c.z_pos
    rw [hx, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith only [c.z_bounds.2, c.W_bounds.1]
  · exact abs_le.mpr ⟨by linarith only [hd.μ], by linarith only [hμ]⟩
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    constructor <;> linarith only [hd.f,hd.f_hi,hβ]
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    constructor <;> linarith only [hd.g,hβ]

private theorem move_bound (h : Bounds d β x) (hu : Rows u o a) :
    ‖move β x u o‖ ≤ 3*a := by
  have hx : x^2 ≤ 1 := by simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) h.direction (n := 2)
  have hx' : |x^2 * β| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) h.pivot.1)]
    exact mul_le_one₀ hx h.pivot.1 h.pivot.2
  have hx'' : |2*x| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h.direction]
  unfold move
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith only [mul_le_mul hx' hu.one (norm_nonneg _) zero_le_one,
    mul_le_mul hx'' hu.Z (norm_nonneg _) (by norm_num)]

private theorem top_bound (h : Bounds d β x) (hu : Rows u o a) :
    ‖leftTop β x u o‖ ≤ 12*a := by
  have h₁ := (norm_sub_le _ _).trans (add_le_add hu.Z hu.P)
  have h₂ := norm_sub_le ((4:ℝ) • (u.Z-u.P)) o
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<4)] at h₂
  unfold leftTop
  exact (norm_add_le _ _).trans (by linarith only [h₁,h₂,hu.one,move_bound h hu])

private theorem pair_bound {U V : E} (h : ‖U‖ ≤ a) (k : ‖V‖ ≤ b) :
    |⟪U,V⟫| ≤ a*b :=
  (abs_real_inner_le_norm U V).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

private theorem scaled {x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem lin_bound (h : Bounds d β x) (hu : Rows u o a) (hv : Rows v e b) :
    |lin d β u v| ≤ 16*a*b := by
  have h₁ := pair_bound hu.X ((norm_add_le _ _).trans (add_le_add hv.Y hv.H))
  have h₂ := scaled h.mu (pair_bound hu.Y ((norm_add_le _ _).trans (add_le_add hv.X hv.K)))
  have h₃ := scaled h.g (pair_bound hu.Z hv.Y)
  unfold lin
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by ring)

private theorem quad_bound (h : Bounds d β x) (hu : Rows u o a) (hv : Rows v e b) :
    |quad d β x u v o e| ≤ 134*a*b := by
  have h₁ := pair_bound hu.Z hv.P
  have h₂ := scaled h.mu (pair_bound hu.Z hv.B)
  have h₃ := scaled h.f (pair_bound hu.Z hv.Z)
  have h₄ := scaled (show |(5:ℝ)| ≤ 5 by norm_num) (pair_bound hu.Y (move_bound h hv))
  have h₅ := scaled (show |(3:ℝ)| ≤ 3 by norm_num)
    (pair_bound (top_bound h hu) (move_bound h hv))
  unfold quad
  have h₆ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  have h₇ := (abs_add_le _ _).trans (add_le_add h₆ h₃)
  have h₈ := (abs_sub _ _).trans (add_le_add h₇ h₄)
  exact ((abs_sub _ _).trans (add_le_add h₈ h₅)).trans_eq (by ring)

private theorem slope_bound (h : Bounds d β x) (hu : Rows u o a) (hv : Rows v e b)
    (hk : |k| ≤ 1) : |slope d β x k u v o e| ≤ 150*a*b := by
  unfold slope
  exact ((abs_add_le _ _).trans (add_le_add (lin_bound h hu hv)
    (scaled hk (quad_bound h hu hv)))).trans_eq (by ring)

/-- The first variation vanishes at the base. Its mixed terms cost at most
300 times the displacement norm, and the pure displacement is quadratic. -/
private theorem change_bound (s : Moments E) (c : Root) {r t : ℝ}
    (he : Rows (shift s (collision c)) 0 r) (ht : |t-c.w/c.z| ≤ 1/50000000) :
    let w := SplitSeed.anchor c
    let β := 4*c.W^2/15
    |s.residual (SplitSeed.thaw c t) β 1 t - s.residual w β 1 w.t₀| ≤
      (1/50000000) * (150*r^2 + 300*r + 134/50000000) := by
  intro w β
  have hk : |t+w.t₀| ≤ 1 := by
    have hr : 339/1000 ≤ w.t₀ ∧ w.t₀ ≤ 340/1000 := (seed_valid c).1.ratio
    change |t-w.t₀| ≤ _ at ht
    rw [abs_le] at ht ⊢
    constructor <;> linarith only [ht, hr]
  have h := bounds c
  have ha := base_rows s c
  have h₁ := slope_bound h he he hk
  have h₂ := slope_bound h ha he hk
  have h₃ := slope_bound h he ha hk
  have h₄ := scaled (show |t+w.t₀-2*w.t₀| ≤ 1/50000000 by
    rw [show t+w.t₀-2*w.t₀ = t-w.t₀ by ring]; exact ht) (quad_bound h ha ha)
  have hs := stationary s c
  change slope w.d β w.x₁ (2*w.t₀) _ _ s.one s.one = 0 at hs
  rw [SplitSeed.thaw, expansion]
  apply scaled ht
  rw [expand_shift s (collision c) w.d β w.x₁ _ (2*w.t₀)]
  rw [hs, add_zero]
  have hl := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hm := (abs_add_le _ _).trans (add_le_add hl h₃)
  exact ((abs_add_le _ _).trans (add_le_add hm h₄)).trans_eq (by ring)

end Thaw

open Thaw

/-- Uniform lower bound on the transverse window, before imposing any pencil tests. -/
theorem thaw_lower (s : Moments E) (c : Root) {t : ℝ} (ht : |t-c.w/c.z| ≤ 1/50000000) :
    -(1/10^10) ≤ s.residual (SplitSeed.thaw c t) (4*c.W^2/15) 1 t := by
  obtain ⟨r, hr, he⟩ := radius s (collision c)
  have h₀ := s.anchor_lower c
  rw [← he] at h₀
  have h₁ := (abs_le.mp (change_bound s c hr ht)).1
  change _ ≤ s.residual (SplitSeed.thaw c t) (4*c.W^2/15) 1 t -
    s.residual (SplitSeed.anchor c) (4*c.W^2/15) 1 (c.w/c.z) at h₁
  linarith only [h₀, h₁, sq_nonneg r, sq_nonneg (r-3/100000)]

end
end Mhd.RankOneKypMomentRigidity.Moments
