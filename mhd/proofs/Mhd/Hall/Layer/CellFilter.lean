import Mhd.Hall.Layer.SpectralCut
import Mathlib.Analysis.Normed.Operator.Banach

/-! A two-pass resolvent cutoff on a Hilbert space, using the inverse form alone. -/

noncomputable section

namespace Mhd.HallLayer.CellFilter

open SpectralCut
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H →L[ℂ] H} {r a : ℝ}

/-- The dual form estimate with square root budget `e`. -/
def HasEnergy (K : H →L[ℂ] H) (x : H) (e : ℝ) : Prop :=
  ∀ f : H, ‖inner ℂ x f‖ ≤ e * √(energy K.toLinearMap f)

/-- A low pass and the first and second generator loads of its output. -/
structure Filter (K : H →L[ℂ] H) (r : ℝ) where
  V : H →L[ℂ] H
  F : H →L[ℂ] H
  T : H →L[ℂ] H
  V_eq : ∀ x, V x = K (F x)
  F_eq : ∀ x, F x = K (T x)
  V_commute : ∀ x, V (K x) = K (V x)
  F_commute : ∀ x, F (K x) = K (F x)
  T_commute : ∀ x, T (K x) = K (T x)
  bounds : ∀ x e, 0 ≤ e → HasEnergy K x e →
    ‖x - V x‖ ≤ (2 / r) * e ∧ energy K.toLinearMap (F x) ≤ e ^ 2 ∧
    energy K.toLinearMap (T x) ≤ (r ^ 2 * e) ^ 2

private theorem norm_split (hK : K.toLinearMap.IsPositive) (ha : 0 ≤ a) (z : H) :
    a * ‖z‖ ≤ ‖(a : ℂ) • z + K z‖ ∧ ‖K z‖ ≤ ‖(a : ℂ) • z + K z‖ := by
  have h : 0 ≤ a * (inner ℂ z (K z)).re := mul_nonneg ha (hK.re_inner_nonneg_right z)
  constructor <;> apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp <;>
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_of_nonneg ha,
      inner_smul_left, Complex.conj_ofReal] <;>
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] <;>
    linarith only [h, sq_nonneg (a * ‖z‖), sq_nonneg ‖K z‖]

/-- The shifted inverse has closed range by the norm bound and dense range by symmetry. -/
private theorem resolvent [CompleteSpace H] (hK : K.toLinearMap.IsPositive) (ha : 0 < a) :
    ∃ W : H →L[ℂ] H, (∀ x, (a : ℂ) • W x + K (W x) = x) ∧
      ∀ x, W (K x) = K (W x) := by
  let D := (a : ℂ) • ContinuousLinearMap.id ℂ H + K
  have anti : AntilipschitzWith a⁻¹.toNNReal D := by
    apply D.antilipschitz_of_bound
    intro x
    rw [Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ ha]
    exact (norm_split hK ha.le x).1
  have ker : D.ker = ⊥ := LinearMap.ker_eq_bot.mpr anti.injective
  have sym : D.toLinearMap.IsSymmetric :=
    (LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal a)).add hK.isSymmetric
  have closed : IsClosed (D.range : Set H) := anti.isClosed_range D.uniformContinuous
  haveI := closed.completeSpace_coe
  have top : D.range = ⊤ := by
    rw [← D.range.orthogonal_orthogonal, sym.orthogonal_range, ker, Submodule.bot_orthogonal_eq_top]
  let W := (ContinuousLinearEquiv.ofBijective D ker top).symm.toContinuousLinearMap
  have right (x : H) : D (W x) = x :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply D ker top x
  refine ⟨W, right, fun x ↦ anti.injective ?_⟩
  have commute (z : H) : D (K z) = K (D z) := by simp [D]
  rw [right, commute, right]

private theorem energy_split (hK : K.toLinearMap.IsPositive) (ha : 0 ≤ a) (z : H) :
    a ^ 2 * energy K.toLinearMap z + energy K.toLinearMap (K z) ≤
      energy K.toLinearMap ((a : ℂ) • z + K z) := by
  have sym : inner ℂ z (K (K z)) = inner ℂ (K z) (K z) :=
    (hK.isSymmetric z (K z)).symm
  have hn : (inner ℂ (K z) (K z)).re = ‖K z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [energy, ContinuousLinearMap.coe_coe, map_add, map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, sym,
    hn, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [mul_nonneg ha (sq_nonneg ‖K z‖)]

/-- Test the datum on its first resolvent load. -/
private theorem first_load (hK : K.toLinearMap.IsPositive) (ha : 0 ≤ a)
    {x y : H} {e : ℝ} (hx : HasEnergy K x e) (hy : (a : ℂ) • y + K y = x) :
    energy K.toLinearMap y ≤ e ^ 2 ∧ a * ‖y‖ ^ 2 ≤ e ^ 2 := by
  have h : a * ‖y‖ ^ 2 + energy K.toLinearMap y ≤ e * √(energy K.toLinearMap y) := by
    refine le_trans ?_ ((Complex.re_le_norm _).trans (hx y))
    have hn : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have sym : inner ℂ (K y) y = inner ℂ y (K y) := hK.isSymmetric y y
    rw [← hy, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hn, sym]
    exact le_rfl
  have pos : 0 ≤ energy K.toLinearMap y := hK.re_inner_nonneg_right y
  have bound : 2 * (e * √(energy K.toLinearMap y)) ≤ e ^ 2 + energy K.toLinearMap y := by
    linarith only [sq_nonneg (e - √(energy K.toLinearMap y)), Real.sq_sqrt pos]
  constructor <;> linarith only [h, bound, mul_nonneg ha (sq_nonneg ‖y‖), pos]

private theorem two_pass (hK : K.toLinearMap.IsPositive) (hr : 0 < r)
    {x y z : H} {e : ℝ} (he : 0 ≤ e) (hx : HasEnergy K x e)
    (hy : (((r ^ 2)⁻¹ : ℝ) : ℂ) • y + K y = x)
    (hz : (((r ^ 2)⁻¹ : ℝ) : ℂ) • z + K z = y) :
    ‖x - K (K z)‖ ≤ (2 / r) * e ∧ energy K.toLinearMap (K z) ≤ e ^ 2 ∧
    energy K.toLinearMap z ≤ (r ^ 2 * e) ^ 2 := by
  let a := (r ^ 2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨ey, ny⟩ := first_load hK ha.le hx hy
  have split := energy_split hK ha.le z
  rw [hz] at split
  have ez : 0 ≤ energy K.toLinearMap z := hK.re_inner_nonneg_right z
  have ef : 0 ≤ energy K.toLinearMap (K z) := hK.re_inner_nonneg_right (K z)
  refine ⟨?_, ?_, ?_⟩
  · have nf := (norm_split hK ha.le z).2
    rw [hz] at nf
    have n : ‖y‖ ≤ r * e := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow]
      exact (inv_mul_le_iff₀ (by positivity : 0 < r ^ 2)).mp ny
    have tail : x - K (K z) = (a : ℂ) • y + (a : ℂ) • K z := by
      rw [← hy, add_sub_assoc]
      congr 1
      conv_lhs => rw [← hz, map_add, map_smul, add_sub_cancel_right]
    rw [tail]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_of_nonneg ha.le]
    calc
      _ ≤ a * (r * e) + a * (r * e) := add_le_add (mul_le_mul_of_nonneg_left n ha.le)
        (mul_le_mul_of_nonneg_left (nf.trans n) ha.le)
      _ = _ := by unfold a; field_simp; ring
  · linarith only [split, ey, mul_nonneg (sq_nonneg a) ez]
  · have bound : a ^ 2 * energy K.toLinearMap z ≤ e ^ 2 := by linarith only [split, ey, ef]
    rw [mul_pow]
    unfold a at bound
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at bound
    exact bound

/-- Apply `K (r⁻² I + K)⁻¹` twice, so even the second load is a bounded map. -/
def low [CompleteSpace H] (hK : K.toLinearMap.IsPositive) (hr : 0 < r) : Filter K r := by
  let h := resolvent hK (by positivity : 0 < (r ^ 2)⁻¹)
  let W := h.choose
  have solve (x : H) : (((r ^ 2)⁻¹ : ℝ) : ℂ) • W x + K (W x) = x := h.choose_spec.1 x
  have commute (x : H) : W (K x) = K (W x) := h.choose_spec.2 x
  let T := W.comp W
  have tc (x : H) : T (K x) = K (T x) := by simp only [T, ContinuousLinearMap.comp_apply, commute]
  exact {
    V := K.comp (K.comp T)
    F := K.comp T
    T := T
    V_eq := fun _ ↦ rfl
    F_eq := fun _ ↦ rfl
    V_commute := fun x ↦ congrArg K (congrArg K (tc x))
    F_commute := fun x ↦ congrArg K (tc x)
    T_commute := tc
    bounds := fun x _ he hx ↦ two_pass hK hr he hx (solve x) (solve (W x))
  }

end Mhd.HallLayer.CellFilter
