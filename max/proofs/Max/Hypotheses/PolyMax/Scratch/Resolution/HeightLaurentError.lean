import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentVariation

/-! # Uniform errors for the radial quotient of one field

An exterior source contributes its centre value divided by t, its
centre derivative evaluated on the direction, and a residual of cost
at most 3072β/d³ when T ≤ βd. An inner source contributes a term of
cost at most 2/U³. Neither estimate depends on the aspect ratio T/U.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentError

open HeightLaurentPoint HeightLaurentCost HeightLaurentSecant HeightLaurentWeight
open BranchFlatMoment HeightMomentKernel Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {z : ι → ℝ} {U T β : ℝ} {c a : Space}

theorem kernel (h : Cone v z U T) (near : dist c a ≤ U/1024) (j : Fin 3) :
    Multiplier v z (fun i => field (inner c a U v z i) j) 2 := by
  let e := HeightMomentFrame.axis
  let y := narrow c a U v z
  have unit : ‖e‖ = 1 := by simp [e,HeightMomentFrame.axis]
  have nz : e ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have bound : |field e j| ≤ 1 := by
    rw [field,unit,one_pow,div_one,one_mul,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans_eq unit
  have cost (k) : Multiplier v z (fun i => sec e (y i) (1/256) j k) 56 := by
    have small : 32*(1/256/‖e‖) ≤ 1 := by rw [unit]; norm_num
    have pos : 0 ≤ 1/256/‖e‖ := by positivity
    have start := HeightMomentKernel.cost (narrow_box h near)
      (BranchFlatCost.coord y) (NormedSpace.norm_normalize nz) pos small j k
    refine pull (narrow_cost h near) ((start.scale (1/‖e‖^3)).mono ?_)
    rw [unit]
    norm_num
  have err := collect fun k => (cost k).mul (narrow_cost h near k)
  refine (((err.scale (1/256)).add ((literal v z (field e j)).mono bound)).mono ?_).congr ?_
  · norm_num
  intro i
  have s := HeightLaurentSecant.increment nz (y i) (1/256) j
  rw [chart]
  simp only [PiLp.add_apply,add_sub_cancel_left,PiLp.smul_apply,smul_eq_mul] at s
  rw [← eq_sub_iff_add_eq]
  refine Eq.trans ?_ s
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem inside_cost (h : Cone v z U T) (near : dist c a ≤ U/1024) (j : Fin 3) :
    Multiplier v z (fun i => field (point c T v i-a) j / time T v i) (2 / U^3) := by
  have pos := h.lower
  refine ((((extra v z).pow 3).mul (kernel h near j)).scale (U^3)⁻¹).mono ?_ |>.congr ?_
  · rw [abs_of_pos (by positivity : 0 < (U^3)⁻¹),one_pow,one_mul,inv_mul_eq_div]
  intro i
  have t := h.at_time i
  have link := (eq_div_iff t.ne').mpr (h.ratio i)
  rw [inside h,rescale t,link]
  field_simp

theorem outside_cost (h : Cone v z U T) (near : T ≤ β*dist c a)
    (tiny : 32*β ≤ 1) (j : Fin 3) :
    Multiplier v z (fun i => field (point c T v i-a) j / time T v i -
      (field (c-a) j / time T v i + ∑ k, base (c-a) j k * dir (v i) k))
      (3072*β / dist c a^3) := by
  have tp := h.upper
  have dp : 0 < dist c a := by
    by_contra! bad
    have zero := le_antisymm bad dist_nonneg
    rw [zero,mul_zero] at near
    linarith
  have nz := sub_ne_zero.mpr (dist_pos.mp dp)
  have price (k) : Multiplier v z
      (fun i => sec (c-a) (outer v i) T j k - base (c-a) j k)
      (1024*β / dist c a^3) := by
    have rt : T / dist c a ≤ β := (div_le_iff₀ dp).mpr near
    have sm : 32*(T/dist c a) ≤ 1 := by linarith
    have cost := HeightLaurentVariation.variation (outer_box h) (NormedSpace.norm_normalize nz)
      (div_pos tp dp) sm j k
    have lt := pull (outer_cost v z) (cost.scale (1/dist c a^3))
    refine (lt.mono ?_).congr ?_
    · rw [abs_of_pos (by positivity : 0 < 1 / dist c a^3),one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    intro i
    rw [sec,← HeightLaurentSecant.diagonal (c-a) T,sec,dist_eq_norm,mul_sub]
  have sum := collect fun k => (price k).mul (dir_cost v z k)
  refine (sum.mono ?_).congr ?_
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
    exact le_of_eq (by ring)
  intro i
  have atx : c-a + T • outer v i = point c T v i - a := by rw [outside]; abel
  have move (k : Fin 3) :
      (point c T v i - a) k - (c-a) k = time T v i * dir (v i) k := by
    simp [point]
  have inc := HeightLaurentSecant.increment nz (outer v i) T j
  rw [atx] at inc
  simp only [move, mul_left_comm _ (time T v i),← mul_sum] at inc
  simp only [sub_mul,sum_sub_distrib]
  have t := h.at_time i
  field_simp
  linarith only [inc]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentError
