import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentScale

/-! # Cost of a compressed inner source

The normalized anchor has length in [1/2,2]. Its secant in the
normalized displacement box costs at most 448. Undoing division by
the moving radius costs at most 4096/U³ for a unit source.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSource

open HeightLaurentCost HeightLaurentPoint HeightLaurentSecant HeightLaurentScale
open HeightMomentKernel HeightMomentSecant Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v w : ι → Space} {z : ι → ℝ} {U T R : ℝ} {ξ : Space}

def chord (ξ : Space) (R : ℝ) (w : ι → Space) (b i : ι) : Mat :=
  Matrix.of (sec ξ (delta w b i) (2*R))

theorem base_eq (ξ : Space) (R : ℝ) (w : ι → Space) (b : ι) (j k : Fin 3) :
    chord ξ R w b b j k = base ξ j k := by
  rw [chord,Matrix.of_apply,show delta w b b = 0 by simp [delta],HeightLaurentSecant.diagonal]

theorem step (off : ξ ≠ 0) (b i : ι) {η : Space} (step : η = ξ + (2*R) • delta w b i)
    (j : Fin 3) :
    ∑ k, chord ξ R w b i j k * (η k-ξ k) = field η j - field ξ j := by
  rw [step]
  exact HeightLaurentSecant.increment off _ _ _

theorem norm_field (lo : 1/2 ≤ ‖ξ‖) (hi : ‖ξ‖ ≤ 2) (j : Fin 3) :
    |field ξ j| ≤ 16 := by
  rw [field,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / ‖ξ‖^3),← Real.norm_eq_abs]
  refine (mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (pow_le_pow_left₀ (by norm_num) lo 3)) ((PiLp.norm_apply_le _ _).trans hi)
    (norm_nonneg _) (by positivity)).trans ?_
  norm_num

variable [Fintype ι]

theorem cost {E : ι → Mat} (h : Cone v z U T)
    (lo : 1/2 ≤ ‖ξ‖) (hi : ‖ξ‖ ≤ 2) (b : ι)
    (est : ∀ j k, Multiplier v z (fun i => E i j k) 448) (j k : Fin 3) :
    Multiplier v z (fun i => compress (E i) ξ U (z i) (z b) j k) (4096 / U^3) := by
  have up := h.lower
  have dot (l : Fin 3) : Multiplier v z (fun i => E i j l * ξ l) (448*2) := by
    refine ((est j l).mul (literal v z (ξ l))).mono (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hi
  have vec : Multiplier v z (fun i => ∑ l, E i j l * ξ l) 2688 := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      show (3:ℝ)*(448*2) = 2688 by norm_num] using collect dot
  have inv := extra v z
  have atb := (literal v z (z b)).mono (h.small b)
  have t := (((inv.mul atb).mul (inv.add atb)).mul
    ((literal v z (field ξ j)).mono (norm_field lo hi j)))
  have corr : Multiplier v z
      (fun i => if k = 0 then correction (E i) ξ (z i) (z b) j else 0) 2720 := by
    by_cases e : k = 0
    · simp only [e,if_true]
      exact ((((inv.pow 3).mul vec).add t).mono (by norm_num))
    simp only [if_neg e]
    exact (literal v z 0).mono (by norm_num)
  refine (((((inv.pow 3).mul (est j k)).sub corr).scale (U^3)⁻¹).mono ?_)
  rw [abs_of_pos (by positivity : 0 < (U^3)⁻¹)]
  field_simp
  norm_num

theorem inner_cost {c a : Space} (h : Cone v z U T) (near : dist c a ≤ U/1024)
    (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i =>
      compress (chord (inner c a U v z b) (1/256) (narrow c a U v z) b i)
        (inner c a U v z b) U (z i) (z b) j k) (4096 / U^3) := by
  obtain ⟨lo,hi⟩ := inner_norm h near b
  refine cost (E := chord _ _ _ _) h lo hi b ?_ j k
  intro r s
  refine (HeightLaurentSecant.bounded (narrow_box h near) (narrow_cost h near) b
    (show (0:ℝ) < 1/256 by norm_num) (by linarith : 64*(1/256:ℝ) ≤ ‖inner c a U v z b‖)
    r s).mono ?_
  refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) lo 3)).trans (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSource
