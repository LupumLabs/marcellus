import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMask

/-! # Removing the large radial factors from interior secants

Multiply each secant by the cube of the radius at the moving row.
A correction in its axial column involves only the field at the fixed
anchor. These corrections add to zero when the full field vanishes at
the anchor. For an interior source the remaining operator costs at
most 4096 times the absolute charge, independent of both radii.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadial

open HeightLaurentPoint HeightLaurentSecant HeightLaurentScale HeightLaurentSource
open HeightMomentSecant (Mat)
open HeightLaurentCost HeightLaurentChord Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v : ι → Space} {z : ι → ℝ} {U T s t y w : ℝ} {c a : Space}

def core (E : Mat) (ξ : Space) (j k : Fin 3) :=
  E j k - if k = 0 then ∑ l, E j l * ξ l else 0

def factor (t s : ℝ) (k : Fin 3) := if k = 0 then t^2+t*s else 0

theorem identity (up : 0 < U) (tp : 0 < t) (sp : 0 < s) (yt : y*t = U) (ws : w*s = U)
    (E : Mat) (ξ : Space) (j k : Fin 3) :
    t^3 * compress E ξ U y w j k + factor t s k * field (s • ξ) j = core E ξ j k := by
  rw [rescale sp,compress,core,factor,correction,
    show y = U/t from (eq_div_iff tp.ne').mpr yt,show w = U/s from (eq_div_iff sp.ne').mpr ws]
  split <;> field_simp <;> ring

theorem scaled (h : Cone v z U T) (near : dist c a ≤ U/1024)
    (b i : ι) (j k : Fin 3) :
    time T v i ^ 3 * transfer c a U T v z b i j k +
      factor (time T v i) (time T v b) k * field (point c T v b - a) j =
        core (chord (inner c a U v z b) (1/256) (narrow c a U v z) b i)
          (inner c a U v z b) j k := by
  rw [transfer,if_pos near,Matrix.of_apply,inside h]
  exact identity h.lower (h.at_time i) (h.at_time b) (h.ratio i) (h.ratio b) _ _ _ _

variable [Fintype ι]

theorem cost {E : ι → Mat} {ξ : Space} (hi : ‖ξ‖ ≤ 2)
    (est : ∀ j k, Multiplier v z (fun i => E i j k) 448) (j k : Fin 3) :
    Multiplier v z (fun i => core (E i) ξ j k) 4096 := by
  have dot (l : Fin 3) : Multiplier v z (fun i => E i j l * ξ l) (448*2) := by
    refine ((est j l).mul (literal v z (ξ l))).mono (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hi
  by_cases e : k = 0
  · simp only [core,if_pos e]
    exact ((est j k).sub (collect dot)).mono (by norm_num)
  simp only [core,if_neg e,sub_zero]
  exact (est j k).mono (by norm_num)

theorem interior_cost (h : Cone v z U T) (near : dist c a ≤ U/1024)
    (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i => time T v i ^ 3 * transfer c a U T v z b i j k +
      factor (time T v i) (time T v b) k * field (point c T v b - a) j) 4096 := by
  simp_rw [scaled h near]
  obtain ⟨lo,hi⟩ := inner_norm h near b
  apply cost (E := chord _ _ _ _) hi _ j k
  intro r s
  apply (HeightLaurentSecant.bounded (narrow_box h near) (narrow_cost h near) b
    (show (0:ℝ) < 1/256 by norm_num) (by linarith : 64*(1/256:ℝ) ≤ ‖inner c a U v z b‖)
    r s).mono
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) lo 3)).trans (by norm_num)

theorem time_cost (h : Cone v z U T) : Multiplier v z (time T v) T := by
  unfold time
  simpa only [abs_of_pos h.upper,mul_one] using (axis v z 0).scale T

theorem factor_cost (h : Cone v z U T) (b : ι) (k : Fin 3) :
    Multiplier v z (fun i => factor (time T v i) (time T v b) k) (2*T^2) := by
  by_cases e : k = 0
  · simp only [factor,if_pos e]
    have atb := (literal v z (time T v b)).mono (value h (time_cost h) b)
    exact (((time_cost h).pow 2).add ((time_cost h).mul atb)).mono (by linarith)
  simp only [factor,if_neg e]
  exact (literal v z 0).mono (by rw [abs_zero]; positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadial
