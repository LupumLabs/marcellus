import Mhd.Hall.Reversal.PanelPoly
import Mhd.Hall.Reversal.CellLift

/-! Map a polynomial on [0,1] to its physical interval. -/

namespace Mhd.HallReversal.Graded

open Mhd.Certificates PanelPoly CellLift Set MeasureTheory

noncomputable section

def coord (a b s : ℝ) := (s - a) / (b - a)

def pair (x y : ℝ) : ℂ := ⟨x, y⟩

def mapped (a b : ℝ) (f g : ℝ → ℝ) (s : ℝ) := pair (f (coord a b s)) (g (coord a b s))

variable {a b s : ℝ} {u v : Poly} {f g : ℝ → ℝ}

theorem coord_mem (h : a < b) (hs : s ∈ Ioo a b) : coord a b s ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr h.le),
   (div_le_one (sub_pos.mpr h)).mpr (by linarith [hs.2])⟩

private theorem mapped_hasDeriv (hf : Holds u f) (hg : Holds v g) (a b s : ℝ) :
    HasDerivAt (mapped a b f g)
      (pair (deriv f (coord a b s) / (b - a)) (deriv g (coord a b s) / (b - a))) s := by
  have hd : HasDerivAt (coord a b) (1 / (b - a)) s :=
    ((hasDerivAt_id' s).sub_const a).div_const _
  have hr := ((hf.hasDerivAt _).comp s hd).ofReal_comp
  have hi := ((hg.hasDerivAt _).comp s hd).ofReal_comp.mul_const Complex.I
  have e (x y : ℝ) : (x : ℂ) + y * Complex.I = pair x y := by apply Complex.ext <;> simp [pair]
  rw [show mapped a b f g = (fun x => (f (coord a b x) : ℂ)) +
      (fun x => (g (coord a b x) : ℂ) * Complex.I) by funext x; exact (e _ _).symm]
  simpa only [Function.comp_def, mul_one_div, e] using hr.add hi

theorem mapped_diff (hf : Holds u f) (hg : Holds v g) (a b : ℝ) :
    Differentiable ℝ (mapped a b f g) :=
  fun s => (mapped_hasDeriv hf hg a b s).differentiableAt

theorem mapped_deriv_continuous (hf : Holds u f) (hg : Holds v g) (a b : ℝ) :
    Continuous (deriv (mapped a b f g)) := by
  rw [show deriv (mapped a b f g) = _ from funext (fun s => (mapped_hasDeriv hf hg a b s).deriv)]
  have hc : Continuous (coord a b) := by unfold coord; fun_prop
  have e (x y : ℝ) : pair x y = (x : ℂ) + y * Complex.I := by
    apply Complex.ext <;> simp [pair]
  simp only [e]
  exact (Complex.continuous_ofReal.comp ((hf.diff.continuous.comp hc).div_const (b - a))).add
    ((Complex.continuous_ofReal.comp ((hg.diff.continuous.comp hc).div_const (b - a))).mul continuous_const)

theorem mapped_covariant (hf : Holds u f) (hg : Holds v g) (h : a < b) (θ s : ℝ) :
    ((b - a : ℝ) : ℂ) * covariant θ (mapped a b f g) s =
      pair (deriv f (coord a b s) + -((b - a) * θ * g (coord a b s)))
        (deriv g (coord a b s) + (b - a) * θ * f (coord a b s)) := by
  rw [covariant, (mapped_hasDeriv hf hg a b s).deriv]
  have hn := (sub_pos.mpr h).ne'
  apply Complex.ext <;> simp [mapped, pair] <;> field_simp

theorem mapped_mass (hf : Holds u f) (hg : Holds v g) {e : ℝ → ℝ} {p : Poly}
    (he : Holds p e) {E : ℝ → ℂ} (h : a < b)
    (heq : ∀ s ∈ Ioo a b, E s = (e (coord a b s) : ℂ)) :
    (∫ s in a..b, ‖mapped a b f g s - E s‖ ^ 2) =
      (b - a) * ((∫ x in (0 : ℝ)..1, (f x + -e x) ^ 2) + ∫ x in (0 : ℝ)..1, g x ^ 2) := by
  let F := fun x => (f x + -e x) ^ 2 + g x ^ 2
  have hn := (sub_pos.mpr h).ne'
  calc
    _ = ∫ s in a..b, F ((s - a) / (b - a)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [show ∀ᵐ x : ℝ, x ≠ b by simp [ae_iff]] with x hx
      rw [uIoc_of_le h.le]
      intro hs
      rw [heq x ⟨hs.1, lt_of_le_of_ne hs.2 hx⟩, Complex.sq_norm, Complex.normSq_apply]
      simp [F, mapped, pair, coord, pow_two, sub_eq_add_neg]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => F (x / (b - a))) a,
        intervalIntegral.integral_comp_div F hn, sub_self, zero_div, div_self hn, smul_eq_mul]
      exact congrArg ((b - a) * ·) (intervalIntegral.integral_add
        (((hf.continuous.add he.continuous.neg).pow 2).intervalIntegrable _ _)
        ((hg.continuous.pow 2).intervalIntegrable _ _))

end

end Mhd.HallReversal.Graded
