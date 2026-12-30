import Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstacle
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Window
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Desingularizing a disappearing site

Recover displacement exactly from the other sites. The varying strength
enters through a continuous signed square root. If the residual field
does not vanish at the site, the spatial derivative of the recovered
equation is the identity at cancellation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Pole

open Electrostatics Conditioned.WeakSite Transport Filter Topology

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

/-- Field of the remaining charges in coordinates centered at the moving site. -/
def bg (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (y : Space) :=
  ∑ j ∈ Finset.univ.erase i, (q j / dist (p i + y) (p j)^3) • (p i + y - p j)

theorem regular (inj : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    ContDiffAt ℝ 1 (bg p q i) 0 := by
  apply ContDiffAt.sum
  intro j hj
  have off : p i + (0 : Space) ≠ p j := by
    rw [add_zero]
    exact inj.ne (Finset.mem_erase.mp hj).1.symm
  have c : ContDiffAt ℝ 1 (fun y => p i + y) (0 : Space) := contDiffAt_const.add contDiffAt_id
  exact (contDiffAt_const.div ((c.dist ℝ contDiffAt_const off).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr off))).smul (c.sub contDiffAt_const)

theorem balance {t : unitInterval} (h : Equilibrium p (move q i t) x) :
    source (move q i t i) (x - p i) = -bg p q i (x - p i) := by
  rw [eq_neg_iff_add_eq_zero,source,bg,add_sub_cancel]
  have eq := h.2
  rw [field,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at eq
  simp only [weight] at eq
  rw [← dist_eq_norm]
  refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_)) eq
  intro j hj
  rw [move,Function.update_of_ne (Finset.mem_erase.mp hj).1]

def sigma (b : ℝ) := (Real.sqrt |b|)^3 / b

theorem sigma_zero : sigma 0 = 0 := by simp [sigma]

theorem sigma_cont : ContinuousAt sigma 0 := by
  rw [ContinuousAt,sigma_zero,tendsto_zero_iff_norm_tendsto_zero]
  have eq (b : ℝ) : ‖sigma b‖ = Real.sqrt |b| := by
    by_cases hb : b = 0
    · simp [hb,sigma_zero]
    rw [sigma,Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity),pow_succ,
      Real.sq_sqrt (abs_nonneg _)]
    exact mul_div_cancel_left₀ _ (abs_ne_zero.mpr hb)
  simp only [eq]
  simpa using (continuousAt_id (x := (0 : ℝ))).abs.sqrt.tendsto

theorem recover (b : ℝ) (w : Space) : inverse b w = sigma b • inverse 1 w := by
  simp only [inverse,sigma,abs_one,smul_smul,div_one,Real.sqrt_div (abs_nonneg b)]
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one,div_pow,div_pow,one_pow]
  congr 1
  ring

def equation (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (a : ℝ) (y : Space) :=
  y - a • inverse 1 (-bg p q i y)

theorem smooth (inj : Function.Injective p) (nz : bg p q i 0 ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (equation p q i)) (0,0) := by
  have g : ContDiffAt ℝ 1 (fun z : ℝ × Space => -bg p q i z.2) (0,0) :=
    ((regular inj q i).comp (f := Prod.snd) ((0:ℝ),(0:Space)) contDiffAt_snd).neg
  have ne : -bg p q i 0 ≠ 0 := neg_ne_zero.mpr nz
  have h : ContDiffAt ℝ 1 (fun z : ℝ × Space => |(1:ℝ)| / ‖-bg p q i z.2‖) (0,0) :=
    contDiffAt_const.div (g.norm ℝ ne) (norm_ne_zero_iff.mpr ne)
  have pos : 0 < |(1:ℝ)| / ‖-bg p q i 0‖ := div_pos (by simp) (norm_pos_iff.mpr ne)
  exact contDiffAt_snd.sub
    (contDiffAt_fst.smul ((((h.sqrt pos.ne').pow 3).div_const _).smul g))

theorem solves {t : unitInterval} (h : Equilibrium p (move q i t) x)
    (nz : bg p q i (x - p i) ≠ 0) :
    equation p q i (sigma (move q i t i)) (x - p i) = 0 := by
  have ne : move q i t i ≠ 0 := by
    intro e
    have eq := balance h
    rw [e] at eq
    exact nz (by simpa [source] using eq.symm)
  rw [equation,← recover,← balance h,inverse_source ne (sub_ne_zero.mpr (h.1 i)),sub_self]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Pole
