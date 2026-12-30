import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinFixed
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinProduct

/-! # Recovering the axial derivative and the true kernel cubic

The varying strength is used only to describe the equilibrium graph.
For each chosen graph point both spatial derivatives are taken at its
one fixed strength, including at a stationary time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSpectrum

open Electrostatics TwinSites TwinLayout TwinRows TwinAway TwinField TwinFixed
open TwinModel TwinSeparate TwinWindow ReplaySites TwinBox TwinChoice TwinHill Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {g : Fin m} {j : Fin k} {δ ε u : ℝ} {t : unitInterval}

theorem factor_smooth (a : Room g δ u) (j : Fin k) :
    ContDiffAt ℝ 2 (factor g j δ) u := by
  apply contDiffAt_const.div
  · unfold rangeTo location
    fun_prop
  exact pow_ne_zero _ (far a.near j).ne'

theorem time_smooth (h : Safe g j (δ,ε,u)) : ContDiffAt ℝ 2 (graph g j δ ε) u := by
  have c : ContDiffAt ℝ 2 (fun y : ℝ => (δ,ε,y)) u := by fun_prop
  exact h.smooth.comp (f := fun y => (δ,ε,y)) u c

theorem fixed (a : Room g δ u) (e : (t:ℝ) = graph g j δ ε u) :
    read g δ (path m j δ ε t) =ᶠ[𝓝 u]
      fun y => factor g j δ y * (graph g j δ ε u - graph g j δ ε y) := by
  filter_upwards [a.around] with y h
  rw [← e]
  exact congrArg (fun z : Space => z 0) (actual h j ε t).value

theorem axial (a : Room g δ u) (h : Safe g j (δ,ε,u)) (e : (t:ℝ) = graph g j δ ε u) :
    δ*eigen g δ (path m j δ ε t) u = -(factor g j δ u * deriv (graph g j δ ε) u) := by
  rw [← (TwinFixed.first a (path m j δ ε t)).deriv]
  exact TwinProduct.first (fixed a e) (factor_smooth a j) (time_smooth h)

theorem at_peak (a : Room g δ u) (h : Safe g j (δ,ε,u)) (e : (t:ℝ) = graph g j δ ε u)
    (d : deriv (graph g j δ ε) u = 0) :
    eigen g δ (path m j δ ε t) u = 0 ∧ 0 < cubic g δ (path m j δ ε t) u := by
  have ne : 0 < rangeTo g j δ u := far a.near j
  have s : 0 < factor g j δ u := div_pos (by norm_num) (sq_pos_of_pos ne)
  constructor
  · have b := axial a h e
    rw [d,mul_zero,neg_zero] at b
    exact (mul_eq_zero.mp b).resolve_left a.scale.ne'
  have neg : deriv (deriv (graph g j δ ε)) u < 0 := h.curved
  have k := TwinProduct.second (fixed a e) (factor_smooth a j) (time_smooth h) d
  rw [(TwinFixed.second a _).deriv] at k
  exact pos_of_mul_pos_right (lt_of_lt_of_eq
    (neg_pos.mpr (mul_neg_of_pos_of_neg s neg)) k.symm) (sq_nonneg δ)

theorem compare (a : Room g δ u) (h : Safe g j (δ,ε,u)) (e : (t:ℝ) = graph g j δ ε u) :
    |eigen g δ (path m j δ ε t) u| < 2 * TwinLocal.total m k (location g δ u) δ := by
  have ne : 0 < rangeTo g j δ u := far a.near j
  have s : 0 < factor g j δ u := div_pos (by norm_num) (sq_pos_of_pos ne)
  have slow : |deriv (graph g j δ ε) u| < (rangeTo g j δ u)^2 * gap k g u := h.slow
  apply lt_of_mul_lt_mul_left _ a.scale.le
  conv_lhs =>
    lhs
    rw [← abs_of_pos a.scale]
  rw [← abs_mul,axial a h e,abs_neg,abs_mul,abs_of_pos s]
  refine (mul_lt_mul_of_pos_left slow s).trans_le ?_
  rw [factor,← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos ne).ne',mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (TwinLocal.lower a k) (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSpectrum
