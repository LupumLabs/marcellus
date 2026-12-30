import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDecay
import Mathlib.Analysis.Calculus.Taylor

/-! # Convergence to the physical axial field

This is an auxiliary convergence argument. The unsigned source sum appears
only in a majorant tending to zero. The subsequent truncation estimate uses
the signed derivatives at the centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTaylor

open Electrostatics HeightAdaptiveAxial HeightAdaptivePower HeightAdaptiveExtract SplitScale
open Filter Topology Set Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {t a : ℝ}

def total (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ∑ i, |q i| / dist x (p i)^2

theorem unsigned (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (q : Fin n → ℝ)
    (few : ∀ i, 4*|t| ≤ dist x (p i)) (k : ℕ) :
    |coefficient p q x t k e| ≤ (1/2)^k * total p q x := by
  have each (z : NullDirection) (hz : ‖z.u‖ = 1) :
      ‖power p q x t z k‖ ≤ (1/4)^k * total p q x := by
    rw [power,moment,total,mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
    have le := z.coord_norm_le hz (direction p x i)
    rw [unit off] at le
    have far : |t| / dist x (p i) ≤ 1/4 := by
      rw [div_le_iff₀ (dist_pos.mpr (off i))]
      linarith [few i]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,norm_neg,
      HeightAdaptivePower.weight,abs_mul,abs_div,abs_pow,abs_pow,abs_div,abs_of_nonneg dist_nonneg,
      mul_comm ((1/4:ℝ)^k)]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) le)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) far k) (by positivity)
  have le := HeightAdaptiveMean.restore (unit off) each one
  have num : (↑(k+1:ℕ):ℝ) ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  rw [magnitude off one]
  exact (mul_le_mul num le (abs_nonneg _) (by positivity)).trans_eq (by
    rw [← mul_assoc,← mul_pow]; norm_num)

theorem smooth (off : ∀ i, x + a • e ≠ p i) (q : Fin n → ℝ) (k : WithTop ℕ∞) :
    ContDiffAt ℝ k (curve p q x e) a := by
  have line : ContDiffAt ℝ k (fun u : ℝ => x + u • e) a := by fun_prop
  exact ((analyticAt_field off q).contDiffAt.comp a line).inner ℝ contDiffAt_const

variable [NeZero n]

theorem move (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (small : 8*|t| ≤ gap p x)
    (mem : a ∈ uIcc 0 t) (i : Fin n) :
    x + a • e ≠ p i ∧ 4*|t| ≤ dist (x + a • e) (p i) ∧
      dist x (p i) ≤ 2*dist (x + a • e) (p i) := by
  have le : |a| ≤ |t| := by
    rcases mem_uIcc.mp mem with ⟨u,v⟩|⟨u,v⟩
    · rw [abs_of_nonneg u,abs_of_nonneg (u.trans v)]
      exact v
    rw [abs_of_nonpos v,abs_of_nonpos (u.trans v)]
    exact neg_le_neg u
  have tri := dist_triangle x (x + a • e) (p i)
  rw [dist_self_add_right,norm_smul,Real.norm_eq_abs,one,mul_one] at tri
  have bd := small.trans (nearest p x i)
  have pos := dist_pos.mpr (off i)
  exact ⟨dist_pos.mp (by linarith),by linarith,by linarith⟩

theorem shift (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (small : 8*|t| ≤ gap p x)
    (mem : a ∈ uIcc 0 t) (q : Fin n → ℝ) :
    total p q (x + a • e) ≤ 4 * total p q x := by
  rw [total,total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨away,_,le⟩ := move off one small mem i
  rw [← mul_div_assoc,div_le_div_iff₀ (by have := dist_pos.mpr away; positivity)
    (by have := dist_pos.mpr (off i); positivity)]
  calc
    _ ≤ |q i| * (2*dist (x + a • e) (p i))^2 := by gcongr
    _ = _ := by ring

theorem estimate (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (small : 8*|t| ≤ gap p x)
    (q : Fin n → ℝ) (k : ℕ) :
    |curve p q x e t - ∑ j ∈ range (k+1), coefficient p q x t j e| ≤
      (1/2)^(k+1) * (4 * total p q x) := by
  by_cases zero : 0 = t
  · subst t
    rw [sum_range_succ']
    simp only [coefficient,zero_pow (Nat.succ_ne_zero _),zero_div,zero_mul,sum_const_zero,
      zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,iteratedDeriv_zero,
      sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => div_nonneg (abs_nonneg (q i)) (sq_nonneg (dist x (p i)))))
  have safe (s) (hs : s ∈ uIcc 0 t) (i) := (move off one small hs i).1
  have regular : ContDiffOn ℝ (↑k+1) (curve p q x e) (uIcc 0 t) :=
    fun s hs => (smooth (safe s hs) q _).contDiffWithinAt
  obtain ⟨y,hy,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv zero regular
  have mem := uIoo_subset_uIcc_self hy
  have begin0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have ud : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_Icc (by grind)
  have ident : taylorWithinEval (curve p q x e) k (uIcc 0 t) 0 t =
      ∑ j ∈ range (k+1), coefficient p q x t j e := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv ud (smooth (safe 0 begin0) q _) begin0,
      coefficient,smul_eq_mul,sub_zero]
    ring
  have deriv : iteratedDeriv (k+1) (curve p q x e) y =
      iteratedDeriv (k+1) (curve p q (x + y • e) e) 0 := by
    rw [formula (safe y mem) one,formula
      (by simpa only [zero_smul,add_zero] using safe y mem) one]
    simp only [series,zero_smul,add_zero]
  rw [← ident,eq,sub_zero,deriv,show ∀ d : ℝ,
    d*t^(k+1)/(↑(k+1).factorial:ℝ) = t^(k+1)/(↑(k+1).factorial:ℝ)*d from
      fun _ => by ring]
  exact (unsigned (safe y mem) one q (fun i => (move off one small mem i).2.1) _).trans
    (mul_le_mul_of_nonneg_left (shift off one small mem q) (by positivity))

theorem convergence (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1)
    (small : 8*|t| ≤ gap p x) (q : Fin n → ℝ) :
    Tendsto (fun k => ∑ j ∈ range k, coefficient p q x t j e) atTop
      (𝓝 (curve p q x e t)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have zero := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).comp (tendsto_add_atTop_nat 1)
  have lim := zero.mul_const (4 * total p q x)
  rw [zero_mul] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) lim
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact estimate off one small q k

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveTaylor
