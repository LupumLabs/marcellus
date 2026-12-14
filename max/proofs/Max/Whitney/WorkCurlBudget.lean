import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact signed work and curl budgets over an ordered field.

Use a physical curl metric on the curl coordinates or a positive semidefinite
pullback Gram on the target coefficients. The same arithmetic works over
rationals for replay and over reals for physical fields.
-/

namespace Max.WorkCurlBudget

set_option autoImplicit false

open LinearMap (BilinForm)
open LinearMap.BilinForm (add_left add_right smul_left smul_right sub_left sub_right)

variable {R V W X : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]

/-- Squared curl energy when evaluated on curl coordinates. -/
def energy (B : BilinForm R X) (x : X) : R := B x x

/-- The dual curl pairing agrees with the signed work multiplier on every
target coordinate direction, including the curl kernel. -/
def Equilibrated (B : BilinForm R X) (C : V →ₗ[R] X) (T : V →ₗ[R] W)
    (r : X) (y : W →ₗ[R] R) : Prop :=
  ∀ w, B r (C w) = y (T w)

variable {B : BilinForm R X} {C : V →ₗ[R] X} {T : V →ₗ[R] W}
  {r : X} {y : W →ₗ[R] R} {b : W} {v : V} {τ : R}

/-- Checking every column of the adjoint equation suffices in a declared basis. -/
theorem equilibrated_iff_on_basis {ι : Type*} (basis : Module.Basis ι R V) :
    Equilibrated B C T r y ↔ ∀ i, B r (C (basis i)) = y (T (basis i)) := by
  refine ⟨fun h i => h (basis i), fun h w => ?_⟩
  have eq : (B r).comp C = y.comp T := basis.ext h
  exact DFunLike.congr_fun eq w

/-- The adjoint annihilates work on the entire curl kernel. -/
theorem equilibrated_annihilates_kernel (eq : Equilibrated B C T r y) {k : V}
    (hk : k ∈ LinearMap.ker C) : y (T k) = 0 := by
  rw [← eq k, LinearMap.mem_ker.mp hk, map_zero]

/-- Denominator-free gap of a work-feasible target and an equilibrated witness. -/
theorem gap_identity (hB : B.IsSymm) (eq : Equilibrated B C T r y) (hv : T v = b) :
    energy B (energy B r • C v - y b • r) =
      energy B r * (energy B r * energy B (C v) - (y b) ^ 2) := by
  have hp : B r (C v) = y b := hv ▸ eq v
  simp only [energy, sub_left, sub_right, smul_left, smul_right, ← hB.eq r (C v), hp]
  ring

/-- Zero gap is exactly equality of the lower and upper products when the
witness energy is positive. -/
theorem gap_zero_iff_matching [LinearOrder R] (hB : B.IsSymm)
    (eq : Equilibrated B C T r y) (hv : T v = b) (positive : 0 < energy B r) :
    energy B (energy B r • C v - y b • r) = 0 ↔
      (y b) ^ 2 = energy B r * energy B (C v) := by
  rw [gap_identity hB eq hv, mul_eq_zero, or_iff_right (ne_of_gt positive), sub_eq_zero]
  exact eq_comm

/-- The feasible witness supplies the upper bound, including equality at the budget. -/
theorem admits_budget [LinearOrder R] (hv : T v = b) (bound : energy B (C v) ≤ τ ^ 2) :
    ∃ w, T w = b ∧ energy B (C w) ≤ τ ^ 2 :=
  ⟨v, hv, bound⟩

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A semidefinite form can have a nonzero witness of zero energy. Such a
witness gives zero pairing on the whole target work range. -/
theorem zero_energy_annihilates_work (hB : B.IsPosSemidef) (eq : Equilibrated B C T r y)
    (zero : energy B r = 0) (w : V) : y (T w) = 0 := by
  have hr := (B.apply_apply_same_eq_zero_iff hB.isNonneg.nonneg
    (LinearMap.BilinForm.isSymm_iff.mp hB.isSymm)).mp zero
  rw [← eq w, LinearMap.mem_ker.mp hr, LinearMap.zero_apply]

/-- In the zero-energy case a nonzero right-hand-side pairing proves work
infeasibility. A feasible target forces the pairing to vanish. -/
theorem work_infeasible_of_zero_energy (hB : B.IsPosSemidef) (eq : Equilibrated B C T r y)
    (zero : energy B r = 0) (pairing : y b ≠ 0) : ¬ ∃ w, T w = b := by
  rintro ⟨w, hw⟩
  apply pairing
  rw [← hw, zero_energy_annihilates_work hB eq zero]

/-- The product lower bound holds even when the witness has zero energy. -/
theorem pairing_sq_le_energy (hB : B.IsPosSemidef) (r x : X) :
    (B r x) ^ 2 ≤ energy B r * energy B x :=
  B.apply_sq_le_of_symm hB.isNonneg.nonneg (LinearMap.BilinForm.isSymm_iff.mp hB.isSymm) r x

theorem lower_product (hB : B.IsPosSemidef) (eq : Equilibrated B C T r y)
    (hv : T v = b) : (y b) ^ 2 ≤ energy B r * energy B (C v) := by
  rw [← hv, ← eq v]
  exact pairing_sq_le_energy hB r (C v)

/-- A positive witness energy permits a quotient lower bound. -/
theorem lower_bound (hB : B.IsPosSemidef) (eq : Equilibrated B C T r y)
    (hv : T v = b) (positive : 0 < energy B r) :
    (y b) ^ 2 / energy B r ≤ energy B (C v) := by
  rw [div_le_iff₀ positive, mul_comm]
  exact lower_product hB eq hv

/-- A strict product comparison rules out the budget for every work-feasible
field, with the threshold represented by its square. -/
theorem violates_budget (hB : B.IsPosSemidef) (eq : Equilibrated B C T r y)
    (positive : 0 < energy B r)
    (strict : τ ^ 2 * energy B r < (y b) ^ 2) (hv : T v = b) :
    τ ^ 2 < energy B (C v) := by
  apply lt_of_mul_lt_mul_right _ positive.le
  exact strict.trans_le (by simpa only [mul_comm (energy B r)] using lower_product hB eq hv)

/-- Equality of the products certifies attainment of the sharp squared minimum.
The set contains the energy of every realization of all original work rows. -/
theorem least_energy_of_matching_bounds (hB : B.IsPosSemidef)
    (eq : Equilibrated B C T r y) (hv : T v = b) (positive : 0 < energy B r)
    (matched : (y b) ^ 2 = energy B r * energy B (C v)) :
    IsLeast {e : R | ∃ w, T w = b ∧ energy B (C w) = e} ((y b) ^ 2 / energy B r) := by
  refine ⟨⟨v, hv, ?_⟩, ?_⟩
  · symm
    exact (div_eq_iff (ne_of_gt positive)).2 (by simpa only [mul_comm (energy B r)] using matched)
  · rintro e ⟨w, hw, rfl⟩
    exact lower_bound hB eq hw positive

/-- For a nondegenerate physical metric on the curl space, the zero budget is
equivalent to exact work realization in the curl kernel. -/
theorem zero_budget_iff_kernel (hB : B.IsPosSemidef) (metric : B.Nondegenerate) :
    (∃ w, T w = b ∧ energy B (C w) ≤ 0) ↔ ∃ k ∈ LinearMap.ker C, T k = b := by
  have zero_iff := (B.nondegenerate_iff hB.isNonneg.nonneg
    (LinearMap.BilinForm.isSymm_iff.mp hB.isSymm)).mp metric
  constructor
  · rintro ⟨w, hw, hu⟩
    have hzero : energy B (C w) = 0 := le_antisymm hu (hB.isNonneg.nonneg _)
    exact ⟨w, LinearMap.mem_ker.mpr ((zero_iff _).mp hzero), hw⟩
  · rintro ⟨k, hk, hw⟩
    exact ⟨k, hw, by simp [energy, LinearMap.mem_ker.mp hk]⟩

/-- A bound on the residual on one component extends to its sum with a curl
kernel component only when the kernel work pairing is also accounted for. -/
theorem residual_with_kernel_allowance {u k : V} {ρ δ : R}
    (hk : k ∈ LinearMap.ker C) (hu : |y (T u) - B r (C u)| ≤ ρ)
    (leakage : |y (T k)| ≤ δ) :
    |y (T (u + k)) - B r (C (u + k))| ≤ ρ + δ := by
  rw [map_add C, LinearMap.mem_ker.mp hk, add_zero, map_add T, map_add y, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hu leakage)

/-- A certified absolute residual allowance on feasible fields yields a
division-free lower bound, with the pairing reduced by that allowance. -/
theorem lower_product_with_residual (hB : B.IsPosSemidef) {δ : R}
    (hv : T v = b) (residual : |y (T v) - B r (C v)| ≤ δ) :
    (max 0 (|y b| - δ)) ^ 2 ≤ energy B r * energy B (C v) := by
  have hs : |y b| ≤ |B r (C v)| + δ := by
    calc
      |y b| = |y (T v) - B r (C v) + B r (C v)| := by rw [sub_add_cancel, hv]
      _ ≤ |y (T v) - B r (C v)| + |B r (C v)| := abs_add_le _ _
      _ ≤ |B r (C v)| + δ := by rw [add_comm]; exact add_le_add_right residual _
  have hmax : max 0 (|y b| - δ) ≤ |B r (C v)| :=
    max_le (abs_nonneg _) ((sub_le_iff_le_add).mpr hs)
  have hsq := (sq_le_sq₀ (le_max_left 0 _) (abs_nonneg (B r (C v)))).mpr hmax
  exact (by simpa only [sq_abs] using hsq : (max 0 (|y b| - δ)) ^ 2 ≤ (B r (C v)) ^ 2)
    |>.trans (pairing_sq_le_energy hB r (C v))

/-- A certified residual allowance may be checked only for fields within the
proposed budget. This admits a bound depending on that budget, for example
one from a curl-dual error bound and a separate kernel amplitude bound. -/
theorem violates_budget_with_residual (hB : B.IsPosSemidef) {δ : R}
    (residual : ∀ w, T w = b → energy B (C w) ≤ τ ^ 2 →
      |y (T w) - B r (C w)| ≤ δ)
    (strict : τ ^ 2 * energy B r < (max 0 (|y b| - δ)) ^ 2)
    (hv : T v = b) : τ ^ 2 < energy B (C v) := by
  apply lt_of_not_ge
  intro bounded
  have hlower := lower_product_with_residual hB hv (residual v hv bounded)
  have hcap : energy B r * energy B (C v) ≤ τ ^ 2 * energy B r := by
    rw [mul_comm (energy B r)]
    exact mul_le_mul_of_nonneg_right bounded (hB.isNonneg.nonneg r)
  exact (not_lt_of_ge (hlower.trans hcap)) strict

section RealInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The abstraction specializes to the ordinary physical squared norm. -/
theorem inner_energy_eq_norm_sq (x : H) : energy (innerₗ H) x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

theorem inner_metric_posSemidef : LinearMap.BilinForm.IsPosSemidef (innerₗ H) :=
  LinearMap.BilinForm.isPosSemidef_iff.mpr (isPosSemidef_inner (E := H))

theorem inner_budget_iff_sq {τ : ℝ} (nonnegative : 0 ≤ τ) (x : H) :
    ‖x‖ ≤ τ ↔ energy (innerₗ H) x ≤ τ ^ 2 := by
  rw [inner_energy_eq_norm_sq, sq_le_sq₀ (norm_nonneg x) nonnegative]

end RealInnerProduct

namespace KernelLeakage

/-- Curl sees just the first coordinate. -/
def curl : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ

/-- The perturbation adds a small work response on the curl kernel. -/
def work (η : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ := curl + η • LinearMap.snd ℚ ℚ ℚ

/-- With multiplier and curl witness both one, this unchecked strict product
test predicts violation at curl budget 1/2, yet exact work admits zero curl.
The residual is at most ε times the absolute kernel coordinate. -/
theorem arbitrarily_small_kernel_leakage {ε : ℚ} (positive : 0 < ε) :
    ∃ η : ℚ, 0 < η ∧ η < ε ∧
      (∀ w : ℚ × ℚ, |work η w - curl w| ≤ ε * |w.2|) ∧
      work η (0, 1) - curl (0, 1) = η ∧
      (∃ w, work η w = 1 ∧ curl w = 0) ∧
      (1 / 2 : ℚ) ^ 2 * energy (LinearMap.mul ℚ ℚ) 1 <
        ((LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1) ^ 2 := by
  let η := ε / 2
  have hη : 0 < η := div_pos positive (by norm_num)
  have hsmall : η < ε := div_lt_self positive (by norm_num)
  refine ⟨η, hη, hsmall, ?_, ?_, ?_, ?_⟩
  · intro w
    change |w.1 + η * w.2 - w.1| ≤ ε * |w.2|
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg _)
  · change (0 : ℚ) + η * 1 - 0 = η
    simp
  · refine ⟨(0, η⁻¹), ?_, rfl⟩
    change 0 + η * η⁻¹ = 1
    simp [hη.ne']
  · norm_num [energy]

end KernelLeakage

namespace RawAxialBipyramid

/-! Finite coordinate replay of the calibration at source split 1/3 and target
split 2/3, with the two raw axial probes. The recorded matrix and work data
come from exact Whitney integration in the supplied bipyramid replay. -/

abbrev Target (F : Type*) := Fin 5 → F

variable (F : Type*) [Field F]

private abbrev coordinate (i : Fin 5) : Target F →ₗ[F] F :=
  LinearMap.proj (R := F) (φ := fun _ : Fin 5 => F) i

private def edgeDifference (i j : Fin 5) : Target F →ₗ[F] F :=
  coordinate F i - coordinate F j

private def edgePair (i j : Fin 5) : BilinForm F (Target F) :=
  (LinearMap.mul F F).compl₁₂ (edgeDifference F i j) (edgeDifference F i j)

@[simp] private theorem edgePair_apply (i j : Fin 5) (x y : Target F) :
    edgePair F i j x y = (x i - x j) * (y i - y j) := rfl

/-- The physical pullback Gram is represented as a sum of weighted edge differences. -/
def curlGram : BilinForm F (Target F) :=
  (2 : F) • edgePair F 0 2 + (2 : F) • edgePair F 0 3 + (2 : F) • edgePair F 0 4 +
    (4 : F) • edgePair F 1 2 + (4 : F) • edgePair F 1 3 + (4 : F) • edgePair F 1 4 +
    (3 / 2 : F) • edgePair F 2 3

/-- The entries in the returned exact curl Gram at target split 2/3. -/
def reportedGram : Fin 5 → Fin 5 → F :=
  ![![6, 0, -2, -2, -2], ![0, 12, -4, -4, -4], ![-2, -4, 15 / 2, -3 / 2, 0],
    ![-2, -4, -3 / 2, 15 / 2, 0], ![-2, -4, 0, 0, 6]]

/-- The two axial rows of the assembled target mass matrix. -/
def work : Target F →ₗ[F] F × F :=
  LinearMap.prod
    ((11 / 48 : F) • coordinate F 0 + (47 / 720 : F) • coordinate F 2 +
      (47 / 720 : F) • coordinate F 3 + (7 / 90 : F) • coordinate F 4)
    ((79 / 120 : F) • coordinate F 1 + (2 / 9 : F) • coordinate F 2 +
      (2 / 9 : F) • coordinate F 3 + (49 / 180 : F) • coordinate F 4)

/-- All vectors use the original edge and work row ordering. -/
def rhs : F × F := (19 / 32, 11 / 16)

def multiplier : F × F →ₗ[F] F :=
  (11 / 8 : F) • LinearMap.fst F F F - (7 / 16 : F) • LinearMap.snd F F F

def lift : Target F := ![0, -1763 / 23040, -301 / 5760, -301 / 5760, -611 / 11520]

def primal : Target F :=
  ![57375 / 30086, 156045 / 691978, 524985 / 691978, 524985 / 691978, 513105 / 691978]

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem gram_matches_reported (i j : Fin 5) :
    curlGram F (Pi.basisFun F (Fin 5) i) (Pi.basisFun F (Fin 5) j) = reportedGram F i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [curlGram, reportedGram, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff, Matrix.cons_val]

private theorem weighted_edge_posSemidef (i j : Fin 5) {m : F} (hm : 0 ≤ m) :
    (m • edgePair F i j).IsPosSemidef := by
  have posSemidef : (edgePair F i j).IsPosSemidef := by
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
    · simp [mul_comm]
    · simpa only [edgePair_apply] using mul_self_nonneg (x i - x j)
  exact posSemidef.smul hm

theorem curlGram_posSemidef : (curlGram F).IsPosSemidef := by
  unfold curlGram
  repeat' apply LinearMap.BilinForm.IsPosSemidef.add
  all_goals exact weighted_edge_posSemidef F _ _ (by norm_num)

theorem equilibrium :
    Equilibrated (curlGram F) LinearMap.id (work F) (lift F) (multiplier F) := by
  apply (equilibrated_iff_on_basis (Pi.basisFun F (Fin 5))).mpr
  intro i
  fin_cases i <;>
    norm_num [curlGram, work, lift, multiplier, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

theorem primal_work : work F (primal F) = rhs F := by
  norm_num [work, primal, rhs, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

theorem lift_energy : energy (curlGram F) (lift F) = 345989 / 14745600 := by
  norm_num [energy, curlGram, lift, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

theorem primal_energy : energy (curlGram F) (primal F) = 3920400 / 345989 := by
  norm_num [energy, curlGram, primal, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

theorem signed_pairing : multiplier F (rhs F) = 33 / 64 := by
  norm_num [multiplier, rhs]

/-- The same exact coordinate proof gives the attained minimum over rational
or real target coefficients. -/
theorem minimum :
    IsLeast {e : F | ∃ w, work F w = rhs F ∧ energy (curlGram F) w = e}
      (3920400 / 345989) := by
  have positive : 0 < energy (curlGram F) (lift F) := by rw [lift_energy]; norm_num
  have matching : (multiplier F (rhs F)) ^ 2 =
      energy (curlGram F) (lift F) * energy (curlGram F) (primal F) := by
    rw [signed_pairing, lift_energy, primal_energy]
    norm_num
  have quotient : (multiplier F (rhs F)) ^ 2 / energy (curlGram F) (lift F) =
      3920400 / 345989 := by rw [signed_pairing, lift_energy]; norm_num
  rw [← quotient]
  simpa only [LinearMap.id_apply] using
    least_energy_of_matching_bounds (curlGram_posSemidef F) (equilibrium F)
      (primal_work F) positive matching

end RawAxialBipyramid

end Max.WorkCurlBudget
