import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Evaluation
import Max.Arithmetic.PerturbedBinomialInterpolation

/-! Specialization of the integral determinant at a positive p-adic depth. -/

namespace Max.Arithmetic.PadicInterpolationDeterminant

open scoped BigOperators Padic PowerSeries
open PowerSeries InterpolationBinomial InterpolationJetRank InterpolationDegreeWeight
open PerturbedBinomialInterpolation

set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime]

local instance : IsLinearTopology ℤ_[p] ℤ_[p] := by
  apply IsLinearTopology.mk_of_hasBasis ℤ_[p]
    (s := fun n : ℕ => Ideal.span {(p : ℤ_[p]) ^ n}) (p := fun _ => True)
  refine Metric.nhds_basis_ball.to_hasBasis ?_ ?_
  · intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨n, trivial, fun x hx => ?_⟩
    have hx' := (PadicInt.norm_le_pow_iff_mem_span_pow x n).2 hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx'.trans_lt hn
  · intro n _
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) :=
      zpow_pos (by exact_mod_cast hp.1.pos) _
    refine ⟨_, hpos, fun x hx => ?_⟩
    apply (PadicInt.norm_le_pow_iff_mem_span_pow x n).1
    exact (show ‖x‖ < _ by simpa only [Metric.mem_ball, dist_zero_right] using hx).le

private theorem hasEval_depth {s : ℕ} (hs : 0 < s) :
    HasEval ((p : ℤ_[p]) ^ s) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [norm_pow, PadicInt.norm_p]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (Nat.ne_of_gt hs)

/-- The binomial power of the principal unit `1 + p^s b`. -/
noncomputable def principalPower {s : ℕ} (hs : 0 < s) (b z : ℤ_[p]) : ℤ_[p] :=
  aeval (hasEval_depth hs) (deformation b z)

theorem principalPower_eq_tsum {s : ℕ} (hs : 0 < s) (b z : ℤ_[p]) :
    principalPower hs b z = ∑' n : ℕ, Ring.choose z n * ((p : ℤ_[p]) ^ s * b) ^ n := by
  rw [principalPower, aeval_eq_sum]
  congr with n
  simp [coeff_deformation, mul_pow, mul_comm, mul_left_comm, mul_assoc]

private theorem eval_X {s : ℕ} (hs : 0 < s) :
    aeval (R := ℤ_[p]) (hasEval_depth hs) X = (p : ℤ_[p]) ^ s := by
  rw [← Polynomial.coe_X, aeval_coe, Polynomial.aeval_X]

private theorem eval_C {s : ℕ} (hs : 0 < s) (b : ℤ_[p]) :
    aeval (hasEval_depth hs) (C b) = b := by
  rw [← Polynomial.coe_C, aeval_coe, Polynomial.aeval_C, Algebra.algebraMap_self_apply]

theorem principalPower_natCast {s : ℕ} (hs : 0 < s) (b : ℤ_[p]) (n : ℕ) :
    principalPower hs b n = (1 + (p : ℤ_[p]) ^ s * b) ^ n := by
  rw [principalPower, deformation_natCast]
  rw [map_pow, map_add, map_one, map_mul, eval_C hs, eval_X hs, mul_comm]

/-- First-order expansion with an integral remainder, including at two. -/
theorem principalPower_linear {s : ℕ} (hs : 0 < s) (b z : ℤ_[p]) :
    ∃ r : ℤ_[p], principalPower hs b z = 1 + (p : ℤ_[p]) ^ s * (b * z + p ^ s * r) := by
  obtain ⟨r, hr⟩ := dvd_sub_binomial_sum b z 2
  refine ⟨aeval (hasEval_depth hs) r, ?_⟩
  rw [sub_eq_iff_eq_add] at hr
  rw [principalPower, hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Ring.choose_zero_right, Ring.choose_one_right, map_add, map_mul, map_pow,
    eval_C (p := p) hs, eval_X (p := p) hs, map_one, map_zero]
  ring

/-- The perturbed minor bound at depth `s`. Perturbations may be any entries
divisible by `p^(s*(K*L-1))`. The row-weight correction uses the selected rows. -/
theorem pow_dvd_padic_det
    {ι : Type} [Fintype ι] [DecidableEq ι] (K L : ℕ) {s : ℕ} (hs : 0 < s)
    (b₁ b₂ : ℤ_[p]) (rows : ι → Row K L) (x y : ι → ℤ_[p]) (E : Matrix ι ι ℤ_[p])
    (hE : ∀ i j, (p : ℤ_[p]) ^ (s * (K * L - 1)) ∣ E i j) :
    (p : ℤ_[p]) ^ (s * (weight (rankCount K L) (K * L - 1) (Fintype.card ι) -
        ∑ i, rowDegree (rows i))) ∣
      (Matrix.of fun i j => ((y j) ^ (rows i).1.val * (x j) ^ (rows i).2.1.val) *
        (principalPower hs b₁ (((rows i).2.2.val : ℤ_[p]) * x j) *
          principalPower hs b₂ (((rows i).2.2.val : ℤ_[p]) * y j)) + E i j).det := by
  let ev := (aeval (R := ℤ_[p]) (hasEval_depth (p := p) hs)).toRingHom
  choose e he using hE
  have h := PerturbedBinomialInterpolation.pow_dvd_det
    (PadicInt.Coe.ringHom (p := p)) Subtype.coe_injective K L (K * L - 1) le_rfl b₁ b₂
    rows x y (fun j i => C (e i j))
  have h' := map_dvd ev h
  have hX : ev X = (p : ℤ_[p]) ^ s := eval_X hs
  rw [map_pow, hX, ← pow_mul, RingHom.map_det] at h'
  have hmat : ev.mapMatrix (Matrix.of fun i j => entry b₁ b₂ (x j) (y j) (rows i) +
        X ^ (K * L - 1) * C (e i j)) =
      Matrix.of (fun i j => ((y j) ^ (rows i).1.val * (x j) ^ (rows i).2.1.val) *
        (principalPower hs b₁ (((rows i).2.2.val : ℤ_[p]) * x j) *
          principalPower hs b₂ (((rows i).2.2.val : ℤ_[p]) * y j)) + E i j) := by
    ext1 i j
    change aeval (hasEval_depth (p := p) hs)
      (entry b₁ b₂ (x j) (y j) (rows i) + X ^ (K * L - 1) * C (e i j)) = _
    rw [Matrix.of_apply, he i j, pow_mul]
    simp only [entry, principalPower, map_add, map_mul, map_pow,
      eval_X (p := p) hs, eval_C (p := p) hs]
  rwa [hmat] at h'

end Max.Arithmetic.PadicInterpolationDeterminant
