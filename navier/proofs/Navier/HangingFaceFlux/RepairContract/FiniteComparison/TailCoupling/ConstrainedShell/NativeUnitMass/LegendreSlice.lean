import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.CoarseSlice
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalTerminal
import Mathlib.Data.Nat.Choose.Central

/-! The highest horizontal Legendre coefficients of the two velocity components have a single
endpoint-zero tangential profile. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.LegendreSlice

open Finset Polynomial PhysicalRTk PhysicalRTk.Analytic RangeCertificate CoarseSlice

noncomputable section

private theorem rk_ne {c : RectangularSweep.Cell} (hc : c ≠ 0) : 0 ≠ rk c := by
  fin_cases c <;> first | contradiction | decide

private theorem modeCoeff_above {n b : ℕ} (h : n < b) : modeCoeff n b = 0 := by
  simp [modeCoeff, show ¬ b < n+1 by omega]

private theorem modeCoeff_diagonal (n : ℕ) : (modeCoeff n n : ℝ) = n.centralBinom := by
  simp [modeCoeff, legendreCoeff, Nat.centralBinom, two_mul, ← mul_assoc, ← mul_pow]

private theorem modes (c : ℕ) (a b k : ℕ) (hc : c<2) (ha : a<k+2) (hb : b<k+2) (x : Slot k → ℝ) :
    coefficient x c a b = ∑ d : Component k,
      (if c=componentNumber d then ((modeCoeff (degrees d).1 a * modeCoeff (degrees d).2 b : ℚ):ℝ)
        else 0) * x (0,d) := by
  unfold coefficient
  rw [Fintype.sum_prod_type, sum_eq_single (0 : RectangularSweep.Cell)]
  · apply sum_congr rfl
    intro d _
    rw [fc_conversion (0,d) (r := 0) (by decide) hc ha hb]
    by_cases h : c=componentNumber d <;> simp [h, show rk 0 = 0 by decide]
  · intro d _ hd
    apply sum_eq_zero
    intro j _
    rw [fc_conversion (d,j) (r := 0) (by decide) hc ha hb]
    simp [rk_ne hd]
  · simp

private theorem last_only (n : ℕ) (f : Fin (n+1) → ℝ) :
    (∑ i : Fin (n+1), (modeCoeff i n : ℝ) * f i) = (n.centralBinom:ℝ) * f (Fin.last n) := by
  rw [sum_eq_single (Fin.last n)]
  · rw [Fin.val_last,modeCoeff_diagonal]
  · intro i _ hi
    rw [modeCoeff_above (show i.val < n by
      by_contra hn
      exact hi (Fin.ext (by simp; omega)))]
    simp
  · simp

theorem coefficient_X {k : ℕ} (x : Slot k → ℝ) (b : ℕ) (hb : b<k+2) :
    coefficient x 0 (k+1) b = ((k+1).centralBinom:ℝ) *
      ∑ j : Fin (k+1), (modeCoeff j b:ℝ) * x (0,.inl (Fin.last (k+1),j)) := by
  rw [modes 0 (k+1) b k (by decide) (by omega) hb, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, componentNumber, degrees, Nat.zero_ne_one, if_true, if_false,
    Rat.cast_mul, zero_mul, sum_const_zero, add_zero, mul_assoc, ← mul_sum]
  exact last_only _ _

theorem coefficient_Y {k : ℕ} (x : Slot k → ℝ) (b : ℕ) (hb : b<k+2) :
    coefficient x 1 k b = (k.centralBinom:ℝ) *
      ∑ j : Fin (k+2), (modeCoeff j b:ℝ) * x (0,.inr (Fin.last k,j)) := by
  rw [modes 1 k b k (by decide) (by omega) hb, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, componentNumber, degrees, Nat.one_ne_zero, if_true, if_false,
    Rat.cast_mul, zero_mul, sum_const_zero, zero_add, mul_assoc, ← mul_sum]
  exact last_only _ _

private theorem increasing_coeff (i b : ℕ) : (Strip.increasingMode i).coeff b = (modeCoeff i b:ℝ) := by
  have he : Strip.increasingMode i = ((-1:ℝ)^i) • (legendre i).map (algebraMap ℚ ℝ) := by
    simp [Strip.increasingMode, EndpointRecovery.mode, EndpointRecovery.rescale, smul_eq_C_mul]
  rw [he, coeff_smul, smul_eq_mul, coeff_map, legendre_eq_dense, coeff_dense]
  by_cases h : b < i+1 <;> simp [modeCoeff, h]

def series {m : ℕ} (f : Fin m → ℝ) : ℝ[X] := ∑ j, f j • Strip.increasingMode j

private theorem series_coeff {m : ℕ} (f : Fin m → ℝ) (b : ℕ) :
    (series f).coeff b = ∑ j : Fin m, (modeCoeff j b:ℝ) * f j := by
  simp [series, increasing_coeff, smul_eq_mul, mul_comm]

private theorem series_coeff_above {m b : ℕ} (f : Fin m → ℝ) (hb : m≤b) : (series f).coeff b=0 := by
  rw [series_coeff]
  exact sum_eq_zero fun j _ => by rw [modeCoeff_above (show j.val < b by omega)]; simp

theorem series_natDegree_le {m : ℕ} (f : Fin (m+1) → ℝ) : (series f).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h => series_coeff_above _ h

theorem series_zero {m : ℕ} {f : Fin m → ℝ} (hf : series f=0) : f=0 := by
  classical
  by_contra h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let S := univ.filter fun i => f i ≠ 0
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := S.max' hn
  have hj : f j ≠ 0 := (mem_filter.mp (S.max'_mem hn)).2
  have eq := congrArg (fun q : ℝ[X] => q.coeff j) hf
  simp only [series_coeff, coeff_zero] at eq
  rw [sum_eq_single j] at eq
  · rw [modeCoeff_diagonal] at eq
    exact (mul_ne_zero (by exact_mod_cast Nat.centralBinom_ne_zero j.val) hj) eq
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with hlt | hgt
    · rw [modeCoeff_above hlt]; simp
    · have hz : f l = 0 := by
        by_contra hne
        exact (not_le_of_gt hgt) (S.le_max' l (mem_filter.mpr ⟨mem_univ _,hne⟩))
      rw [hz,mul_zero]
  · simp

def horizontal {k : ℕ} (x : Slot k → ℝ) : ℝ[X] := series fun j => x (0,.inl (Fin.last (k+1),j))
def vertical {k : ℕ} (x : Slot k → ℝ) : ℝ[X] := series fun j => x (0,.inr (Fin.last k,j))

private theorem topX_eq {k : ℕ} (x : Slot k → ℝ) :
    Xtop x = ((k+1).centralBinom:ℝ) • horizontal x := by
  ext b
  rw [Xtop_coeff, coeff_smul, smul_eq_mul, horizontal]
  by_cases hb : b<k+1
  · rw [if_pos hb, coefficient_X x b (by omega), series_coeff]
  · rw [if_neg hb, series_coeff_above _ (by omega),mul_zero]

private theorem topY_eq {k : ℕ} (x : Slot k → ℝ) :
    Ytop x = (k.centralBinom:ℝ) • vertical x := by
  ext b
  rw [Ytop_coeff, coeff_smul, smul_eq_mul, vertical]
  by_cases hb : b<k+2
  · rw [if_pos hb, coefficient_Y x b hb, series_coeff]
  · rw [if_neg hb, series_coeff_above _ (by omega),mul_zero]

/-- Each actual weak-native field has precisely this endpoint-zero relation between its
two coarse terminal Legendre strips. -/
theorem native_legendre_slice {k : ℕ} {x : Slot k → ℝ} (hz : evaluate k x ∈ RectangularSweep.RT0Weak.weakKernel) :
    (vertical x).derivative = -(2*(2*(k:ℝ)+1)) • horizontal x ∧
      (vertical x).eval 0=0 ∧ (vertical x).eval 1=0 := by
  obtain ⟨hd,h₀,h₁⟩ := native_polynomial_slice hz
  rw [topX_eq, topY_eq, derivative_smul, smul_smul] at hd
  have hn : (k.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have hr : ((k:ℝ)+1)*((k+1).centralBinom:ℝ) = 2*(2*(k:ℝ)+1)*(k.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  constructor
  · have he := congrArg (fun q : ℝ[X] => (k.centralBinom:ℝ)⁻¹ • q) hd
    simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul,
      show (k.centralBinom:ℝ)⁻¹ * (-((k:ℝ)+1) * ((k+1).centralBinom:ℝ)) =
        -(2*(2*(k:ℝ)+1)) by rw [neg_mul, hr]; field_simp] using he
  · simpa only [topY_eq, eval_smul, smul_eq_mul, mul_eq_zero, or_iff_right hn] using And.intro h₀ h₁

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeUnitMass.LegendreSlice
