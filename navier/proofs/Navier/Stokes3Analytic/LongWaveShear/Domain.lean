import Navier.Stokes3Analytic.LongWaveShear.Velocity
import Navier.Stokes3Analytic.Energy
import Navier.Stokes3Analytic.Moment
import Navier.Stokes3Analytic.Momentum

/-! The velocity-domain sums over the full Fourier lattice of the repeated cube. -/

namespace Navier.Stokes3Analytic.LongWaveShear

noncomputable section

private def positiveMode (m : ℤ) : Mode := ![1, m, 0]

private theorem positiveMode_injective : Function.Injective positiveMode := by
  intro m j h
  exact congrFun h 1

theorem repeatedKappa_sq_positive (M : ℕ) (hM : 0 < M) (l : Mode)
    (hl : l 0 = 1 ∧ l 2 = 0) :
    ‖kappa (repeatedLengths M hM) l‖ ^ 2 = laplaceSymbol (1 / (M : ℝ)) (l 1) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, repeatedKappa_first,
    repeatedKappa_second, repeatedKappa_third, hl.1, hl.2]
  norm_num [laplaceSymbol, add_comm]

theorem StreamEigenmode.repeated_positiveSector_h2 {M : ℕ} {lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (hM : 0 < M) :
    Summable fun l : Mode => ‖kappa (repeatedLengths M hM) l‖ ^ 4 *
      ‖positiveSector (1 / (M : ℝ)) phi l‖ ^ 2 := by
  let a : ℝ := 1 / M
  let L := repeatedLengths M hM
  let f : Mode → ℝ := fun l => ‖kappa L l‖ ^ 4 * ‖positiveSector a phi l‖ ^ 2
  change Summable f
  have hs : Summable (f ∘ positiveMode) := by
    refine h.velocity_h2.congr fun m => ?_
    have hm : positiveMode m 0 = 1 ∧ positiveMode m 2 = 0 := ⟨rfl, rfl⟩
    have hκ : ‖kappa L (positiveMode m)‖ ^ 4 = laplaceSymbol a m ^ 2 := by
      calc
        _ = (‖kappa L (positiveMode m)‖ ^ 2) ^ 2 := by ring
        _ = _ := by
          rw [repeatedKappa_sq_positive M hM (positiveMode m) hm]
          rfl
    change laplaceSymbol a m ^ 2 * ‖velocity a phi m‖ ^ 2 =
      ‖kappa L (positiveMode m)‖ ^ 4 * ‖positiveSector a phi (positiveMode m)‖ ^ 2
    rw [hκ, positiveSector, if_pos hm]
    rfl
  refine (Function.Injective.summable_iff positiveMode_injective ?_).mp hs
  intro l hl
  have hzero : ¬(l 0 = 1 ∧ l 2 = 0) := by
    intro hpos
    apply hl
    refine ⟨l 1, ?_⟩
    funext i
    fin_cases i
    · exact hpos.1.symm
    · rfl
    · exact hpos.2.symm
  simp [f, positiveSector, hzero]

private theorem realSector_norm_sq_le (a : ℝ) (phi : ℤ → ℝ) (l : Mode) :
    ‖realSector a phi l‖ ^ 2 ≤
      ‖positiveSector a phi l‖ ^ 2 + ‖positiveSector a phi (-l)‖ ^ 2 := by
  let z := positiveSector a phi
  have hr : realSector a phi l = (1 / 2 : ℂ) • (z l + Energy.conjVec (z (-l))) := by
    ext i
    simp [realSector, z, Energy.conjVec]
    ring
  have hn : ‖realSector a phi l‖ ≤ (‖z l‖ + ‖z (-l)‖) / 2 := by
    have hc : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      change ‖(1 : ℂ) / ((2 : ℕ) : ℂ)‖ = _
      simp
    rw [hr, norm_smul, hc]
    have ht := norm_add_le (z l) (Energy.conjVec (z (-l)))
    rw [Energy.norm_conjVec] at ht
    linarith
  calc
    _ ≤ ((‖z l‖ + ‖z (-l)‖) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ _ := by
      change _ ≤ ‖z l‖ ^ 2 + ‖z (-l)‖ ^ 2
      nlinarith [sq_nonneg (‖z l‖ - ‖z (-l)‖), sq_nonneg ‖z l‖, sq_nonneg ‖z (-l)‖]

/-- The two conjugate sectors together have finite velocity `H²` on the full lattice. -/
theorem StreamEigenmode.repeated_realSector_h2 {M : ℕ} {lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (hM : 0 < M) :
    Summable fun l : Mode => ‖kappa (repeatedLengths M hM) l‖ ^ 4 *
      ‖realSector (1 / (M : ℝ)) phi l‖ ^ 2 := by
  let a : ℝ := 1 / M
  let L := repeatedLengths M hM
  let z := positiveSector a phi
  have hp : Summable fun l : Mode => ‖kappa L l‖ ^ 4 * ‖z l‖ ^ 2 :=
    h.repeated_positiveSector_h2 hM
  have hn : Summable fun l : Mode => ‖kappa L (-l)‖ ^ 4 * ‖z (-l)‖ ^ 2 :=
    hp.comp_injective neg_injective
  simp only [kappa_neg, norm_neg] at hn
  apply (hp.add hn).of_nonneg_of_le (fun _ => by positivity)
  intro l
  change ‖kappa L l‖ ^ 4 * ‖realSector a phi l‖ ^ 2 ≤
    ‖kappa L l‖ ^ 4 * ‖z l‖ ^ 2 + ‖kappa L l‖ ^ 4 * ‖z (-l)‖ ^ 2
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (realSector_norm_sq_le a phi l) (by positivity)

private theorem repeated_gap (M : ℕ) (hM : 0 < M) {l : Mode} (hl : l ≠ 0) :
    1 / (M : ℝ) ≤ ‖kappa (repeatedLengths M hM) l‖ := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hM)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hmax : 2 * Real.pi ≤ 2 * Real.pi * (M : ℝ) :=
    le_mul_of_one_le_right hπ.le hM'
  have hg := Moment.gap_full (repeatedLengths M hM) hl
  change 2 * Real.pi / max (2 * Real.pi * (M : ℝ)) (max (2 * Real.pi) (2 * Real.pi)) ≤ _ at hg
  rw [max_self, max_eq_left hmax] at hg
  calc
    1 / (M : ℝ) = 2 * Real.pi / (2 * Real.pi * (M : ℝ)) := by
      simpa only [mul_one] using (mul_div_mul_left (1 : ℝ) (M : ℝ) hπ.ne').symm
    _ ≤ _ := hg

theorem StreamEigenmode.repeated_realSector_inE {M : ℕ} {lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (hM : 0 < M) :
    Energy.InE (realSector (1 / (M : ℝ)) phi) := by
  let a : ℝ := 1 / M
  let L := repeatedLengths M hM
  let w := realSector a phi
  have ha : 0 < a := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hh := (h.repeated_realSector_h2 hM).mul_left (1 / a ^ 4)
  apply hh.of_nonneg_of_le (fun _ => by positivity)
  intro l
  change ‖w l‖ ^ 2 ≤ (1 / a ^ 4) * (‖kappa L l‖ ^ 4 * ‖w l‖ ^ 2)
  by_cases hl : l = 0
  · subst l
    rw [show w 0 = 0 from realSector_meanZero a phi]
    simp
  have hg : a ≤ ‖kappa L l‖ := repeated_gap M hM hl
  calc
    _ = (1 / a ^ 4) * (a ^ 4 * ‖w l‖ ^ 2) := by field_simp [ha.ne']
    _ ≤ _ := by gcongr

theorem StreamEigenmode.repeated_realSector_inD {M : ℕ} {lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (hM : 0 < M) :
    Energy.InD (repeatedLengths M hM) (realSector (1 / (M : ℝ)) phi) := by
  let L := repeatedLengths M hM
  let w := realSector (1 / (M : ℝ)) phi
  have h₀ : Summable (fun l => ‖w l‖ ^ 2) := h.repeated_realSector_inE hM
  apply (h₀.add (h.repeated_realSector_h2 hM)).of_nonneg_of_le (fun _ => by positivity)
  intro l
  change ‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2 ≤ ‖w l‖ ^ 2 + ‖kappa L l‖ ^ 4 * ‖w l‖ ^ 2
  have hk : ‖kappa L l‖ ^ 2 ≤ 1 + ‖kappa L l‖ ^ 4 := by
    nlinarith [sq_nonneg (‖kappa L l‖ ^ 2 - 1), sq_nonneg ‖kappa L l‖]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hk (sq_nonneg ‖w l‖)

/-- The repository's coefficient Laplacian of the real mode has finite energy. -/
theorem StreamEigenmode.repeated_realSector_lapCoeff_inE {M : ℕ} {lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode (1 / (M : ℝ)) lam phi) (hM : 0 < M) :
    Energy.InE (Momentum.lapCoeff (repeatedLengths M hM) (realSector (1 / (M : ℝ)) phi)) := by
  refine (h.repeated_realSector_h2 hM).congr fun l => ?_
  rw [Momentum.norm_lapCoeff]
  ring

end

end Navier.Stokes3Analytic.LongWaveShear
