import Navier.Stokes3Analytic.LongWaveShear.Witness
import Navier.Stokes3Analytic.Bilinear

/-! Velocity and pressure coefficients of the growing stream mode.

The two advection terms in `momentumResidual` are the Fourier coefficients
of `sin y ∂ₓ v` and `(v₂ cos y, 0, 0)` in the sector `exp(i a x)`.
All identities below are stated for the coefficients, with the square
summability of the strong velocity domain supplied by the stream theorem.
-/

namespace Navier.Stokes3Analytic.LongWaveShear

noncomputable section

def velocity (a : ℝ) (phi : ℤ → ℝ) (m : ℤ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![-Complex.I * (m : ℂ) * (phi m : ℂ),
    Complex.I * (a : ℂ) * (phi m : ℂ), 0]

theorem velocity_divergence (a : ℝ) (phi : ℤ → ℝ) (m : ℤ) :
    (a : ℂ) * velocity a phi m 0 + (m : ℂ) * velocity a phi m 1 = 0 := by
  simp [velocity]
  ring

theorem velocity_norm_sq (a : ℝ) (phi : ℤ → ℝ) (m : ℤ) :
    ‖velocity a phi m‖ ^ 2 = laplaceSymbol a m * phi m ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, velocity, laplaceSymbol,
    Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem StreamEigenmode.velocity_h2 {a lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode a lam phi) :
    Summable fun m : ℤ => laplaceSymbol a m ^ 2 * ‖velocity a phi m‖ ^ 2 :=
  h.velocityDomain.congr fun m => by rw [velocity_norm_sq]; ring

theorem StreamEigenmode.velocity_mean {a lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode a lam phi) :
    velocity a phi 0 = WithLp.toLp 2 ![0, Complex.I * (a : ℂ), 0] := by
  simp [velocity, h.mean]

def momentumResidual (a lam : ℝ) (phi : ℤ → ℝ) (m : ℤ) (i : Fin 3) : ℂ :=
  (harmonicDiagonal a lam m : ℂ) * velocity a phi m i +
    (a / 2 : ℝ) * (velocity a phi (m - 1) i - velocity a phi (m + 1) i) +
    if i = 0 then (velocity a phi (m - 1) 1 + velocity a phi (m + 1) 1) / 2 else 0

private theorem momentumResidual_curl {a lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode a lam phi) (m : ℤ) :
    (a : ℂ) * momentumResidual a lam phi m 1 -
      (m : ℂ) * momentumResidual a lam phi m 0 = 0 := by
  have he := congrArg Complex.ofReal (h.equation m)
  simp [momentumResidual, velocity]
  simp [laplaceSymbol] at he
  linear_combination Complex.I * he

def pressure (a lam : ℝ) (phi : ℤ → ℝ) (m : ℤ) : ℂ :=
  (Complex.I * (a : ℂ))⁻¹ * (-momentumResidual a lam phi m 0)

/-- Full coefficient momentum balance, including the longitudinal pressure. -/
theorem StreamEigenmode.velocity_momentum {a lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode a lam phi) (ha : 0 < a) (m : ℤ) :
    momentumResidual a lam phi m 0 + Complex.I * (a : ℂ) * pressure a lam phi m = 0 ∧
    momentumResidual a lam phi m 1 + Complex.I * (m : ℂ) * pressure a lam phi m = 0 ∧
    momentumResidual a lam phi m 2 = 0 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpress : Complex.I * (a : ℂ) * pressure a lam phi m =
      -momentumResidual a lam phi m 0 := by
    rw [pressure, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero haC), one_mul]
  refine ⟨by rw [hpress, add_neg_cancel], ?_, by simp [momentumResidual, velocity]⟩
  apply (mul_eq_zero.mp ?_).resolve_left haC
  linear_combination momentumResidual_curl h m + (m : ℂ) * hpress

def repeatedLengths (M : ℕ) (hM : 0 < M) : Lengths :=
  ⟨![2 * Real.pi * (M : ℝ), 2 * Real.pi, 2 * Real.pi], fun i => by
    fin_cases i
    · change 0 < 2 * Real.pi * (M : ℝ)
      positivity
    · change 0 < 2 * Real.pi
      positivity
    · change 0 < 2 * Real.pi
      positivity⟩

theorem repeatedKappa_first (M : ℕ) (hM : 0 < M) (l : Mode) :
    kappa (repeatedLengths M hM) l 0 = (l 0 : ℝ) / M := by
  have h := ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  simp [kappa_apply, repeatedLengths, mul_div_mul_left _ _ h]

theorem repeatedKappa_second (M : ℕ) (hM : 0 < M) (l : Mode) :
    kappa (repeatedLengths M hM) l 1 = (l 1 : ℝ) := by
  rw [kappa_apply]
  change 2 * Real.pi * (l 1 : ℝ) / (2 * Real.pi) = _
  exact (div_eq_iff (by positivity)).2 (mul_comm _ _)

theorem repeatedKappa_third (M : ℕ) (hM : 0 < M) (l : Mode) :
    kappa (repeatedLengths M hM) l 2 = (l 2 : ℝ) := by
  rw [kappa_apply]
  change 2 * Real.pi * (l 2 : ℝ) / (2 * Real.pi) = _
  exact (div_eq_iff (by positivity)).2 (mul_comm _ _)

/-- Coefficients in the first streamwise sector on the repeated cube. -/
def positiveSector (a : ℝ) (phi : ℤ → ℝ) : Coeff := fun l =>
  if l 0 = 1 ∧ l 2 = 0 then velocity a phi (l 1) else 0

/-- Coefficients of the physical real part of the complex sector. -/
def realSector (a : ℝ) (phi : ℤ → ℝ) : Coeff := fun l => WithLp.toLp 2 fun i =>
  (positiveSector a phi l i + starRingEnd ℂ (positiveSector a phi (-l) i)) / 2

/-- Pairing opposite sectors as a real part halves the normalized squared norm. -/
theorem realSector_pair_norm_sq (a : ℝ) (phi : ℤ → ℝ) (m : ℤ) :
    ‖realSector a phi ![1, m, 0]‖ ^ 2 + ‖realSector a phi ![-1, -m, 0]‖ ^ 2 =
      ‖velocity a phi m‖ ^ 2 / 2 := by
  have hp : (-(![1, m, 0] : Mode)) 0 = -1 := rfl
  have hn : -(![-1, -m, 0] : Mode) = ![1, m, 0] := by
    funext i
    fin_cases i <;> simp
  have ht : ‖(2 : ℂ)‖ = 2 := by
    change ‖((2 : ℕ) : ℂ)‖ = _
    simp
  have hp₂ : (![1, m, 0] : Mode) 2 = 0 := rfl
  have hn₂ : (![-1, -m, 0] : Mode) 2 = 0 := rfl
  norm_num [realSector, positiveSector, hp, hn, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, norm_div, ht, hp₂, hn₂]
  ring

theorem realSector_isReal (a : ℝ) (phi : ℤ → ℝ) : IsReal (realSector a phi) := by
  intro l i
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := by
    change starRingEnd ℂ ((2 : ℕ) : ℂ) = _
    rw [map_natCast]
    norm_num
  simp [realSector, add_comm, htwo]

theorem realSector_meanZero (a : ℝ) (phi : ℤ → ℝ) : MeanZero (realSector a phi) := by
  ext i
  simp [realSector, positiveSector]

theorem positiveSector_solenoidal (M : ℕ) (hM : 0 < M) (phi : ℤ → ℝ) :
    Solenoidal (repeatedLengths M hM) (positiveSector (1 / (M : ℝ)) phi) := by
  intro l
  by_cases hl : l 0 = 1 ∧ l 2 = 0
  · have h := velocity_divergence (1 / (M : ℝ)) phi (l 1)
    simpa [positiveSector, hl, Fin.sum_univ_three, repeatedKappa_first, repeatedKappa_second,
      velocity] using h
  simp [positiveSector, hl]

theorem realSector_solenoidal (M : ℕ) (hM : 0 < M) (phi : ℤ → ℝ) :
    Solenoidal (repeatedLengths M hM) (realSector (1 / (M : ℝ)) phi) := by
  let L := repeatedLengths M hM
  let z := positiveSector (1 / (M : ℝ)) phi
  intro l
  have hz : Bilinear.dot L l (z l) = 0 := positiveSector_solenoidal M hM phi l
  let c := WithLp.toLp 2 (fun i => starRingEnd ℂ (z (-l) i))
  have hc : Bilinear.dot L l c = 0 := by
    have hr := Bilinear.dot_neg_conj (L := L) (l := -l) (v := z (-l)) (w := c) (fun _ => rfl)
    rw [show Bilinear.dot L (-l) (z (-l)) = 0 from positiveSector_solenoidal M hM phi (-l)] at hr
    simpa using hr
  change Bilinear.dot L l (realSector (1 / (M : ℝ)) phi l) = 0
  have he : Bilinear.dot L l (realSector (1 / (M : ℝ)) phi l) =
      (Bilinear.dot L l (z l) + Bilinear.dot L l c) / 2 := by
    unfold Bilinear.dot
    simp [realSector, L, z, c, Fin.sum_univ_three]
    ring
  rw [he, hz, hc]
  simp

theorem StreamEigenmode.realSector_nonzero {a lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode a lam phi) (ha : 0 < a) : realSector a phi ≠ 0 := by
  intro he
  have hh := congrArg (fun z : Coeff => z ![1, 0, 0] 1) he
  have hI : Complex.I * (a : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
  apply hI
  simpa [realSector, positiveSector, h.velocity_mean] using hh

/-- The reconstructed perturbation lies in the real, solenoidal, global mean-zero space. -/
theorem StreamEigenmode.repeated_realSector {M : ℕ} (hM : 0 < M) {lam : ℝ} {phi : ℤ → ℝ}
    (h : StreamEigenmode (1 / (M : ℝ)) lam phi) :
    let a : ℝ := 1 / M
    IsReal (realSector a phi) ∧ MeanZero (realSector a phi) ∧
      Solenoidal (repeatedLengths M hM) (realSector a phi) ∧ realSector a phi ≠ 0 :=
  ⟨realSector_isReal _ _, realSector_meanZero _ _, realSector_solenoidal M hM _,
    h.realSector_nonzero (one_div_pos.mpr (Nat.cast_pos.mpr hM))⟩

end

end Navier.Stokes3Analytic.LongWaveShear
