import Max.Contact.TraceRegionTransfer

/-!
Exact arithmetic for the asymmetric thin-cell pair at heights one and four. The
closed-form coefficients are those supplied by the physical cell integrations
in the report. `ThinPair` records the trace support, evaluation identities and
remainder limits required from an actual reconstruction.
-/

namespace Max.AsymmetricTetrahedralTransfer

open MvPolynomial
open MeasureTheory
open Max.TraceRegionTransfer

set_option autoImplicit false

def delta : ℚ := 1 / 100000

def thinEnergyCoefficient (H : ℚ) : ℚ :=
  delta * (H + H⁻¹) / 60 + (41 * H + 40 * H⁻¹) / (60 * delta)

def thinMomentCoefficient (H : ℚ) : ℚ :=
  let β := 1 + (H ^ 2)⁻¹
  (H * delta / 6) * (1 / (84 * delta ^ 6) + 3 * β / (140 * delta ^ 4) +
    11 * β ^ 2 / (420 * delta ^ 2) + β ^ 3 / 84)

def a1 : ℚ := thinEnergyCoefficient 1
def b1 : ℚ := thinMomentCoefficient 1
def a4 : ℚ := thinEnergyCoefficient 4
def b4 : ℚ := thinMomentCoefficient 4

theorem a1_exact : a1 = 405000000001 / 3000000 := by norm_num [a1, thinEnergyCoefficient, delta]
theorem b1_exact : b1 = 125000000045000000011000000001 / 6300000 := by
  norm_num [b1, thinMomentCoefficient, delta]
theorem a4_exact : a4 = 6960000000017 / 24000000 := by norm_num [a4, thinEnergyCoefficient, delta]
theorem b4_exact : b4 = 585142857254765714300246857143559 / 7372800000 := by
  norm_num [b4, thinMomentCoefficient, delta]

def k1 : ℚ := b1 / a1 ^ 3
def kPair : ℚ := (b1 + b4) / (a1 ^ 3 + a4 ^ 3)
def K : ℚ := k1 / 2
def η : ℚ := K - kPair

def remainderLimit : ℚ := 57600

theorem remainderLimit_eq : (remainderLimit : ℝ) = (20 / (1 / 12)) ^ 2 := by
  norm_num [remainderLimit]

theorem thin_coefficients_pos : 0 < a1 ∧ 0 < b1 ∧ 0 < a4 ∧ 0 < b4 := by
  norm_num [a1_exact, b1_exact, a4_exact, b4_exact]

theorem remainderLimit_lt_kPair : remainderLimit < kPair := by
  norm_num [remainderLimit, kPair, a1_exact, a4_exact, b1_exact, b4_exact]

theorem kPair_lt_K : kPair < K := by
  norm_num [kPair, K, k1, a1_exact, a4_exact, b1_exact, b4_exact]

theorem margin_pos : 0 < η := sub_pos.mpr kPair_lt_K

theorem kPair_balance : kPair * (a1 ^ 3 + a4 ^ 3) = b1 + b4 := by
  unfold kPair
  exact div_mul_cancel₀ _ (by norm_num [a1_exact, a4_exact])

def transferCoefficient : ℚ := b1 - kPair * a1 ^ 3

theorem transferCoefficient_right : transferCoefficient = kPair * a4 ^ 3 - b4 := by
  unfold transferCoefficient
  linarith only [kPair_balance]

theorem transferCoefficient_exact : transferCoefficient =
    26813952012909156483598774284363749201727536798395006089519000004913 /
      2494233907218294958080044731008000036456000000 := by
  norm_num [transferCoefficient, kPair, a1_exact, a4_exact, b1_exact, b4_exact]

theorem transferCoefficient_pos : 0 < transferCoefficient := by norm_num [transferCoefficient_exact]

def upperRayRemainderEnergy : ℚ := 501999780001 / 239997600000

theorem upperRayRemainderEnergy_lt : upperRayRemainderEnergy < a1 / 4 := by
  norm_num [upperRayRemainderEnergy, a1_exact]

theorem upperRay_energy_bound : K * (a1 + upperRayRemainderEnergy) ^ 3 < b1 := by
  have ha := thin_coefficients_pos.1
  have hb := thin_coefficients_pos.2.1
  have hR : 0 ≤ upperRayRemainderEnergy := by norm_num [upperRayRemainderEnergy]
  have hK : 0 < K := by unfold K k1; positivity
  have hE : a1 + upperRayRemainderEnergy < (5 / 4) * a1 := by
    linarith only [upperRayRemainderEnergy_lt]
  calc
    _ < K * ((5 / 4) * a1) ^ 3 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hE (add_nonneg ha.le hR) (by decide)) hK
    _ = (125 / 128) * b1 := by
      unfold K k1
      field_simp [ha.ne']
      ring
    _ < b1 := by linarith only [hb]

abbrev Trace := Fin 2 → ℝ

noncomputable section

def thinEnergy (a : ℚ) (z : Trace) : ℝ := (a : ℝ) * (z 0) ^ 2
def thinMoment (b : ℚ) (z : Trace) : ℝ := (b : ℝ) * (z 0) ^ 6

/-- The checked height-four transfer in the common oriented trace coordinates `(s,t)`. -/
def transferPolynomial : MvPolynomial (Fin 2) ℚ := C transferCoefficient * X 0 ^ 6

theorem transferPolynomial_homogeneous : transferPolynomial.IsHomogeneous 6 :=
  isHomogeneous_C_mul_X_pow transferCoefficient 0 6

theorem transferPolynomial_eval (z : Trace) :
    transferPolynomial.eval₂ (Rat.castHom ℝ) z = (transferCoefficient : ℝ) * (z 0) ^ 6 := by
  simp only [transferPolynomial, eval₂_mul, eval₂_C, eval₂_X_pow, Rat.coe_castHom]

variable {U V : Type*}

/-- The hypotheses for the reported thin regions and full remainders. The energy and moment
identities use the same shared trace circulation on both sides. -/
structure ThinPair (left : Patch Trace U) (right : Patch Trace V) : Prop where
  leftEnergy : ∀ z, left.traceEnergy z = thinEnergy a1 z
  rightEnergy : ∀ z, right.traceEnergy z = thinEnergy a4 z
  leftMoment : ∀ z, left.traceMoment z = thinMoment b1 z
  rightMoment : ∀ z, right.traceMoment z = thinMoment b4 z
  leftLimit : left.remainderConstant ≤ (remainderLimit : ℝ)
  rightLimit : right.remainderConstant ≤ (remainderLimit : ℝ)

variable {left : Patch Trace U} {right : Patch Trace V}

theorem ThinPair.traceResidual_eq_zero (pair : ThinPair left right) (z : Trace) :
    traceResidual (kPair : ℝ) left right z = 0 := by
  have balance : (kPair : ℝ) * ((a1 : ℝ) ^ 3 + (a4 : ℝ) ^ 3) = (b1 : ℝ) + (b4 : ℝ) := by
    exact_mod_cast kPair_balance
  rw [traceResidual, pair.leftEnergy, pair.rightEnergy, pair.leftMoment, pair.rightMoment]
  unfold thinEnergy thinMoment
  calc
    _ = ((kPair : ℝ) * ((a1 : ℝ) ^ 3 + (a4 : ℝ) ^ 3) - (b1 : ℝ) - (b4 : ℝ)) * (z 0) ^ 6 := by ring
    _ = 0 := by rw [balance]; ring

theorem ThinPair.transfer_eq (pair : ThinPair left right) (z : Trace) :
    transfer (kPair : ℝ) left right z = transferPolynomial.eval₂ (Rat.castHom ℝ) z := by
  have leftCoefficient : (transferCoefficient : ℝ) = (b1 : ℝ) - (kPair : ℝ) * (a1 : ℝ) ^ 3 := by
    exact_mod_cast (rfl : transferCoefficient = b1 - kPair * a1 ^ 3)
  have rightCoefficient : (transferCoefficient : ℝ) = (kPair : ℝ) * (a4 : ℝ) ^ 3 - (b4 : ℝ) := by
    exact_mod_cast transferCoefficient_right
  rw [transfer, transferPolynomial_eval, pair.leftEnergy, pair.rightEnergy, pair.leftMoment, pair.rightMoment]
  unfold thinEnergy thinMoment
  calc
    _ = (((b1 : ℝ) - (kPair : ℝ) * (a1 : ℝ) ^ 3) + ((kPair : ℝ) * (a4 : ℝ) ^ 3 - (b4 : ℝ))) *
        (z 0) ^ 6 / 2 := by ring
    _ = _ := by rw [← leftCoefficient, ← rightCoefficient]; ring

private theorem kPair_nonneg : 0 ≤ (kPair : ℝ) := by
  exact_mod_cast (lt_trans (by norm_num [remainderLimit] : 0 < remainderLimit) remainderLimit_lt_kPair).le

private theorem kPair_le_K_real : (kPair : ℝ) ≤ (K : ℝ) := by exact_mod_cast kPair_lt_K.le

private theorem margin_cast : (η : ℝ) = (K : ℝ) - (kPair : ℝ) := Rat.cast_sub ..

/-- The explicit transfer controls every private remainder, at every value of both trace coordinates. -/
theorem ThinPair.local_margins (pair : ThinPair left right) (z : Trace) :
    (∀ u, (η : ℝ) * left.energy u z ^ 3 ≤
      left.residual (K : ℝ) u z + transferPolynomial.eval₂ (Rat.castHom ℝ) z) ∧
    (∀ v, (η : ℝ) * right.energy v z ^ 3 ≤
      right.residual (K : ℝ) v z - transferPolynomial.eval₂ (Rat.castHom ℝ) z) := by
  have limit : (remainderLimit : ℝ) ≤ (kPair : ℝ) := by exact_mod_cast remainderLimit_lt_kPair.le
  rw [margin_cast, ← pair.transfer_eq z]
  exact TraceRegionTransfer.local_margins left right kPair_nonneg (pair.leftLimit.trans limit)
    (pair.rightLimit.trans limit) (pair.traceResidual_eq_zero z).ge

theorem ThinPair.additive_margin (pair : ThinPair left right) (u : U) (v : V) (z : Trace) :
    (η : ℝ) * (left.energy u z ^ 3 + right.energy v z ^ 3) ≤
      (K : ℝ) * (left.energy u z ^ 3 + right.energy v z ^ 3) - (left.moment u z + right.moment v z) :=
  additive_margin_of_local left right ((pair.local_margins z).1 u) ((pair.local_margins z).2 v)

theorem ThinPair.total_margin (pair : ThinPair left right) (u : U) (v : V) (z : Trace) :
    (η : ℝ) * (left.energy u z ^ 3 + right.energy v z ^ 3) +
      mixedEnergy (K : ℝ) (left.energy u z) (right.energy v z) ≤
      (K : ℝ) * (left.energy u z + right.energy v z) ^ 3 - (left.moment u z + right.moment v z) := by
  have ⟨hL, hR⟩ := pair.local_margins z
  rw [margin_cast] at hL hR ⊢
  exact (total_margin_of_local left right kPair_nonneg kPair_le_K_real (hL u) (hR v)).2

/-- At the reported admitted ray, the left residual is strictly negative with zero transfer. -/
theorem ThinPair.zero_transfer_fails_on_ray (pair : ThinPair left right) (u : U) (z : Trace)
    (s_eq_one : z 0 = 1)
    (remainderEnergy_eq : left.remainderEnergy u z = (upperRayRemainderEnergy : ℝ))
    (remainderMoment_nonneg : 0 ≤ left.remainderMoment u z) : left.residual (K : ℝ) u z < 0 := by
  have energyBound : (K : ℝ) * ((a1 : ℝ) + (upperRayRemainderEnergy : ℝ)) ^ 3 < (b1 : ℝ) := by
    exact_mod_cast upperRay_energy_bound
  simp only [Patch.residual, Patch.energy, Patch.moment, pair.leftEnergy, pair.leftMoment,
    thinEnergy, thinMoment, s_eq_one, one_pow, mul_one, remainderEnergy_eq]
  linarith only [energyBound, remainderMoment_nonneg]

/-- The certificate uses the finite assembled graph energy and moment of both patches
on the same admitted state. -/
theorem ThinPair.graph_bound {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    (pair : ThinPair left right) {μ : Measure Ω} {w curl : Ω → W} {u : U} {v : V} {z : Trace}
    (assembled : ReconstructionIntegrals μ 1 w curl
      (left.energy u z + right.energy v z) (left.moment u z + right.moment v z)) :
    sixthMoment μ w ≤ (K : ℝ) * MaskedPairing.graphEnergy μ 1 w curl ^ 3 := by
  have ⟨hL, hR⟩ := pair.local_margins z
  rw [margin_cast] at hL hR
  exact graph_bound_of_local left right kPair_nonneg kPair_le_K_real (hL u) (hR v) assembled

end

end Max.AsymmetricTetrahedralTransfer
