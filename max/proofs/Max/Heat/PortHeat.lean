import Max.Heat.PortResponse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Heat enclosures with exact ideal-port flows

The replay and two fully feasible currents share all fixed data and the same
prescribed cell inflows. The first witness supplies the solve-error energy bound.
The second supplies the bound on the signed port work. The interval arithmetic
here is over exact real values of the rational replay and witness energies.
-/

namespace Max.CurrentCertificate

set_option autoImplicit false

private theorem signedUpper_eq {E Q : ℝ} (hE : 0 ≤ E) (hQ : 0 ≤ Q) :
    2 * Real.sqrt (E * Q) - E = Q - (Real.sqrt E - Real.sqrt Q) ^ 2 := by
  rw [Real.sqrt_mul hE]
  nlinarith only [Real.sq_sqrt hE, Real.sq_sqrt hQ]

/-- The upper correction chooses the energy closest to `Q` in `[ell,U]`.
The work sign is the one in `Circuit.heatBias`, for replay minus steady. -/
theorem signedHeatCorrection_clamped {ell E U Q work : ℝ}
    (hEll : 0 ≤ ell) (hLower : ell ≤ E) (hUpper : E ≤ U) (hQ : 0 ≤ Q)
    (hWork : work ^ 2 ≤ E * Q) :
    -U - 2 * Real.sqrt (U * Q) ≤ -E - 2 * work ∧
      (let s := max ell (min Q U); -E - 2 * work ≤ 2 * Real.sqrt (s * Q) - s) := by
  let s := max ell (min Q U)
  have hE : 0 ≤ E := hEll.trans hLower
  have hs : 0 ≤ s := hEll.trans (le_max_left _ _)
  have ⟨hWorkLo, hWorkHi⟩ := (Real.sq_le (mul_nonneg hE hQ)).mp hWork
  have hRoot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hUpper hQ)
  refine ⟨by linarith only [hUpper, hRoot, hWorkHi], ?_⟩
  have hClosest : (Real.sqrt s - Real.sqrt Q) ^ 2 ≤ (Real.sqrt E - Real.sqrt Q) ^ 2 := by
    dsimp only [s]
    rcases le_or_gt Q U with hQU | hUQ
    · rw [min_eq_left hQU]
      rcases le_or_gt ell Q with hEllQ | hQEll
      · rw [max_eq_right hEllQ, sub_self, zero_pow (by decide : (2 : Nat) ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_left hQEll.le]
        exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hQEll.le))
          (sub_le_sub_right (Real.sqrt_le_sqrt hLower) _) 2
    · rw [min_eq_right hUQ.le, max_eq_right (hLower.trans hUpper)]
      calc
        _ = (Real.sqrt Q - Real.sqrt U) ^ 2 := by ring
        _ ≤ (Real.sqrt Q - Real.sqrt E) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hUQ.le))
            (sub_le_sub_left (Real.sqrt_le_sqrt hUpper) _) 2
        _ = _ := by ring
  calc
    -E - 2 * work ≤ 2 * Real.sqrt (E * Q) - E := by linarith only [hWorkLo]
    _ = Q - (Real.sqrt E - Real.sqrt Q) ^ 2 := signedUpper_eq hE hQ
    _ ≤ Q - (Real.sqrt s - Real.sqrt Q) ^ 2 := sub_le_sub_left hClosest Q
    _ = 2 * Real.sqrt (s * Q) - s := (signedUpper_eq hs hQ).symm

/-- The optimized upper correction when the only lower energy evidence is zero. -/
noncomputable def portHeatCorrectionUpper (U Q : ℝ) : ℝ :=
  if Q ≤ U then Q else 2 * Real.sqrt (U * Q) - U

/-- Signed scalar interval given only the upper error and port energies. -/
theorem signedHeatCorrection_bounds {E U Q work : ℝ}
    (hE : 0 ≤ E) (hU : E ≤ U) (hQ : 0 ≤ Q) (hWork : work ^ 2 ≤ E * Q) :
    -U - 2 * Real.sqrt (U * Q) ≤ -E - 2 * work ∧
      -E - 2 * work ≤ portHeatCorrectionUpper U Q := by
  obtain ⟨hLower, hUpper⟩ := signedHeatCorrection_clamped le_rfl hE hU hQ hWork
  dsimp only at hUpper
  refine ⟨hLower, ?_⟩
  unfold portHeatCorrectionUpper
  split_ifs with hQU
  · rw [min_eq_left hQU, max_eq_right hQ, ← pow_two, Real.sqrt_sq hQ] at hUpper
    linarith only [hUpper]
  · rwa [min_eq_right (le_of_not_ge hQU), max_eq_right (hE.trans hU)] at hUpper

namespace Circuit

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

private theorem replayError_pair {p pStar : Fin cells → Rat} {t : Fin faces → Rat}
    (ht : c.Feasible t) :
    c.weightedInner (fun e => c.replay p e - c.replay pStar e) t =
      c.portWork (fun v => p v - pStar v) := by
  have hReplay : (fun e => c.replay p e - c.replay pStar e) =
      c.gradientCurrent (fun v => p v - pStar v) := funext (c.replay_sub p pStar)
  rw [hReplay, c.gradientCurrent_pair, portWork]
  apply congrArg finiteSum
  funext v
  rw [ht v]

/-- The signed correction `H* - H0` from two currents feasible for every cell row. -/
theorem portHeatBiasBounds {p pStar : Fin cells → Rat} {f t : Fin faces → Rat} {U Q : Rat}
    (hStar : c.Steady pStar) (hFlow : c.Feasible f) (hPort : c.Feasible t)
    (hGap : c.gap p f ≤ U) (hPortHeat : c.heat t ≤ Q) :
    -(U : ℝ) - 2 * Real.sqrt ((U : ℝ) * (Q : ℝ)) ≤
      (c.heat (c.replay pStar) : ℝ) - (c.heat (c.replay p) : ℝ) ∧
    (c.heat (c.replay pStar) : ℝ) - (c.heat (c.replay p) : ℝ) ≤
      portHeatCorrectionUpper (U : ℝ) (Q : ℝ) := by
  let E := c.currentErrorSq p pStar
  let work := c.portWork (fun v => p v - pStar v)
  have hE : 0 ≤ E := c.heat_nonneg _
  have hEU : E ≤ U := (c.currentError_le_gap hStar hFlow).trans hGap
  have hQ : 0 ≤ Q := (c.heat_nonneg _).trans hPortHeat
  have hWork := c.weightedInner_sq_le_heat_mul (fun e => c.replay p e - c.replay pStar e) t
  rw [c.replayError_pair hPort] at hWork
  have hWorkBound : work ^ 2 ≤ E * Q :=
    hWork.trans (mul_le_mul_of_nonneg_left hPortHeat hE)
  have hBias := c.heatBias (p := p) hStar
  have hCorrection : c.heat (c.replay pStar) - c.heat (c.replay p) = -E - 2 * work := by
    change c.heat (c.replay p) - c.heat (c.replay pStar) = E + 2 * work at hBias
    linarith only [hBias]
  have hCorrectionReal : (c.heat (c.replay pStar) : ℝ) - (c.heat (c.replay p) : ℝ) =
      -(E : ℝ) - 2 * (work : ℝ) := by exact_mod_cast hCorrection
  rw [hCorrectionReal]
  exact signedHeatCorrection_bounds (by exact_mod_cast hE) (by exact_mod_cast hEU)
    (by exact_mod_cast hQ) (by exact_mod_cast hWorkBound)

/-- The gap witness gives a unique physical heat within the signed correction interval. -/
theorem portHeatBias_enclosure {p : Fin cells → Rat} {f t : Fin faces → Rat} {U Q : Rat}
    (hFlow : c.Feasible f) (hPort : c.Feasible t) (hGap : c.gap p f ≤ U)
    (hPortHeat : c.heat t ≤ Q) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      -(U : ℝ) - 2 * Real.sqrt ((U : ℝ) * (Q : ℝ)) ≤ (H : ℝ) - (c.heat (c.replay p) : ℝ) ∧
      (H : ℝ) - (c.heat (c.replay p) : ℝ) ≤ portHeatCorrectionUpper (U : ℝ) (Q : ℝ) := by
  obtain ⟨pStar, hStar⟩ := c.steady_exists_of_feasible hFlow
  have hHeat : c.IsSteadyHeat (c.heat (c.replay pStar)) := ⟨pStar, hStar, rfl⟩
  exact ⟨_, ⟨hHeat, c.portHeatBiasBounds hStar hFlow hPort hGap hPortHeat⟩,
    fun _ h => c.isSteadyHeat_unique h.1 hHeat⟩

private theorem sqrt_heat_add_le (i j : Fin faces → Rat) :
    Real.sqrt (c.heat (i + j) : ℝ) ≤ Real.sqrt (c.heat i : ℝ) + Real.sqrt (c.heat j : ℝ) := by
  have hi : 0 ≤ (c.heat i : ℝ) := by exact_mod_cast c.heat_nonneg i
  have hj : 0 ≤ (c.heat j : ℝ) := by exact_mod_cast c.heat_nonneg j
  have hPair : (c.weightedInner i j : ℝ) ≤ Real.sqrt ((c.heat i : ℝ) * (c.heat j : ℝ)) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast c.weightedInner_sq_le_heat_mul i j)
  have hAdd : (c.heat (i + j) : ℝ) = (c.heat i : ℝ) + (c.heat j : ℝ) +
      2 * (c.weightedInner i j : ℝ) := by exact_mod_cast c.heat_add_current i j
  rw [Real.sqrt_mul hi] at hPair
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith only [hPair, hAdd, Real.sq_sqrt hi, Real.sq_sqrt hj]

private theorem sqrt_heat_sub_le (i j : Fin faces → Rat) :
    Real.sqrt (c.heat i : ℝ) ≤ Real.sqrt (c.heat j : ℝ) + Real.sqrt (c.heat (i - j) : ℝ) := by
  have h := c.sqrt_heat_add_le (i - j) j
  rwa [sub_add_cancel, add_comm] at h

/-- Triangle and reverse triangle heat bounds with outward real endpoints and a
bound on the resistance norm of the current difference. -/
theorem normHeatBoundsRadius {i j : Fin faces → Rat} {lower upper radius : ℝ}
    (hError : Real.sqrt (c.heat (i - j) : ℝ) ≤ radius)
    (hLower : lower ≤ (c.heat i : ℝ)) (hUpper : (c.heat i : ℝ) ≤ upper) :
    (max 0 (Real.sqrt lower - radius)) ^ 2 ≤ (c.heat j : ℝ) ∧
      (c.heat j : ℝ) ≤ (Real.sqrt upper + radius) ^ 2 := by
  have hj : 0 ≤ (c.heat j : ℝ) := by exact_mod_cast c.heat_nonneg j
  have hSymm : c.heat (j - i) = c.heat (i - j) := by
    have hNeg : (j - i) = fun e => -(i - j) e := by
      funext e
      change j e - i e = -(i e - j e)
      ring
    rw [hNeg, c.heat_neg_current]
  have hReverse := c.sqrt_heat_sub_le i j
  have hForward := c.sqrt_heat_sub_le j i
  rw [hSymm] at hForward
  have hRootLo := Real.sqrt_le_sqrt hLower
  have hRootHi := Real.sqrt_le_sqrt hUpper
  have hLo : max 0 (Real.sqrt lower - radius) ≤ Real.sqrt (c.heat j : ℝ) :=
    max_le (Real.sqrt_nonneg _) (by linarith only [hRootLo, hReverse, hError])
  have hHi : Real.sqrt (c.heat j : ℝ) ≤ Real.sqrt upper + radius := by
    linarith only [hRootHi, hForward, hError]
  exact ⟨(pow_le_pow_left₀ (le_max_left _ _) hLo 2).trans_eq (Real.sq_sqrt hj),
    (Real.sq_sqrt hj).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hHi 2)⟩

/-- Triangle and reverse triangle heat bounds, allowing outward replay endpoints. -/
theorem normHeatBounds {i j : Fin faces → Rat} {lower upper U : Rat}
    (hError : c.heat (i - j) ≤ U) (hLower : lower ≤ c.heat i) (hUpper : c.heat i ≤ upper) :
    (max 0 (Real.sqrt (lower : ℝ) - Real.sqrt (U : ℝ))) ^ 2 ≤ (c.heat j : ℝ) ∧
      (c.heat j : ℝ) ≤ (Real.sqrt (upper : ℝ) + Real.sqrt (U : ℝ)) ^ 2 :=
  c.normHeatBoundsRadius (Real.sqrt_le_sqrt (by exact_mod_cast hError))
    (by exact_mod_cast hLower) (by exact_mod_cast hUpper)

/-- The ordinary norm interval needs only the gap witness. -/
theorem normHeat_enclosure {p : Fin cells → Rat} {f : Fin faces → Rat} {lower upper U : Rat}
    (hFlow : c.Feasible f) (hGap : c.gap p f ≤ U)
    (hLower : lower ≤ c.heat (c.replay p)) (hUpper : c.heat (c.replay p) ≤ upper) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      (max 0 (Real.sqrt (lower : ℝ) - Real.sqrt (U : ℝ))) ^ 2 ≤ (H : ℝ) ∧
      (H : ℝ) ≤ (Real.sqrt (upper : ℝ) + Real.sqrt (U : ℝ)) ^ 2 := by
  obtain ⟨pStar, hStar⟩ := c.steady_exists_of_feasible hFlow
  have hHeat : c.IsSteadyHeat (c.heat (c.replay pStar)) := ⟨pStar, hStar, rfl⟩
  have hError : c.heat (c.replay p - c.replay pStar) ≤ U :=
    (c.currentError_le_gap hStar hFlow).trans hGap
  exact ⟨_, ⟨hHeat, c.normHeatBounds hError hLower hUpper⟩, fun _ h => c.isSteadyHeat_unique h.1 hHeat⟩

/-- Full feasibility gives unique steady heat in the intersection of the signed and norm
enclosures. The replay and the two energy bounds may already be rounded outward. -/
theorem portHeat_enclosure {p : Fin cells → Rat} {f t : Fin faces → Rat}
    {lower upper U Q : Rat} (hFlow : c.Feasible f) (hPort : c.Feasible t)
    (hGap : c.gap p f ≤ U) (hPortHeat : c.heat t ≤ Q)
    (hLower : lower ≤ c.heat (c.replay p)) (hUpper : c.heat (c.replay p) ≤ upper) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      max (max 0 ((lower : ℝ) - (U : ℝ) - 2 * Real.sqrt ((U : ℝ) * (Q : ℝ))))
        ((max 0 (Real.sqrt (lower : ℝ) - Real.sqrt (U : ℝ))) ^ 2) ≤ (H : ℝ) ∧
      (H : ℝ) ≤ min ((upper : ℝ) + portHeatCorrectionUpper (U : ℝ) (Q : ℝ))
        ((Real.sqrt (upper : ℝ) + Real.sqrt (U : ℝ)) ^ 2) := by
  obtain ⟨pStar, hStar⟩ := c.steady_exists_of_feasible hFlow
  have hHeat : c.IsSteadyHeat (c.heat (c.replay pStar)) := ⟨pStar, hStar, rfl⟩
  obtain ⟨hSignedLo, hSignedHi⟩ := c.portHeatBiasBounds hStar hFlow hPort hGap hPortHeat
  have hError : c.heat (c.replay p - c.replay pStar) ≤ U :=
    (c.currentError_le_gap hStar hFlow).trans hGap
  obtain ⟨hNormLo, hNormHi⟩ := c.normHeatBounds hError hLower hUpper
  have hNonneg : 0 ≤ (c.heat (c.replay pStar) : ℝ) := by exact_mod_cast c.heat_nonneg _
  have hReplayLo : (lower : ℝ) ≤ (c.heat (c.replay p) : ℝ) := by exact_mod_cast hLower
  have hReplayHi : (c.heat (c.replay p) : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hUpper
  have hSignedLower : (lower : ℝ) - (U : ℝ) - 2 * Real.sqrt ((U : ℝ) * (Q : ℝ)) ≤
      (c.heat (c.replay pStar) : ℝ) := by linarith only [hReplayLo, hSignedLo]
  have hSignedUpper : (c.heat (c.replay pStar) : ℝ) ≤
      (upper : ℝ) + portHeatCorrectionUpper (U : ℝ) (Q : ℝ) := by
    linarith only [hReplayHi, hSignedHi]
  exact ⟨_, ⟨hHeat, max_le (max_le hNonneg hSignedLower) hNormLo, le_min hSignedUpper hNormHi⟩,
    fun _ h => c.isSteadyHeat_unique h.1 hHeat⟩

end Circuit

namespace Examples

private def loadedResistor : Circuit 2 0 1 where
  tail := fun _ => .cell 0
  head := fun _ => .cell 1
  conductance := fun _ => 1
  conductance_pos := by intro; decide
  electrodePotential := Fin.elim0
  motionalVoltage := 0
  portInflow := fun v => if v = 0 then 1 else -1

private def voltageDrop (a : Rat) (v : Fin 2) : Rat := if v = 0 then a else 0
private def supplyFlow : Fin 1 → Rat := fun _ => 1

/-- With `U = 1/4` and `Q = 1`, drops of `1/2` and `3/2` attain the positive and
negative endpoints. The lower drop puts steady heat strictly above replay heat. -/
theorem loadedResistor_signedExtrema :
    loadedResistor.Steady (voltageDrop 1) ∧ loadedResistor.heat supplyFlow = 1 ∧
    loadedResistor.certifyGap (voltageDrop (1 / 2)) supplyFlow = some (1 / 4) ∧
    loadedResistor.certifyGap (voltageDrop (3 / 2)) supplyFlow = some (1 / 4) ∧
    loadedResistor.heat (loadedResistor.replay (voltageDrop 1)) -
      loadedResistor.heat (loadedResistor.replay (voltageDrop (1 / 2))) = 3 / 4 ∧
    loadedResistor.heat (loadedResistor.replay (voltageDrop 1)) -
      loadedResistor.heat (loadedResistor.replay (voltageDrop (3 / 2))) = -5 / 4 := by
  exact ⟨(loadedResistor.checkFeasible_iff _).mp (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- When `U = 4` and `Q = 1`, the zero-drop replay attains the upper correction `Q`
at the interior error energy `E = 1`. A drop of `3` attains the lower correction `-8`. -/
theorem loadedResistor_clampedExtrema :
    loadedResistor.certifyGap (voltageDrop 0) supplyFlow = some 1 ∧
    loadedResistor.certifyGap (voltageDrop 3) supplyFlow = some 4 ∧
    loadedResistor.heat (loadedResistor.replay (voltageDrop 1)) -
      loadedResistor.heat (loadedResistor.replay (voltageDrop 0)) = 1 ∧
    loadedResistor.heat (loadedResistor.replay (voltageDrop 1)) -
      loadedResistor.heat (loadedResistor.replay (voltageDrop 3)) = -8 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Examples
end Max.CurrentCertificate

/-- info: 'Max.CurrentCertificate.Circuit.normHeatBoundsRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.Circuit.normHeatBoundsRadius

/-- info: 'Max.CurrentCertificate.Circuit.portHeatBias_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.Circuit.portHeatBias_enclosure

/-- info: 'Max.CurrentCertificate.Circuit.normHeat_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.Circuit.normHeat_enclosure

/-- info: 'Max.CurrentCertificate.Circuit.portHeat_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.Circuit.portHeat_enclosure
