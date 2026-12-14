import Navier.Stokes3Analytic.Observation.Tail

/-! Exact real-valued ingredients of the normalized frozen traction row. -/

namespace Navier.Stokes3Analytic.Observation.HeatRowPhase

open Bilinear Pressure Trace

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem segment_eq (k s h : ℝ) :
    Trace.segment k s h = phase (k * (s + h / 2)) * (h * Real.sinc (k * h / 2) : ℝ) := by
  by_cases zero : k = 0
  · subst k
    simp [Trace.segment, phase]
  let d := s + h / 2
  let f : ℝ → ℂ := phase
  have left : -h / 2 + d = s := by dsimp only [d]; ring
  have right : h / 2 + d = s + h := by dsimp only [d]; ring
  have shift := intervalIntegral.integral_comp_add_right (fun x : ℝ => phase (k * x))
    (a := -h / 2) (b := h / 2) d
  have scale := intervalIntegral.integral_comp_mul_left f (a := -h / 2) (b := h / 2) zero
  have middle : (∫ x in -h / 2..h / 2, phase (k * x)) = (h * Real.sinc (k * h / 2) : ℝ) := by
    rw [show (fun x : ℝ => phase (k * x)) = fun x => f (k * x) by rfl, scale]
    rw [show k * (-h / 2) = -(k * h / 2) by ring, show k * (h / 2) = k * h / 2 by ring]
    change k⁻¹ • (∫ x in -(k * h / 2)..k * h / 2, Complex.exp (x * Complex.I)) = _
    rw [integral_exp_mul_I_eq_sinc, Complex.real_smul]
    push_cast
    field_simp [zero, Complex.ofReal_ne_zero.mpr zero]
  rw [left, right] at shift
  rw [Trace.segment, ← shift]
  have factor (x : ℝ) : phase (k * (x + d)) = phase (k * d) * phase (k * x) := by
    rw [mul_add, add_comm, phase_add]
  simp_rw [factor]
  rw [intervalIntegral.integral_const_mul, middle]

/-- Midpoint angle of a patch's Fourier phase in physical coordinates. -/
noncomputable def angle (L : Lengths) (P : Patch) (l : Mode) : ℝ :=
  kappa L l P.axis * P.plane +
    kappa L l (tangent P.axis 0) * (P.start 0 + P.span 0 / 2) +
    kappa L l (tangent P.axis 1) * (P.start 1 + P.span 1 / 2)

/-- The two real sinc factors, with the continuous value at zero. -/
noncomputable def symbol (L : Lengths) (P : Patch) (l : Mode) : ℝ :=
  Real.sinc (kappa L l (tangent P.axis 0) * P.span 0 / 2) *
    Real.sinc (kappa L l (tangent P.axis 1) * P.span 1 / 2)

private theorem angle_add (L : Lengths) (P : Patch) (l m : Mode) :
    angle L P (l + m) = angle L P l + angle L P m := by
  simp only [angle, kappa_add, PiLp.add_apply]
  ring

/-- Exact patch integral in the area, midpoint phase and two real sinc factors. -/
theorem patchIntegral_factor (L : Lengths) (P : Patch) (l : Mode) :
    patchIntegral L P l = (P.area : ℂ) * phase (angle L P l) * (symbol L P l : ℂ) := by
  rw [patchIntegral, segment_eq, segment_eq]
  simp only [angle, phase_add, Patch.area, symbol, Complex.ofReal_mul]
  ring

/-- In turn coordinates the midpoint angle is `2*pi` times the kernel phase. -/
theorem angle_ofTurns (L : Lengths) (a : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (nonneg : ∀ i, 0 ≤ span i) (l : Mode) :
    angle L (Patch.ofTurns L a positive plane start span nonneg) l = 2 * Real.pi *
      ((l a : ℝ) * plane + (l (tangent a 0) : ℝ) * (start 0 + span 0 / 2) +
        (l (tangent a 1) : ℝ) * (start 1 + span 1 / 2)) := by
  simp only [angle, Patch.ofTurns, kappa_apply]
  field_simp [(L.positive a).ne', (L.positive (tangent a 0)).ne', (L.positive (tangent a 1)).ne']

/-- Each sinc argument uses the integer torus mode and the corresponding turn span. -/
theorem symbol_ofTurns (L : Lengths) (a : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (nonneg : ∀ i, 0 ≤ span i) (l : Mode) :
    symbol L (Patch.ofTurns L a positive plane start span nonneg) l =
      Real.sinc (Real.pi * (l (tangent a 0) : ℝ) * span 0) *
        Real.sinc (Real.pi * (l (tangent a 1) : ℝ) * span 1) := by
  have argument (i : Fin 2) :
      kappa L l (tangent a i) * (L.L (tangent a i) * span i) / 2 =
        Real.pi * (l (tangent a i) : ℝ) * span i := by
    rw [kappa_apply]
    field_simp [(L.positive (tangent a i)).ne']
  simp only [symbol, Patch.ofTurns, argument]

/-- The terminal reference coefficient with the patch midpoint phase absorbed. -/
noncomputable def shifted (L : Lengths) (P : Patch) (v : Coeff) : Coeff :=
  fun m => phase (angle L P m) • v m

/-- Integer-scaled Fourier vector `g_l = c ⊙ l` of the row kernel. -/
noncomputable def wave (c : Fin 3 → ℤ) (l : Mode) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ((c i * l i : ℤ) : ℝ)

private theorem kappa_eq_scale {L : Lengths} {D : ℝ} {c : Fin 3 → ℤ}
    (period : 0 < D) (scale : ∀ i, (c i : ℝ) * L.L i = D) (l : Mode) :
    kappa L l = (2 * Real.pi / D) • wave c l := by
  ext i
  change 2 * Real.pi * (l i : ℝ) / L.L i = (2 * Real.pi / D) * ((c i * l i : ℤ) : ℝ)
  rw [Int.cast_mul]
  apply (div_eq_iff (L.positive i).ne').mpr
  calc
    _ = (2 * Real.pi / D) * ((c i : ℝ) * L.L i) * (l i : ℝ) := by
      rw [scale i, div_mul_cancel₀ _ period.ne']
    _ = _ := by ring

private theorem complexify_smul_real (b : ℝ) (g : EuclideanSpace ℝ (Fin 3)) :
    complexify (b • g) = (b : ℂ) • complexify g := by
  ext i
  simp [complexify, smul_eq_mul]

/-- The componentwise dot product in the kernel, with a real first argument. -/
noncomputable def dotWave (g : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℂ (Fin 3)) : ℂ :=
  ∑ i, (g i : ℂ) * z i

/-- The pressure projector numerator divided by the squared wave norm.
The zero wave gives zero, as in the kernel's skipped pressure term. -/
noncomputable def pressureSymbol (g : EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  (dotWave g z / ((‖g‖ ^ 2 : ℝ) : ℂ)) • complexify g

private theorem pressureSymbol_smul (g : EuclideanSpace ℝ (Fin 3)) (b : ℂ)
    (z : EuclideanSpace ℂ (Fin 3)) : pressureSymbol g (b • z) = b • pressureSymbol g z := by
  unfold pressureSymbol
  rw [smul_smul]
  congr 1
  rw [← mul_div_assoc]
  congr 1
  simp only [dotWave, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pressureSymbol_scale (g : EuclideanSpace ℝ (Fin 3)) {b : ℝ} (hb : 0 < b)
    (z : EuclideanSpace ℂ (Fin 3)) : pressureSymbol (b • g) z = pressureSymbol g z := by
  have scaledDot : dotWave (b • g) z = (b : ℂ) * dotWave g z := by
    simp only [dotWave, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
  have hc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [pressureSymbol, pressureSymbol, scaledDot, complexify_smul_real, norm_smul,
    Real.norm_of_nonneg hb.le, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, smul_smul]
  by_cases zero : ‖g‖ = 0
  · simp [zero]
  · have h : ((‖g‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr zero
    congr 1
    field_simp [hc, h]

/-- The normalized row before Leray projection. `S` is the exact signed
terminal carrier and `D` is the common period used for `c`. -/
noncomputable def normalizedRow (nu D : ℝ) (c : Fin 3 → ℤ) (L : Lengths) (P : Patch)
    (v : Coeff) (S : Finset Mode) (i : Fin 3) (l : Mode) : EuclideanSpace ℂ (Fin 3) :=
  let g := wave c l
  (Complex.I * (nu * (2 * Real.pi / D) : ℝ) * (symbol L P l : ℂ)) •
      ((g P.axis : ℂ) • EuclideanSpace.single i 1 + (g i : ℂ) • EuclideanSpace.single P.axis 1) +
    if i = P.axis then (2 : ℂ) • ∑ m ∈ S, (symbol L P (l + m) : ℂ) •
      pressureSymbol (wave c (l + m)) (shifted L P v m) else 0

/-- The zero pressure output `l + m = 0` contributes zero to the normalized row. -/
theorem pressureSymbol_zero_mode (c : Fin 3 → ℤ) (z : EuclideanSpace ℂ (Fin 3)) :
    pressureSymbol (wave c 0) z = 0 := by
  have zero : wave c 0 = 0 := by ext i; simp [wave]
  simp [zero, pressureSymbol]

/-- The complex orientation, area and midpoint phase of the output mode
factor out of the entire row, including its finite pressure sum. -/
theorem row_factor {L : Lengths} {D : ℝ} {c : Fin 3 → ℤ}
    (period : 0 < D) (scale : ∀ i, (c i : ℝ) * L.L i = D)
    (nu : ℝ) (P : Patch) (v : Coeff) (S : Finset Mode) (support : ∀ m ∉ S, v m = 0)
    (i : Fin 3) (l : Mode) :
    row nu L P v i l = (P.sign * (P.area : ℂ) * phase (angle L P l)) •
      normalizedRow nu D c L P v S i l := by
  let common := P.sign * (P.area : ℂ) * phase (angle L P l)
  let visc : EuclideanSpace ℂ (Fin 3) := (Complex.I * (nu * (2 * Real.pi / D) : ℝ) * (symbol L P l : ℂ)) •
    ((wave c l P.axis : ℂ) • EuclideanSpace.single i (1 : ℂ) +
      (wave c l i : ℂ) • EuclideanSpace.single P.axis (1 : ℂ))
  have viscous : rowVisc nu L P i l = common • visc := by
    rw [rowVisc, patchIntegral_factor, kappa_eq_scale period scale l]
    ext j
    simp only [common, visc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  let term (m : Mode) := (patchIntegral L P (m + l) * dot L (m + l) (v m) /
    ((‖kappa L (m + l)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (m + l)
  let exactTerm (m : Mode) := (symbol L P (l + m) : ℂ) •
    pressureSymbol (wave c (l + m)) (shifted L P v m)
  have finite : (∑' m, term m) = ∑ m ∈ S, term m := by
    refine tsum_eq_sum fun m hm => ?_
    simp [term, support m hm, dot]
  have pressure (m : Mode) : term m = ((P.area : ℂ) * phase (angle L P l)) • exactTerm m := by
    have physical : term m = patchIntegral L P (l + m) • pressureSymbol (kappa L (l + m)) (v m) := by
      simp only [term, add_comm m l, pressureSymbol, dotWave, dot, complexify, kappaC,
        smul_smul, mul_div_assoc]
    rw [physical, kappa_eq_scale period scale, pressureSymbol_scale _ (by positivity),
      patchIntegral_factor, angle_add, phase_add]
    simp only [exactTerm, shifted, pressureSymbol_smul, smul_smul]
    congr 1
    ring
  have pressure_row : rowPress L P v i l = common •
      (if i = P.axis then (2 : ℂ) • ∑ m ∈ S, exactTerm m else 0) := by
    unfold rowPress
    by_cases axis : i = P.axis
    · simp only [if_pos axis]
      change (2 * P.sign) • (∑' m, term m) = common • ((2 : ℂ) • ∑ m ∈ S, exactTerm m)
      rw [finite]
      simp only [pressure, ← Finset.smul_sum, smul_smul]
      congr 1
      dsimp only [common]
      ring
    · simp [axis]
  rw [row, viscous, pressure_row, ← smul_add]
  rfl

/-- In normalized coordinates Leray uses the real vector `g` in both
the dot product and the squared norm, independently of the period. -/
theorem leray_eq_wave_sub {L : Lengths} {D : ℝ} {c : Fin 3 → ℤ}
    (period : 0 < D) (scale : ∀ i, (c i : ℝ) * L.L i = D) {l : Mode} (nonzero : l ≠ 0)
    (z : EuclideanSpace ℂ (Fin 3)) : leray L l z = z - pressureSymbol (wave c l) z := by
  have physical : leray L l z = z - pressureSymbol (kappa L l) z := by
    ext i
    rw [leray_apply L nonzero]
    rfl
  rw [physical, kappa_eq_scale period scale, pressureSymbol_scale _ (by positivity)]

/-- The projected row norm is the physical patch area times the norm of the
kernel's normalized row after removal of its `g_l` component. -/
theorem projected_norm_eq {L : Lengths} {D : ℝ} {c : Fin 3 → ℤ}
    (period : 0 < D) (scale : ∀ i, (c i : ℝ) * L.L i = D)
    (nu : ℝ) (P : Patch) (v : Coeff) (S : Finset Mode) (support : ∀ m ∉ S, v m = 0)
    (i : Fin 3) {l : Mode} (nonzero : l ≠ 0) :
    let X := normalizedRow nu D c L P v S i l
    ‖leray L l (row nu L P v i l)‖ = P.area * ‖X - pressureSymbol (wave c l) X‖ := by
  dsimp only
  rw [row_factor period scale nu P v S support i l, leray_smul, norm_smul, norm_mul, norm_mul,
    P.norm_sign, norm_phase, Complex.norm_real, Real.norm_of_nonneg P.area_nonneg, one_mul, mul_one,
    leray_eq_wave_sub period scale nonzero]

end Navier.Stokes3Analytic.Observation.HeatRowPhase

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowPhase.patchIntegral_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowPhase.patchIntegral_factor

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowPhase.angle_ofTurns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowPhase.angle_ofTurns

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowPhase.symbol_ofTurns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowPhase.symbol_ofTurns

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowPhase.pressureSymbol_zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowPhase.pressureSymbol_zero_mode

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowPhase.row_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowPhase.row_factor

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowPhase.leray_eq_wave_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowPhase.leray_eq_wave_sub

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowPhase.projected_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowPhase.projected_norm_eq
