import Navier.Grid3.VortexStretching.TriadContinuum
import Navier.Grid3.VortexStretching.TriadFamily

/-! Exact positive-face sampling on the unit-spaced periodic cube. -/

namespace Navier.Grid3.VortexStretching.TriadFaceSamples

open TriadContinuum (theta phaseL phaseM phaseN)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

noncomputable section

private theorem wave_fin (i : Fin 6) :
    2 * Real.cos (theta * ((i.val : ℝ) + 1)) = (Triad.wave i : ℝ) := by
  fin_cases i <;> norm_num [theta, Triad.wave]
  · rw [show Real.pi / 3 * 2 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [show Real.pi / 3 * 4 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  · rw [show Real.pi / 3 * 5 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [show Real.pi / 3 * 6 = 2 * Real.pi by ring, Real.cos_two_pi]

private theorem wave_nat (n : ℕ) :
    2 * Real.cos (theta * ((n : ℝ) + 1)) = (Triad.wave (Fin.ofNat 6 n) : ℝ) := by
  have quotient : (n : ℝ) = (n % 6 : ℕ) + 6 * (n / 6 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n 6).symm
  have angle : theta * ((n : ℝ) + 1) =
      theta * (((Fin.ofNat 6 n).val : ℝ) + 1) + (n / 6 : ℕ) * (2 * Real.pi) := by
    rw [quotient]
    change theta * (((n % 6 : ℕ) : ℝ) + 6 * (n / 6 : ℕ) + 1) =
      theta * (((n % 6 : ℕ) : ℝ) + 1) + (n / 6 : ℕ) * (2 * Real.pi)
    unfold theta
    ring
  rw [angle, Real.cos_add_nat_mul_two_pi]
  exact wave_fin _

private theorem wave_two (x y : Fin 6) :
    2 * Real.cos (theta * ((x.val : ℝ) + (y.val : ℝ) + 1)) =
      (Triad.wave (x + y) : ℝ) := by
  have index : Fin.ofNat 6 (x.val + y.val) = x + y := rfl
  simpa only [Nat.cast_add, index] using wave_nat (x.val + y.val)

private theorem wave_three (x y z : Fin 6) :
    2 * Real.cos (theta * ((x.val : ℝ) + (y.val : ℝ) + (z.val : ℝ) + 1)) =
      (Triad.wave (x + y + z) : ℝ) := by
  have index : Fin.ofNat 6 (x.val + y.val + z.val) = x + y + z := by
    apply Fin.ext
    change (x.val + y.val + z.val) % 6 = ((x + y).val + z.val) % 6
    rw [Fin.val_add, Nat.mod_add_mod]
  simpa only [Nat.cast_add, index] using wave_nat (x.val + y.val + z.val)

/-- At unit spacing the positive face sits one index unit from the tail index
along its normal and half an index unit along each tangent, with the normal
coordinate 6 at the seam. -/
def positiveFaceCenter (i : Fin 3) (p : IntegerStencil.Point Triad.layout) :
    TriadContinuum.Point :=
  fun j =>
    let index := match j.val with
      | 0 => p.1.val
      | 1 => p.2.1.val
      | _ => p.2.2.val
    (index : ℝ) + if j.val = i.val then 1 else 1 / 2

private theorem axes (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

private theorem phaseL_face (i : Fin 3) (p : IntegerStencil.Point Triad.layout) :
    phaseL (positiveFaceCenter i p) =
      theta * ((p.1.val : ℝ) + (p.2.1.val : ℝ) + (p.2.2.val : ℝ) + 1) := by
  rcases axes i with rfl | rfl | rfl <;>
    norm_num [phaseL, phaseM, phaseN, positiveFaceCenter] <;> ring

private theorem phaseM_face (i : Fin 3) (active : i ≠ 2)
    (p : IntegerStencil.Point Triad.layout) :
    phaseM (positiveFaceCenter i p) = theta * ((p.1.val : ℝ) + (p.2.1.val : ℝ) + 1) := by
  rcases axes i with rfl | rfl | rfl
  · unfold phaseM
    congr 1
    norm_num [positiveFaceCenter]
    ring
  · unfold phaseM
    congr 1
    norm_num [positiveFaceCenter]
    ring
  · exact (active rfl).elim

private theorem phaseN_face (p : IntegerStencil.Point Triad.layout) :
    phaseN (positiveFaceCenter 0 p) = theta * ((p.2.2.val : ℝ) + 1) := by
  unfold phaseN
  congr 1
  norm_num [positiveFaceCenter]
  ring

theorem positiveFace_sample (a b : ℝ) (i : Fin 3) (p : IntegerStencil.Point Triad.layout) :
    TriadContinuum.velocity a b (positiveFaceCenter i p) i = TriadFamily.samples a b i p := by
  have l := wave_three p.1 p.2.1 p.2.2
  have m := wave_two p.1 p.2.1
  have n := wave_fin p.2.2
  rw [TriadContinuum.velocity_apply, phaseL_face, TriadFamily.samples_at]
  rcases axes i with rfl | rfl | rfl
  · rw [phaseM_face 0 (by decide), phaseN_face]
    simp [TriadContinuum.polarization, Matrix.cons_val_two]
    rw [← l, ← m, ← n]
    ring
  · rw [phaseM_face 1 (by decide)]
    simp [TriadContinuum.polarization, Matrix.cons_val_two]
    rw [← l, ← m]
    ring
  · simp [TriadContinuum.polarization, Matrix.cons_val_two]
    rw [← l]
    ring

/-- Sample the exact continuum field in the layout's oriented face order. -/
def sampledVelocity (a b : ℝ) : FaceTable.Faces Triad.layout → ℝ :=
  fun face =>
    let (i, cell) := FaceTable.decode Triad.layout Triad.admitted face
    let p := Coordinates.decode Triad.layout Triad.admitted cell
    TriadContinuum.velocity a b (positiveFaceCenter i p) i

theorem sampledVelocity_eq_real (a b : ℝ) :
    sampledVelocity a b = TriadFamily.velocity a b := by
  funext face
  unfold sampledVelocity
  rcases decoded : FaceTable.decode Triad.layout Triad.admitted face with ⟨i, cell⟩
  have encoded := FaceTable.encode_decode Triad.layout Triad.admitted face
  rw [decoded] at encoded
  have value := TriadFamily.velocity_at a b i (Coordinates.decode Triad.layout Triad.admitted cell)
  rw [Coordinates.flatten_decode, MomentumTransport.faceValue, encoded] at value
  exact (positiveFace_sample a b i (Coordinates.decode Triad.layout Triad.admitted cell)).trans
    value.symm

theorem sampledVelocity_eq (a b : ℤ) :
    sampledVelocity (a : ℝ) (b : ℝ) = Triad.velocity a b :=
  (sampledVelocity_eq_real a b).trans (TriadFamily.velocity_integer a b)

/-- The continuum mean of this triad is recovered from its two exact stencil
rates on the unit-spaced periodic cube. -/
theorem continuumMean_eq_sampled_recovery (a b : ℝ) :
    let u := sampledVelocity a b
    let stretching := mean Triad.layout Triad.admitted IntegerStencil.unitSpacing u
    let advection := centeredAdvectionWork Triad.layout Triad.admitted IntegerStencil.unitSpacing u
    TriadContinuum.continuumMean a b =
      (8 / 9 : ℝ) * theta ^ 3 * Real.sin theta * (4 * advection - stretching) := by
  dsimp only
  rw [sampledVelocity_eq_real, TriadFamily.reconstruction, TriadContinuum.continuumMean_eq]
  ring

/-- The two discrete rates have opposite signs on exact samples of a
continuum field with positive stretching. -/
theorem sampled_three_signs :
    let u := sampledVelocity 1 (-3)
    let stretching := mean Triad.layout Triad.admitted IntegerStencil.unitSpacing u
    let advection := centeredAdvectionWork Triad.layout Triad.admitted IntegerStencil.unitSpacing u
    0 < TriadContinuum.continuumMean 1 (-3) ∧
      MomentumTransport.divergence Triad.layout Triad.admitted IntegerStencil.unitSpacing u = 0 ∧
      stretching < 0 ∧ 0 < advection ∧ 0 < 4 * advection - stretching := by
  dsimp only
  have samples : sampledVelocity 1 (-3) = Triad.velocity 1 (-3) := by
    simpa using sampledVelocity_eq 1 (-3)
  rw [samples, Triad.fixture_three.1, Triad.fixture_three.2.1, Triad.fixture_three.2.2]
  exact ⟨TriadContinuum.continuumMean_positive (-3), by norm_num⟩

/-- Both discrete rates are negative on exact samples of a continuum field
with positive stretching. The corrected combination is positive. -/
theorem sampled_seven_signs :
    let u := sampledVelocity 1 (-7)
    let stretching := mean Triad.layout Triad.admitted IntegerStencil.unitSpacing u
    let advection := centeredAdvectionWork Triad.layout Triad.admitted IntegerStencil.unitSpacing u
    0 < TriadContinuum.continuumMean 1 (-7) ∧
      MomentumTransport.divergence Triad.layout Triad.admitted IntegerStencil.unitSpacing u = 0 ∧
      stretching < 0 ∧ advection < 0 ∧ 0 < 4 * advection - stretching := by
  dsimp only
  have samples : sampledVelocity 1 (-7) = Triad.velocity 1 (-7) := by
    simpa using sampledVelocity_eq 1 (-7)
  rw [samples, Triad.fixture_seven.1, Triad.fixture_seven.2.1, Triad.fixture_seven.2.2]
  exact ⟨TriadContinuum.continuumMean_positive (-7), by norm_num⟩

end
end Navier.Grid3.VortexStretching.TriadFaceSamples

/-- info: 'Navier.Grid3.VortexStretching.TriadFaceSamples.sampledVelocity_eq_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFaceSamples.sampledVelocity_eq_real

/-- info: 'Navier.Grid3.VortexStretching.TriadFaceSamples.sampledVelocity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFaceSamples.sampledVelocity_eq

/-- info: 'Navier.Grid3.VortexStretching.TriadFaceSamples.continuumMean_eq_sampled_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFaceSamples.continuumMean_eq_sampled_recovery

/-- info: 'Navier.Grid3.VortexStretching.TriadFaceSamples.sampled_three_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFaceSamples.sampled_three_signs

/-- info: 'Navier.Grid3.VortexStretching.TriadFaceSamples.sampled_seven_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadFaceSamples.sampled_seven_signs
