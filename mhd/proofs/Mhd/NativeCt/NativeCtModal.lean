import Mhd.NativeCt.NativeCtModePressure
import Mhd.NativeCt.NativeCtModeStencil

/-! Fourier reduction of the native pressure load and staggered CT tangent. -/

namespace Mhd.NativeCtModal

open Mhd.NativeCt (FieldOf)
open Mhd.NativeCtModePressure
open Mhd.NativeCtModeStencil
open Mhd.NativeCtPhase
open Mhd.CompatibleInductionBand
open Mhd.HallAdjoint.Periodic (Wraps cartesian)
open scoped BigOperators Matrix

noncomputable section

structure Material where
  density : ℝ
  permeability : ℝ
  kinematicViscosity : ℝ
  magneticDiffusivity : ℝ
  density_pos : 0 < density
  permeability_pos : 0 < permeability
  viscosity_nonneg : 0 ≤ kinematicViscosity
  diffusivity_nonneg : 0 ≤ magneticDiffusivity

/-- Physical magnetic field per unit magnetic amplitude in velocity coordinates. -/
def Material.magneticScale (m : Material) : ℝ := Real.sqrt (m.permeability * m.density)

private theorem Material.magneticScale_sq (m : Material) :
    m.magneticScale ^ 2 = m.permeability * m.density :=
  Real.sq_sqrt (mul_pos m.permeability_pos m.density_pos).le

variable {Site : Type*} {w : Wraps Site} {k h : Fin 3 → ℝ}

private theorem volume_pos (hh : ∀ i, 0 < h i) : 0 < volume h := by
  exact mul_pos (mul_pos (hh 0) (hh 1)) (hh 2)

def stiffness (k h : Fin 3 → ℝ) : ℝ :=
  dot (differenceSymbol k h) (differenceSymbol k h)

def signedExchange (k h v : Fin 3 → ℝ) : ℝ := dot (exchangeSymbol k h) v

theorem normal_dot (k h : Fin 3 → ℝ) : dotProduct (dVec k h) (dVec k h) = (stiffness k h : ℂ) := by
  simp only [dotProduct, dVec, stiffness, dot, Complex.ofReal_sum, Complex.ofReal_mul]

theorem normal_nondegenerate {k h : Fin 3 → ℝ} (positive : 0 < stiffness k h) :
    dotProduct (dVec k h) (dVec k h) ≠ 0 := by
  rw [normal_dot]
  exact Complex.ofReal_ne_zero.mpr positive.ne'

def lorentzAmplitude (k h v : Fin 3 → ℝ) (b : Amplitude) : Amplitude :=
  Complex.I • ((dVec k h ⨯₃ b) ⨯₃ couplingVec k h v)

def viscousAmplitude (m : Material) (k h : Fin 3 → ℝ) (u : Amplitude) : Amplitude :=
  ((m.kinematicViscosity : ℂ) * (↑(∑ i, centeredDifferenceSymbol k h i) : ℂ)) • u

private theorem smul_fluxMode {θ : Fin 3 → ℝ} (c : Character w θ) (h : Fin 3 → ℝ)
    (a S : ℂ) (b : Amplitude) : a • fluxMode c h S b = fluxMode c h (a * S) b := by
  unfold fluxMode
  rw [← faceMode_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem fluxMode_smul_amplitude {θ : Fin 3 → ℝ} (c : Character w θ) (h : Fin 3 → ℝ)
    (a S : ℂ) (b : Amplitude) : fluxMode c h (a * S) b = fluxMode c h S (a • b) := by
  unfold fluxMode
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem fluxMode_add {θ : Fin 3 → ℝ} (c : Character w θ) (h : Fin 3 → ℝ)
    (S : ℂ) (a b : Amplitude) : fluxMode c h S (a + b) = fluxMode c h S a + fluxMode c h S b := by
  unfold fluxMode
  rw [← faceMode_add]
  congr 1
  funext i
  simp only [Pi.add_apply, mul_add]

/-- Native acceleration and face-flux rate at a supplied cell pressure amplitude.
`v` is Alfvén velocity, and the native guide is `sqrt(μρ) v`. -/
def ratesAtPressure (c : Character w (angle k h)) (m : Material) (v : Fin 3 → ℝ)
    (u b : Amplitude) (p : ℂ) : FieldOf ℂ Site × FieldOf ℂ Site :=
  let V : ℂ := volume h
  let scale : ℂ := m.magneticScale
  let guide := guideTriple scale v
  let velocity := faceMode c u
  let flux := fluxMode c h scale b
  let j := NativeCt.current w (spacingTriple h) flux
  (((m.kinematicViscosity : ℂ) / V ^ 2) • NativeCt.viscousForce w (spacingTriple h) velocity +
    (1 / (2 * (m.permeability : ℂ) * (m.density : ℂ) * V ^ 2)) •
      NativeCt.lorentz w (spacingTriple h) guide j +
    (1 / ((m.density : ℂ) * V)) • NativeCt.pressureForce w (spacingTriple h) (cellMode c p),
    (1 / 2 : ℂ) • NativeCt.motionalRate w (spacingTriple h) guide velocity +
      ((m.magneticDiffusivity : ℂ) / V ^ 2) • NativeCt.resistiveRate w (spacingTriple h) j)

/-- The native fields at a single frequency before solving for pressure. -/
theorem ratesAtPressure_mode (c : Character w (angle k h)) (m : Material) (v : Fin 3 → ℝ)
    (u b : Amplitude) (p : ℂ) (hh : ∀ i, 0 < h i) :
    ratesAtPressure c m v u b p =
      (faceMode c (viscousAmplitude m k h u +
        pressureAccelerated m.density (dVec k h) (lorentzAmplitude k h v b) p),
       fluxMode c h m.magneticScale (Complex.I • (dVec k h ⨯₃ (u ⨯₃ couplingVec k h v)) +
          (m.magneticDiffusivity : ℂ) • (dVec k h ⨯₃ (dVec k h ⨯₃ b)))) := by
  have hn (i) := (hh i).ne'
  have hV : (volume h : ℂ) ≠ 0 := by exact_mod_cast (volume_pos hh).ne'
  have hρ : (m.density : ℂ) ≠ 0 := by exact_mod_cast m.density_pos.ne'
  have hμ : (m.permeability : ℂ) ≠ 0 := by exact_mod_cast m.permeability_pos.ne'
  have hs : (m.magneticScale : ℂ) * (m.magneticScale : ℂ) =
      (m.permeability : ℂ) * (m.density : ℂ) := by
    exact_mod_cast (show m.magneticScale * m.magneticScale =
      m.permeability * m.density by rw [← pow_two, m.magneticScale_sq])
  simp only [ratesAtPressure, viscousForce_mode c hn, lorentz_mode c hn, pressureForce_mode c hn,
    motionalRate_mode c hn, resistiveRate_mode c hn, Prod.mk.injEq]
  constructor
  · rw [← faceMode_smul, ← faceMode_smul, ← faceMode_smul, ← faceMode_add, ← faceMode_add]
    congr 1
    simp only [viscousAmplitude, pressureAccelerated, lorentzAmplitude, smul_smul]
    have viscous :
        (m.kinematicViscosity / (volume h : ℂ) ^ 2) *
          ((volume h : ℂ) ^ 2 * ↑(∑ i, centeredDifferenceSymbol k h i)) =
          (m.kinematicViscosity : ℂ) * ↑(∑ i, centeredDifferenceSymbol k h i) := by
      field_simp
    have lorentz :
        (1 / (2 * (m.permeability : ℂ) * (m.density : ℂ) * (volume h : ℂ) ^ 2)) *
          (2 * (volume h : ℂ) ^ 2 * (m.magneticScale : ℂ) * (m.magneticScale : ℂ)) = 1 := by
      rw [show 2 * (volume h : ℂ) ^ 2 * (m.magneticScale : ℂ) * (m.magneticScale : ℂ) =
        2 * (volume h : ℂ) ^ 2 * ((m.magneticScale : ℂ) * (m.magneticScale : ℂ)) by ring, hs]
      field_simp
    have pressure : (1 / ((m.density : ℂ) * (volume h : ℂ))) *
        ((volume h : ℂ) * (-Complex.I) * p) = -Complex.I * p / (m.density : ℂ) := by
      field_simp
    rw [viscous, pressure]
    simp only [← mul_assoc, lorentz, one_mul, add_assoc]
  · rw [smul_fluxMode, smul_fluxMode]
    have ideal : (1 / 2 : ℂ) * (2 * (m.magneticScale : ℂ)) = m.magneticScale := by ring
    have resistive : ((m.magneticDiffusivity : ℂ) / (volume h : ℂ) ^ 2) *
        ((volume h : ℂ) ^ 2 * m.magneticScale) =
        (m.magneticDiffusivity : ℂ) * m.magneticScale := by field_simp
    rw [ideal, resistive, fluxMode_smul_amplitude, ← fluxMode_add]

/-- The actual native velocity-divergence equation determines the cell pressure
amplitude uniquely for a transverse input at this mode. -/
theorem pressure_mode_iff [Nonempty Site] (c : Character w (angle k h)) (m : Material)
    (v : Fin 3 → ℝ) (u b : Amplitude) (p : ℂ) (hh : ∀ i, 0 < h i)
    (hd : 0 < stiffness k h) (hu : dotProduct (dVec k h) u = 0) :
    NativeCt.velocityDivergence w (spacingTriple h) (ratesAtPressure c m v u b p).1 = 0 ↔
      p = recoverPressure m.density (dVec k h) (lorentzAmplitude k h v b)
        (normal_nondegenerate hd) := by
  rw [ratesAtPressure_mode c m v u b p hh]
  change NativeCt.velocityDivergence w (spacingTriple h) (faceMode c
    (viscousAmplitude m k h u + pressureAccelerated m.density (dVec k h)
      (lorentzAmplitude k h v b) p)) = 0 ↔ _
  rw [velocityDivergence_mode c (fun i ↦ (hh i).ne'),
    ← cellMode_zero c, (cellMode_injective c).eq_iff,
    dotProduct_add, viscousAmplitude, dotProduct_smul, hu, smul_zero, zero_add]
  have nonzero : (volume h : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (volume_pos hh).ne') Complex.I_ne_zero
  rw [mul_eq_zero, or_iff_right nonzero]
  exact pressure_unique m.density m.density_pos.ne' _ _ _ p

/-- The nonzero-frequency pressure is already in the mean-zero gauge. -/
theorem pressure_mode_sum_zero [Fintype Site] (c : Character w (angle k h))
    (hd : 0 < stiffness k h) (p : ℂ) : (∑ s, cellMode c p s) = 0 := by
  obtain ⟨axis, nonzero⟩ := exists_pivot (dVec k h) (normal_nondegenerate hd)
  have sine : Real.sin (angle k h axis / 2) ≠ 0 := by
    intro hz
    apply nonzero
    simp only [dVec, differenceSymbol, angle] at hz ⊢
    rw [hz, mul_zero, zero_div, Complex.ofReal_zero]
  have stepNe : half (angle k h axis) ^ 2 - 1 ≠ 0 := by
    rw [half_forward_sub]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (by exact_mod_cast sine)) (half_ne _)
  let shift : Equiv.Perm Site := ![w.x, w.y, w.z] axis
  have phase (s : Site) : c.anchor (shift s) = half (angle k h axis) ^ 2 * c.anchor s := by
    fin_cases axis
    · exact c.shift_x s
    · exact c.shift_y s
    · exact c.shift_z s
  have sumPhase : (∑ s, c.anchor s) = half (angle k h axis) ^ 2 * ∑ s, c.anchor s := by
    rw [Finset.mul_sum, ← (Equiv.sum_comp shift c.anchor)]
    exact Finset.sum_congr rfl (fun s _ ↦ phase s)
  have zero : (∑ s, c.anchor s) = 0 := by
    have product : (half (angle k h axis) ^ 2 - 1) * ∑ s, c.anchor s = 0 := by
      rw [sub_mul, one_mul, ← sumPhase, sub_self]
    exact (mul_eq_zero.mp product).resolve_left stepNe
  simp only [cellMode, ← Finset.mul_sum, zero, mul_zero]

/-- For transverse initial amplitudes, recovering pressure from the longitudinal
Lorentz load yields the signed velocity and induction generator. -/
theorem projected_mode (c : Character w (angle k h)) (m : Material) (v : Fin 3 → ℝ)
    (u b : Amplitude) (hh : ∀ i, 0 < h i) (hd : 0 < stiffness k h)
    (hu : dotProduct (dVec k h) u = 0) (hb : dotProduct (dVec k h) b = 0) :
    let d := dVec k h
    let p := recoverPressure m.density d (lorentzAmplitude k h v b) (normal_nondegenerate hd)
    let ω := signedExchange k h v
    let q := stiffness k h
    ratesAtPressure c m v u b p =
      (faceMode c ((-(m.kinematicViscosity : ℂ) * q) • u + (Complex.I * ω) • b),
       fluxMode c h m.magneticScale ((Complex.I * ω) • u + (-(m.magneticDiffusivity : ℂ) * q) • b)) := by
  intro d p ω q
  rw [ratesAtPressure_mode c m v u b p hh, recovered_pressure_projects m.density m.density_pos.ne']
  have block := uniform_ct_projected_block k h v m.kinematicViscosity m.magneticDiffusivity u b
    (fun i ↦ (hh i).ne') hd.ne' hu hb
  exact congrArg (fun out : Amplitude × Amplitude ↦
    (faceMode c out.1, fluxMode c h m.magneticScale out.2)) block

/-- Both transfer directions vanish at a CT null. A nonzero discrete
wavenumber retains the two diffusion terms, including at aligned Nyquist. -/
theorem projected_null (c : Character w (angle k h)) (m : Material) (v : Fin 3 → ℝ)
    (u b : Amplitude) (hh : ∀ i, 0 < h i) (hd : 0 < stiffness k h)
    (hu : dotProduct (dVec k h) u = 0) (hb : dotProduct (dVec k h) b = 0)
    (null : signedExchange k h v = 0) :
    let p := recoverPressure m.density (dVec k h) (lorentzAmplitude k h v b)
      (normal_nondegenerate hd)
    ratesAtPressure c m v u b p =
      (faceMode c ((-(m.kinematicViscosity : ℂ) * stiffness k h) • u),
       fluxMode c h m.magneticScale ((-(m.magneticDiffusivity : ℂ) * stiffness k h) • b)) := by
  simpa only [null, Complex.ofReal_zero, mul_zero, zero_smul, add_zero, zero_add] using
    projected_mode c m v u b hh hd hu hb

/-- At zero stiffness the three amplitudes of each field are free. The rates
vanish for any pressure amplitude at the same mode. The Cartesian mode is
spatially constant. -/
theorem zero_stiffness_rates (c : Character w (angle k h)) (m : Material)
    (v : Fin 3 → ℝ) (u b : Amplitude) (p : ℂ) (hh : ∀ i, 0 < h i)
    (hd : stiffness k h = 0) :
    ratesAtPressure c m v u b p = (0, 0) := by
  have sum : (∑ i, (differenceSymbol k h i) ^ 2) = 0 := by
    simpa only [stiffness, dot, pow_two] using hd
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    sq_nonneg (differenceSymbol k h i))).mp sum
  have dZero : dVec k h = 0 := by
    funext i
    have sq := each i (Finset.mem_univ i)
    have coord : differenceSymbol k h i = 0 := by
      rwa [pow_two, mul_self_eq_zero] at sq
    simp only [dVec, coord, Complex.ofReal_zero, Pi.zero_apply]
  have lapZero : (∑ i, centeredDifferenceSymbol k h i) = 0 := by
    rw [centered_laplacian_symbol k h (fun i ↦ (hh i).ne')]
    exact neg_eq_zero.mpr hd
  simp [ratesAtPressure_mode c m v u b p hh, viscousAmplitude, pressureAccelerated,
    lorentzAmplitude, dZero, lapZero, fluxMode]
  exact faceMode_zero c

/-- The two free transverse coordinates each see the same two-by-two block. -/
theorem two_polarizations (m : Material) (k h v : Fin 3 → ℝ)
    (u b : Amplitude) (pivot : Fin 3) (j : Fin 2) :
    let ω := signedExchange k h v
    let q := stiffness k h
    let c := pivot.succAbove j
    ![((-(m.kinematicViscosity : ℂ) * q) • u + (Complex.I * ω) • b) c,
      ((Complex.I * ω) • u + (-(m.magneticDiffusivity : ℂ) * q) • b) c] =
      transverseGenerator m.kinematicViscosity m.magneticDiffusivity q ω *ᵥ ![u c, b c] := by
  intro ω q i
  rw [transverseGenerator_mulVec]
  rfl

/-- On the two-dimensional transverse plane the actual native tangent splits
into two identical copies of the signed complex matrix. -/
theorem projected_polarizations (c : Character w (angle k h)) (m : Material) (v : Fin 3 → ℝ)
    (axis : Fin 3) (pivot : dVec k h axis ≠ 0) (u b : Fin 2 → ℂ)
    (hh : ∀ i, 0 < h i) (hd : 0 < stiffness k h) :
    let d := dVec k h
    let uMode := transverseExpansion d axis u
    let bMode := transverseExpansion d axis b
    let p := recoverPressure m.density d (lorentzAmplitude k h v bMode) (normal_nondegenerate hd)
    let generator := transverseGenerator m.kinematicViscosity m.magneticDiffusivity
      (stiffness k h) (signedExchange k h v)
    let update := fun j ↦ generator *ᵥ ![u j, b j]
    ratesAtPressure c m v uMode bMode p =
      (faceMode c (transverseExpansion d axis (fun j ↦ update j 0)),
       fluxMode c h m.magneticScale (transverseExpansion d axis (fun j ↦ update j 1))) := by
  intro d uMode bMode p generator update
  have hu : dotProduct d uMode = 0 := transverseExpansion_transverse d axis pivot u
  have hb : dotProduct d bMode = 0 := transverseExpansion_transverse d axis pivot b
  let ω := signedExchange k h v
  let q := stiffness k h
  let velocity : Amplitude := (-(m.kinematicViscosity : ℂ) * q) • uMode + (Complex.I * ω) • bMode
  let magnetic : Amplitude := (Complex.I * ω) • uMode + (-(m.magneticDiffusivity : ℂ) * q) • bMode
  have native : ratesAtPressure c m v uMode bMode p =
      (faceMode c velocity, fluxMode c h m.magneticScale magnetic) :=
    projected_mode c m v uMode bMode hh hd hu hb
  have hv : dotProduct d velocity = 0 := by
    simp only [velocity, dotProduct_add, dotProduct_smul, hu, hb, smul_zero, add_zero]
  have hm : dotProduct d magnetic = 0 := by
    simp only [magnetic, dotProduct_add, dotProduct_smul, hu, hb, smul_zero, add_zero]
  have coordinate (j : Fin 2) :
      ![velocity (axis.succAbove j), magnetic (axis.succAbove j)] = update j := by
    have eq := two_polarizations m k h v uMode bMode axis j
    change ![velocity (axis.succAbove j), magnetic (axis.succAbove j)] =
      generator *ᵥ ![uMode (axis.succAbove j), bMode (axis.succAbove j)] at eq
    simpa only [uMode, bMode, transverseExpansion, Fin.insertNth_apply_succAbove] using eq
  have representation (a : Amplitude) (ha : dotProduct d a = 0) :
      transverseExpansion d axis (fun j ↦ a (axis.succAbove j)) = a :=
    congrArg Subtype.val ((transverseCoordinates d axis pivot).right_inv ⟨a, ha⟩)
  have updateV : (fun j ↦ update j 0) = fun j ↦ velocity (axis.succAbove j) :=
    funext fun j ↦ (congrFun (coordinate j) 0).symm
  have updateM : (fun j ↦ update j 1) = fun j ↦ magnetic (axis.succAbove j) :=
    funext fun j ↦ (congrFun (coordinate j) 1).symm
  rw [native, updateV, updateM, representation velocity hv, representation magnetic hm]

/-- Any Fourier bin gives a character at the physical wavenumber `θ / h`. -/
def binWavenumber (nx ny nz : ℕ) (bin : Fin 3 → ℤ) (h : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ binAngle nx ny nz bin i / h i

def binCharacter (nx ny nz : ℕ) (bin : Fin 3 → ℤ) (h : Fin 3 → ℝ) (hh : ∀ i, h i ≠ 0) :
    Character (cartesian nx ny nz) (angle (binWavenumber nx ny nz bin h) h) := by
  have phase : angle (binWavenumber nx ny nz bin h) h = binAngle nx ny nz bin := by
    funext i
    exact div_mul_cancel₀ _ (hh i)
  rw [phase]
  exact cartesianCharacter nx ny nz bin

/-- info: 'Mhd.NativeCtModal.pressure_mode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressure_mode_iff

/-- info: 'Mhd.NativeCtModal.projected_polarizations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projected_polarizations

/-- info: 'Mhd.NativeCtModal.zero_stiffness_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_stiffness_rates

end

end Mhd.NativeCtModal
