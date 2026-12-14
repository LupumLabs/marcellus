import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Magnetic damping of one MAC Fourier block

The inputs are physical staggered amplitudes and the real symbols of a constant-coefficient
periodic discretization. The unit normal represents the modified MAC wavevector. The zero
frequency uses the identity projections. The block calculation is algebraic and extends to
complex amplitudes by embedding the real coefficients. Work and heat below use real amplitudes
and are given per common face dual volume. Physical damping assumes positive real conductivity and density.
-/

namespace Max.ModalDamping

open Matrix
open scoped Matrix

abbrev Vec3 (K : Type*) := Fin 3 → K

section Algebra

variable {K : Type*} [CommRing K]

/-- Componentwise multiplication by the diagonal of the midpoint transfer. -/
def diagonalScale (factors u : Vec3 K) : Vec3 K := fun i => factors i * u i

/-- The diagonal of the classical adjugate, including when the transfer is singular. -/
def diagonalAdjugate (factors : Vec3 K) : Vec3 K :=
  ![factors 1 * factors 2, factors 2 * factors 0, factors 0 * factors 1]

/-- The reconstructed velocity vector at a face of normal orientation `k`. -/
def reconstruct (factors u : Vec3 K) (k : Fin 3) : Vec3 K :=
  factors k • diagonalScale factors u

/-- The normal motional field from the two applications of the transfer. -/
def motional (factors field u : Vec3 K) : Vec3 K :=
  fun k => (reconstruct factors u k ⨯₃ field) k

def effectiveField (factors field : Vec3 K) : Vec3 K :=
  diagonalScale (diagonalAdjugate factors) field

/-- The signed current coefficient seen by the native solenoidal plane. -/
def coefficient (normal factors field : Vec3 K) : K :=
  field ⬝ᵥ diagonalScale (diagonalAdjugate factors) normal

def Solenoidal (normal u : Vec3 K) : Prop := normal ⬝ᵥ u = 0

/-- For a unit normal, the projection onto the MAC solenoidal plane. The zero normal
also encodes the identity map used at the periodic mean. -/
def project (normal u : Vec3 K) : Vec3 K := u - (normal ⬝ᵥ u) • normal

theorem project_eq_self_of_solenoidal {normal u : Vec3 K} (hu : Solenoidal normal u) :
    project normal u = u := by
  simp [project, show normal ⬝ᵥ u = 0 from hu]

theorem project_solenoidal {normal : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1) (u : Vec3 K) :
    Solenoidal normal (project normal u) := by
  simp [Solenoidal, project, dotProduct_sub, dotProduct_smul, hUnit]

theorem project_idempotent {normal : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1) (u : Vec3 K) :
    project normal (project normal u) = project normal u :=
  project_eq_self_of_solenoidal (project_solenoidal hUnit u)

theorem project_pairing (normal u w : Vec3 K) :
    u ⬝ᵥ project normal w = project normal u ⬝ᵥ w := by
  simp only [project, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm u normal]
  ring

@[simp] theorem project_zero_normal (u : Vec3 K) : project 0 u = u := by
  simp [project]

@[simp] theorem project_zero (normal : Vec3 K) : project normal 0 = 0 := by
  simp [project]

theorem project_normal {normal : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1) :
    project normal normal = 0 := by
  simp [project, hUnit]

theorem project_smul (normal : Vec3 K) (r : K) (u : Vec3 K) :
    project normal (r • u) = r • project normal u := by
  simp [project, dotProduct_smul, smul_sub, smul_smul]

theorem project_sub (normal u w : Vec3 K) :
    project normal (u - w) = project normal u - project normal w := by
  simp only [project, dotProduct_sub, sub_smul]
  abel

theorem project_eq_zero_iff {normal u : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1) :
    project normal u = 0 ↔ ∃ r : K, u = r • normal := by
  constructor
  · intro h
    exact ⟨normal ⬝ᵥ u, sub_eq_zero.mp h⟩
  · rintro ⟨r, rfl⟩
    rw [project_smul, project_normal hUnit, smul_zero]

/-- Polynomial cofactor identity `A K_B A = K_(adj(A) B)`. -/
theorem motional_eq_cross (factors field u : Vec3 K) :
    motional factors field u = u ⨯₃ effectiveField factors field := by
  ext i
  fin_cases i <;>
    simp [motional, reconstruct, effectiveField, diagonalScale, diagonalAdjugate,
      cross_apply, Matrix.cons_val, smul_eq_mul] <;> ring

theorem coefficient_eq (normal factors field : Vec3 K) :
    coefficient normal factors field = effectiveField factors field ⬝ᵥ normal := by
  simp [coefficient, effectiveField, diagonalScale, vec3_dotProduct]
  ring

@[simp] theorem effectiveField_one (field : Vec3 K) : effectiveField 1 field = field := by
  ext i
  fin_cases i <;> simp [effectiveField, diagonalScale, diagonalAdjugate, Matrix.cons_val]

@[simp] theorem coefficient_neg_field (normal factors field : Vec3 K) :
    coefficient normal factors (-field) = -coefficient normal factors field := by
  simp [coefficient, neg_dotProduct]

/-- `motional factors field` applied to the current is the negative transpose return.
The minus sign is fixed by the Lorentz work pairing with the forward motional field. -/
theorem return_pairing (factors field u j : Vec3 K) :
    u ⬝ᵥ motional factors field j = -(motional factors field u ⬝ᵥ j) := by
  rw [motional_eq_cross, motional_eq_cross, dotProduct_comm (u ⨯₃ _) j,
    triple_product_permutation u j, ← cross_anticomm, dotProduct_neg]

private theorem cross_right_cross (u v w : Vec3 K) :
    u ⨯₃ (v ⨯₃ w) = (u ⬝ᵥ w) • v - (u ⬝ᵥ v) • w := by
  ext i
  fin_cases i <;> simp [cross_apply, vec3_dotProduct, Matrix.cons_val, smul_eq_mul] <;> ring

private theorem cross_left_cross (u v w : Vec3 K) :
    (u ⨯₃ v) ⨯₃ w = (u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u := by
  rw [← cross_anticomm w (u ⨯₃ v), cross_right_cross, neg_sub,
    dotProduct_comm w u, dotProduct_comm w v]

theorem project_cross {normal u : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1)
    (hu : Solenoidal normal u) (b : Vec3 K) :
    project normal (u ⨯₃ b) = (b ⬝ᵥ normal) • (u ⨯₃ normal) := by
  have project_eq (w : Vec3 K) : project normal w = (normal ⨯₃ w) ⨯₃ normal := by
    simp [project, cross_left_cross, hUnit, dotProduct_comm w normal]
  rw [project_eq, cross_right_cross, show normal ⬝ᵥ u = 0 from hu, zero_smul, sub_zero,
    LinearMap.map_smul₂, dotProduct_comm normal b]

/-- Electric elimination uses a unit normal on a nonzero mode and zero at the periodic mean. -/
def current (sigma : K) (electric factors field u : Vec3 K) : Vec3 K :=
  sigma • project electric (motional factors field u)

theorem current_solenoidal (sigma : K) {electric : Vec3 K}
    (hUnit : electric ⬝ᵥ electric = 1) (factors field u : Vec3 K) :
    Solenoidal electric (current sigma electric factors field u) := by
  rw [Solenoidal, current, dotProduct_smul,
    show electric ⬝ᵥ project electric (motional factors field u) = 0 from
      project_solenoidal hUnit _, smul_zero]

/-- The signed normal current density (A/m²) on the native solenoidal plane. -/
theorem current_eq (sigma : K) {normal u : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1)
    (hu : Solenoidal normal u) (factors field : Vec3 K) :
    current sigma normal factors field u =
      (sigma * coefficient normal factors field) • (u ⨯₃ normal) := by
  rw [current, motional_eq_cross, project_cross hUnit hu, coefficient_eq, smul_smul]

end Algebra

section Field

variable {K : Type*} [Field K]

/-- Native Lorentz acceleration before the fluid pressure projection. -/
def rawAcceleration (rho : K) (factors field j : Vec3 K) : Vec3 K :=
  rho⁻¹ • motional factors field j

/-- Full velocity-space operator, with input and output fluid projections and a separate
electric projection applied to the motional field. -/
def acceleration (sigma rho : K) (fluid electric factors field u : Vec3 K) : Vec3 K :=
  project fluid <| rawAcceleration rho factors field <|
    current sigma electric factors field (project fluid u)

def amplitudeRate (sigma rho : K) (normal factors field : Vec3 K) : K :=
  sigma / rho * coefficient normal factors field ^ 2

theorem rawAcceleration_eq (sigma rho : K) {normal u : Vec3 K}
    (hUnit : normal ⬝ᵥ normal = 1) (hu : Solenoidal normal u) (factors field : Vec3 K) :
    rawAcceleration rho factors field (current sigma normal factors field u) =
      (sigma / rho * coefficient normal factors field) •
        ((u ⬝ᵥ effectiveField factors field) • normal - coefficient normal factors field • u) := by
  rw [rawAcceleration, current_eq sigma hUnit hu, motional_eq_cross, LinearMap.map_smul₂,
    cross_left_cross, dotProduct_comm normal (effectiveField factors field),
    ← coefficient_eq, smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- With matching projection normals the full operator is the negative amplitude rate
times the native solenoidal projector. All diagonal transfer factors are allowed. -/
theorem acceleration_eq (sigma rho : K) {normal : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1)
    (factors field u : Vec3 K) :
    acceleration sigma rho normal normal factors field u =
      (-amplitudeRate sigma rho normal factors field) • project normal u := by
  rw [acceleration, rawAcceleration_eq sigma rho hUnit (project_solenoidal hUnit u),
    project_smul, project_sub, project_smul, project_smul, project_normal hUnit,
    smul_zero, zero_sub, project_idempotent hUnit]
  ext i
  simp [amplitudeRate, smul_eq_mul]
  ring

/-- Both native solenoidal polarizations have the same signed acceleration coefficient. -/
theorem acceleration_eq_of_solenoidal (sigma rho : K) {normal u : Vec3 K}
    (hUnit : normal ⬝ᵥ normal = 1) (hu : Solenoidal normal u) (factors field : Vec3 K) :
    acceleration sigma rho normal normal factors field u =
      (-amplitudeRate sigma rho normal factors field) • u := by
  rw [acceleration_eq sigma rho hUnit, project_eq_self_of_solenoidal hu]

/-- The full-space magnetic kernel consists of the gradient line when the coefficient is
nonzero. A zero coefficient annihilates the full block. -/
theorem acceleration_zero_iff {sigma rho : K} (hSigma : sigma ≠ 0) (hRho : rho ≠ 0)
    {normal : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1) (factors field u : Vec3 K) :
    acceleration sigma rho normal normal factors field u = 0 ↔
      coefficient normal factors field = 0 ∨ ∃ r : K, u = r • normal := by
  simp [acceleration_eq sigma rho hUnit, amplitudeRate, smul_eq_zero, hSigma, hRho,
    project_eq_zero_iff hUnit]

/-- Inside the native plane the kernel is trivial or the entire plane, according to
whether the signed coefficient is nonzero or zero. -/
theorem acceleration_zero_iff_of_solenoidal {sigma rho : K} (hSigma : sigma ≠ 0)
    (hRho : rho ≠ 0) {normal u : Vec3 K} (hUnit : normal ⬝ᵥ normal = 1)
    (hu : Solenoidal normal u) (factors field : Vec3 K) :
    acceleration sigma rho normal normal factors field u = 0 ↔
      coefficient normal factors field = 0 ∨ u = 0 := by
  simp [acceleration_eq_of_solenoidal sigma rho hUnit hu, amplitudeRate, smul_eq_zero,
    hSigma, hRho]

/-- For nonzero conductivity, a nonzero native solenoidal polarization has zero current
exactly at a zero of the signed coefficient. -/
theorem current_zero_iff {sigma : K} (hSigma : sigma ≠ 0) {normal u : Vec3 K}
    (hUnit : normal ⬝ᵥ normal = 1) (hu : Solenoidal normal u) (factors field : Vec3 K) :
    current sigma normal factors field u = 0 ↔ coefficient normal factors field = 0 ∨ u = 0 := by
  have hCross : u ⨯₃ normal = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hDouble : (u ⨯₃ normal) ⨯₃ normal = -u := by
        rw [cross_left_cross, dotProduct_comm u normal, show normal ⬝ᵥ u = 0 from hu,
          hUnit, zero_smul, one_smul, zero_sub]
      simpa [h] using hDouble.symm
    · rintro rfl
      simp
  simp [current_eq sigma hUnit hu, smul_eq_zero, hSigma, hCross]

/-- Current distinguishes opposite imposed fields even when the damping operator agrees. -/
theorem reversedField_current_and_acceleration (sigma rho : K) {normal u : Vec3 K}
    (hUnit : normal ⬝ᵥ normal = 1) (hu : Solenoidal normal u) (factors field : Vec3 K) :
    current sigma normal factors (-field) u = -current sigma normal factors field u ∧
      acceleration sigma rho normal normal factors (-field) u =
        acceleration sigma rho normal normal factors field u := by
  constructor
  · simp [current_eq sigma hUnit hu, mul_neg, neg_smul]
  · simp [acceleration_eq sigma rho hUnit, amplitudeRate]

/-- The zero-frequency electric solve leaves the uniform motional current intact. -/
theorem mean_current (sigma : K) (field u : Vec3 K) :
    current sigma 0 1 field u = sigma • (u ⨯₃ field) := by
  simp [current, motional_eq_cross]

/-- Mean acceleration is zero along the imposed field. On real transverse velocity its
signed coefficient is `−(σ/ρ) |B|²`. -/
theorem mean_acceleration (sigma rho : K) (field u : Vec3 K) :
    acceleration sigma rho 0 0 1 field u =
      (sigma / rho) • ((u ⬝ᵥ field) • field - (field ⬝ᵥ field) • u) := by
  simp [acceleration, mean_current, rawAcceleration, motional_eq_cross, cross_left_cross,
    smul_smul, div_eq_mul_inv, mul_comm]

end Field

section ComplexAmplitude

/-- A real block coefficient embedded in the complex Fourier amplitude space. -/
def complexify (u : Vec3 ℝ) : Vec3 ℂ := Complex.ofRealHom ∘ u

private theorem complexify_unit {normal : Vec3 ℝ} (hUnit : normal ⬝ᵥ normal = 1) :
    complexify normal ⬝ᵥ complexify normal = 1 := by
  rw [complexify, ← Complex.ofRealHom.map_dotProduct, hUnit, map_one]

private theorem coefficient_complexify (normal factors field : Vec3 ℝ) :
    coefficient (complexify normal) (complexify factors) (complexify field) =
      (↑(coefficient normal factors field) : ℂ) := by
  simp [coefficient, diagonalScale, diagonalAdjugate, vec3_dotProduct,
    complexify, Function.comp_def, Matrix.cons_val]

/-- Signed normal current for arbitrary complex amplitudes in the solenoidal plane. -/
theorem complex_current_eq (sigma : ℝ) {normal : Vec3 ℝ} (hUnit : normal ⬝ᵥ normal = 1)
    (factors field : Vec3 ℝ) {u : Vec3 ℂ} (hu : Solenoidal (complexify normal) u) :
    current (sigma : ℂ) (complexify normal) (complexify factors) (complexify field) u =
      ((sigma * coefficient normal factors field : ℝ) : ℂ) •
        (u ⨯₃ complexify normal) := by
  rw [current_eq (sigma : ℂ) (complexify_unit hUnit) hu, coefficient_complexify,
    Complex.ofReal_mul]

/-- The modal acceleration on complex amplitudes has the same real damping rate. -/
theorem complex_acceleration_eq (sigma rho : ℝ) {normal : Vec3 ℝ}
    (hUnit : normal ⬝ᵥ normal = 1) (factors field : Vec3 ℝ) (u : Vec3 ℂ) :
    acceleration (sigma : ℂ) (rho : ℂ) (complexify normal) (complexify normal)
      (complexify factors) (complexify field) u =
        ((-amplitudeRate sigma rho normal factors field : ℝ) : ℂ) •
          project (complexify normal) u := by
  rw [acceleration_eq (sigma : ℂ) (rho : ℂ) (complexify_unit hUnit)]
  simp [amplitudeRate, coefficient_complexify]

end ComplexAmplitude

section RealWork

/-- Magnetic mechanical power per common face dual volume. -/
def mechanicalWork (rho : ℝ) (u a : Vec3 ℝ) : ℝ := rho * (u ⬝ᵥ a)

/-- Normal-current Joule heat per common face dual volume. -/
noncomputable def jouleHeat (sigma : ℝ) (j : Vec3 ℝ) : ℝ := (j ⬝ᵥ j) / sigma

theorem amplitudeRate_nonneg {sigma rho : ℝ} (hSigma : 0 ≤ sigma) (hRho : 0 ≤ rho)
    (normal factors field : Vec3 ℝ) : 0 ≤ amplitudeRate sigma rho normal factors field :=
  mul_nonneg (div_nonneg hSigma hRho) (sq_nonneg _)

/-- Exact work/heat balance holds with a different unit electric normal as well. -/
theorem work_eq_neg_heat {sigma rho : ℝ} (hSigma : sigma ≠ 0) (hRho : rho ≠ 0)
    {fluid electric u : Vec3 ℝ} (hElectric : electric ⬝ᵥ electric = 1)
    (hu : Solenoidal fluid u) (factors field : Vec3 ℝ) :
    mechanicalWork rho u (acceleration sigma rho fluid electric factors field u) =
      -jouleHeat sigma (current sigma electric factors field u) := by
  let m := motional factors field u
  let p := project electric m
  have hPair : m ⬝ᵥ p = p ⬝ᵥ p := by
    calc
      m ⬝ᵥ p = m ⬝ᵥ project electric p := by rw [show project electric p = p from
        project_idempotent hElectric m]
      _ = p ⬝ᵥ p := project_pairing electric m p
  have hWork : u ⬝ᵥ acceleration sigma rho fluid electric factors field u =
      -(rho⁻¹ * (sigma * (p ⬝ᵥ p))) := by
    rw [acceleration, project_eq_self_of_solenoidal hu, project_pairing,
      project_eq_self_of_solenoidal hu, rawAcceleration, dotProduct_smul, return_pairing]
    change rho⁻¹ * (-(m ⬝ᵥ (sigma • p))) = _
    rw [dotProduct_smul, hPair]
    simp
  rw [mechanicalWork, hWork]
  change rho * -(rho⁻¹ * (sigma * (p ⬝ᵥ p))) = -(((sigma • p) ⬝ᵥ (sigma • p)) / sigma)
  rw [dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  field_simp

theorem work_nonpos {sigma rho : ℝ} (hSigma : 0 < sigma) (hRho : rho ≠ 0)
    {fluid electric u : Vec3 ℝ} (hElectric : electric ⬝ᵥ electric = 1)
    (hu : Solenoidal fluid u) (factors field : Vec3 ℝ) :
    mechanicalWork rho u (acceleration sigma rho fluid electric factors field u) ≤ 0 := by
  rw [work_eq_neg_heat hSigma.ne' hRho hElectric hu, neg_nonpos, jouleHeat]
  apply div_nonneg _ hSigma.le
  rw [vec3_dotProduct]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- A unit axis mode gives identical mechanical work with opposite nonzero current. -/
theorem equal_work_opposite_current :
    let normal : Vec3 ℝ := ![0, 0, 1]
    let u : Vec3 ℝ := ![1, 0, 0]
    current 1 normal 1 normal u = ![0, -1, 0] ∧
      current 1 normal 1 (-normal) u = ![0, 1, 0] ∧
      mechanicalWork 1 u (acceleration 1 1 normal normal 1 normal u) =
        mechanicalWork 1 u (acceleration 1 1 normal normal 1 (-normal) u) := by
  intro normal u
  have hUnit : normal ⬝ᵥ normal = 1 := by norm_num [normal, vec3_dotProduct, Matrix.cons_val]
  have hu : Solenoidal normal u := by norm_num [Solenoidal, normal, u, vec3_dotProduct, Matrix.cons_val]
  have hCurrent : current 1 normal 1 normal u = ![0, -1, 0] := by
    rw [current_eq 1 hUnit hu, coefficient_eq, effectiveField_one, hUnit, mul_one, one_smul]
    ext i
    fin_cases i <;> norm_num [cross_apply, normal, u, Matrix.cons_val]
    rfl
  obtain ⟨hNeg, hSame⟩ := reversedField_current_and_acceleration (1 : ℝ) 1 hUnit hu 1 normal
  refine ⟨hCurrent, ?_, ?_⟩
  · rw [hNeg, hCurrent]
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val]
  · rw [hSame]

end RealWork

section MixedProjection

/-- For an unfiltered transfer and a field perpendicular to the fluid normal, a velocity
parallel to the field gives zero current. The other polarization exposes any part of the
fluid normal retained by the electric projection. -/
theorem mixedProjection_kernel_current (sigma : ℝ) {fluid electric field : Vec3 ℝ}
    (hField : Solenoidal fluid field) :
    current sigma electric 1 field field = 0 ∧
      current sigma electric 1 field (fluid ⨯₃ field) =
        (-(sigma * (field ⬝ᵥ field))) • project electric fluid := by
  constructor
  · simp [current, motional_eq_cross]
  · rw [current, motional_eq_cross, effectiveField_one, cross_left_cross,
      show fluid ⬝ᵥ field = 0 from hField, zero_smul, zero_sub, ← neg_smul,
      project_smul, smul_smul, mul_neg]

/-- The first polarization has zero work. With positive conductivity the second has
negative work whenever the field and the projected fluid normal are both nonzero. -/
theorem mixedProjection_kernel_work {sigma rho : ℝ} (hSigma : sigma ≠ 0) (hRho : rho ≠ 0)
    {fluid electric field : Vec3 ℝ} (hElectric : electric ⬝ᵥ electric = 1)
    (hField : Solenoidal fluid field) :
    mechanicalWork rho field (acceleration sigma rho fluid electric 1 field field) = 0 ∧
      mechanicalWork rho (fluid ⨯₃ field)
          (acceleration sigma rho fluid electric 1 field (fluid ⨯₃ field)) =
        -(sigma * (field ⬝ᵥ field) ^ 2 * (project electric fluid ⬝ᵥ project electric fluid)) := by
  obtain ⟨hFirst, hSecond⟩ := mixedProjection_kernel_current sigma (electric := electric) hField
  constructor
  · simp [work_eq_neg_heat hSigma hRho hElectric hField, hFirst, jouleHeat]
  · have hSol : Solenoidal fluid (fluid ⨯₃ field) := dot_self_cross fluid field
    rw [work_eq_neg_heat hSigma hRho hElectric hSol, hSecond, jouleHeat,
      dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    field_simp

/-- Matching projection planes are necessary and sufficient for the unfiltered response
to be scalar on the whole native solenoidal plane for every imposed field. -/
theorem unitTransfer_allFields_scalar_iff {sigma rho : ℝ} (hSigma : sigma ≠ 0) (hRho : rho ≠ 0)
    {fluid electric : Vec3 ℝ} (hFluid : fluid ⬝ᵥ fluid = 1) (hElectric : electric ⬝ᵥ electric = 1) :
    (∀ field : Vec3 ℝ, ∃ rate : ℝ, ∀ u : Vec3 ℝ, Solenoidal fluid u →
      acceleration sigma rho fluid electric 1 field u = rate • u) ↔
      project electric fluid = 0 := by
  constructor
  · intro hScalar
    by_contra hDirection
    obtain ⟨field, hField, hDot⟩ := exists_ne_zero_dotProduct_eq_zero fluid
    have hSol : Solenoidal fluid field := (dotProduct_comm fluid field).trans hDot
    have hSecond : Solenoidal fluid (fluid ⨯₃ field) := dot_self_cross fluid field
    obtain ⟨hFirstCurrent, hSecondCurrent⟩ := mixedProjection_kernel_current sigma
      (electric := electric) hSol
    obtain ⟨rate, hRate⟩ := hScalar field
    have hFirstAccel : acceleration sigma rho fluid electric 1 field field = 0 := by
      simp [acceleration, project_eq_self_of_solenoidal hSol, hFirstCurrent,
        rawAcceleration, motional_eq_cross]
    have hRateZero : rate = 0 := by
      have h := (hRate field hSol).symm.trans hFirstAccel
      exact (smul_eq_zero.mp h).resolve_right hField
    have hSecondAccel : acceleration sigma rho fluid electric 1 field (fluid ⨯₃ field) = 0 := by
      simpa [hRateZero] using hRate _ hSecond
    have hHeat : jouleHeat sigma (current sigma electric 1 field (fluid ⨯₃ field)) = 0 := by
      simpa [hSecondAccel, mechanicalWork] using
        (work_eq_neg_heat hSigma hRho hElectric hSecond 1 field).symm
    have hNonzero : current sigma electric 1 field (fluid ⨯₃ field) ≠ 0 := by
      rw [hSecondCurrent, ne_eq, smul_eq_zero, neg_eq_zero, mul_eq_zero, dotProduct_self_eq_zero]
      exact not_or.mpr ⟨not_or.mpr ⟨hSigma, hField⟩, hDirection⟩
    exact hNonzero (by simpa [jouleHeat, hSigma] using hHeat)
  · intro hDirection
    obtain ⟨r, hr⟩ := (project_eq_zero_iff hElectric).mp hDirection
    have hSquare : r * r = 1 := by
      simpa [hr, smul_dotProduct, dotProduct_smul, hElectric, smul_eq_mul] using hFluid
    have hProj (u : Vec3 ℝ) : project electric u = project fluid u := by
      conv_rhs => rw [project, hr, smul_dotProduct, smul_eq_mul, smul_smul,
        mul_right_comm r (electric ⬝ᵥ u) r, hSquare, one_mul]
      rfl
    intro field
    use -amplitudeRate sigma rho fluid 1 field
    intro u hu
    simpa only [acceleration, current, hProj] using
      acceleration_eq_of_solenoidal sigma rho hFluid hu 1 field

end MixedProjection

end Max.ModalDamping
