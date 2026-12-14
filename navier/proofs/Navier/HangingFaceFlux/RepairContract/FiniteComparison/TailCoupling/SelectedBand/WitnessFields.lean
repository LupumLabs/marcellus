import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.GluedInclusion
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.FiveCell
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactKernel

/-! Physical realization of rational compact fields and their mixed-degree moment ledger on
one intact five-cell patch. The compact matrix takes monomial residual coordinates on output.
Its row multipliers therefore use that convention. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields

open Matrix Submodule RangeCertificate
open RectangularSweep.RT0Weak (weakKernel)

noncomputable section

abbrev Coeff (k : ℕ) := Slot k → ℚ

def field {k : ℕ} (x : Coeff k) : PatchField := evaluate k (fun j => (x j : ℝ))

def gram {k : ℕ} (x y : Coeff k) : ℚ := massPair slotMass x y

theorem field_inner {k : ℕ} (x y : Coeff k) : inner ℝ (field x) (field y) = (gram x y : ℝ) := by
  rw [field, field, evaluate_inner]
  simp [gram, massPair, dotProduct]

theorem field_norm_sq {k : ℕ} (x : Coeff k) : ‖field x‖ ^ 2 = (gram x x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, field_inner]

/-- Preserve the original cell, component and both Legendre degrees. -/
def raiseSlot {k r : ℕ} (h : k ≤ r) (s : Slot k) : Slot r :=
  (s.1, match s.2 with
    | .inl (i,j) => .inl (i.castLE (by omega), j.castLE (by omega))
    | .inr (i,j) => .inr (i.castLE (by omega), j.castLE (by omega)))

def crop {k r : ℕ} (h : k ≤ r) (y : Coeff r) : Coeff k := fun j => y (raiseSlot h j)

private theorem raise_basis {k r : ℕ} (h : k ≤ r) (s : Slot k) :
    basisField (raiseSlot h s) = basisField s := by
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> rfl

private theorem raise_mass {k r : ℕ} (h : k ≤ r) (s : Slot k) :
    slotMass (raiseSlot h s) = slotMass s := by
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> rfl

private theorem inner_slot {k : ℕ} (x : Slot k → ℝ) (s : Slot k) :
    inner ℝ (evaluate k x) (basisField s) = (slotMass s : ℝ) * x s := by
  have hs : evaluate k (Pi.single s 1) = basisField s := by
    simp [evaluate, Fintype.linearCombination_apply_single]
  rw [← hs, evaluate_inner, massPair, dotProduct_single_one]

private theorem inner_crop_basis {k r : ℕ} (h : k ≤ r) (y : Coeff r) (s : Slot k) :
    inner ℝ (field y) (basisField s) = inner ℝ (field (crop h y)) (basisField s) := by
  rw [field, ← raise_basis h s, inner_slot, raise_mass, raise_basis, field, inner_slot]
  rfl

/-- Componentwise rectangular truncation computes the actual physical polynomial projection. -/
theorem project_field {k r : ℕ} (h : k ≤ r) (y : Coeff r) :
    (FiveCell.trial k).starProjection (field y) = field (crop h y) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [show evaluate k x = ∑ s, x s • basisField s from Fintype.linearCombination_apply ..,
      inner_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [real_inner_smul_right, inner_sub_left, inner_crop_basis h y, sub_self, mul_zero]

/-- The physical signed pairing against a higher-order field uses only its retained slots. -/
theorem mixed_inner {k r : ℕ} (h : k ≤ r) (x : Coeff k) (y : Coeff r) :
    inner ℝ (field x) (field y) = (gram x (crop h y) : ℝ) := by
  have hx : field x ∈ FiveCell.trial k := ⟨_, rfl⟩
  have hz := (FiveCell.trial k).starProjection_inner_eq_zero (field y) (field x) hx
  rw [inner_sub_left, project_field h, sub_eq_zero] at hz
  rw [real_inner_comm, hz, real_inner_comm, field_inner]

/-- The physical trial subtype is recovered from rational multipliers by the exact weighted
transpose. The range proof uses all native equations including the two hanging halves. -/
def trial {k : ℕ} (l : Row k → ℚ) : nativeQuotient k :=
  ⟨physicalField (compactNativeMatrix k) l, physicalField_mem (compactNativeMatrix_exact k) l⟩

def trialCoeff {k : ℕ} (l : Row k → ℚ) : Coeff k := rangeField slotMass (compactNativeMatrix k) l

theorem trial_coe {k : ℕ} (l : Row k → ℚ) : (trial l : PatchField) = field (trialCoeff l) := rfl

theorem trial_norm_sq {k : ℕ} (l : Row k → ℚ) :
    ‖trial l‖^2 = (gram (trialCoeff l) (trialCoeff l) : ℝ) := field_norm_sq (trialCoeff l)

theorem trial_ne_zero {k : ℕ} (l : Row k → ℚ) (h : 0 < gram (trialCoeff l) (trialCoeff l)) :
    trial l ≠ 0 := by
  have hn : (0 : ℝ) < ‖trial l‖^2 := by rw [trial_norm_sq]; exact_mod_cast h
  intro hz
  simp [hz] at hn

/-- A checked rational row vector, with no physical membership supplied as input. -/
structure Stream (r : ℕ) where
  coeff : Coeff r
  rows : compactNativeMatrix r *ᵥ coeff = 0

/-- An unacceptable residual has no physical witness. -/
def admitStream {r : ℕ} (raw : Coeff r) : Option (Stream r) :=
  if h : compactNativeMatrix r *ᵥ raw = 0 then some ⟨raw,h⟩ else none

theorem admitStream_isSome {r : ℕ} (raw : Coeff r) :
    (admitStream raw).isSome ↔ compactNativeMatrix r *ᵥ raw = 0 := by
  by_cases h : compactNativeMatrix r *ᵥ raw = 0 <;> simp [admitStream,h]

theorem Stream.field_mem {r : ℕ} (s : Stream r) : field s.coeff ∈ weakKernel :=
  (compactNativeMatrix_rat_iff r s.coeff).mp s.rows

/-- Both signs of the exact optimal correlation scale give admissible weak streams. -/
def scale {k r : ℕ} (h : k ≤ r) (x : Coeff k) (s : Stream r) : ℚ :=
  gram x (crop h s.coeff) / gram s.coeff s.coeff

def scaledStream {k r : ℕ} (h : k ≤ r) (x : Coeff k) (s : Stream r) : PatchField :=
  (scale h x s : ℝ) • field s.coeff

theorem scaledStream_mem {k r : ℕ} (h : k ≤ r) (x : Coeff k) (s : Stream r) :
    scaledStream h x s ∈ weakKernel := weakKernel.smul_mem _ s.field_mem

/-- The unnormalized exact square against the signed optimal stream. -/
def energy {k r : ℕ} (h : k ≤ r) (x : Coeff k) (s : Stream r) : ℚ :=
  gram x x - 2 * scale h x s * gram x (crop h s.coeff) +
    scale h x s ^ 2 * gram s.coeff s.coeff

/-- Keep the stream mass inside the actual RT cap for the projected residual. -/
def projected {k r : ℕ} (h : k ≤ r) (b : ℚ) (x : Coeff k) (s : Stream r) : ℚ :=
  (1-b)^2 * gram x x - 2*(1-b)*scale h x s*gram x (crop h s.coeff) +
    scale h x s ^ 2 * gram (crop h s.coeff) (crop h s.coeff)

private theorem two_scaled (d e : ℝ) (v w : PatchField) :
    ‖d • v - e • w‖ ^ 2 = d^2 * ‖v‖^2 - 2*d*e*inner ℝ v w + e^2 * ‖w‖^2 := by
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem energy_eq {k r : ℕ} (h : k ≤ r) (x : Coeff k) (s : Stream r) :
    ‖field x - scaledStream h x s‖^2 = (energy h x s : ℝ) := by
  simpa [scaledStream, energy, field_norm_sq, mixed_inner h] using
    two_scaled 1 (scale h x s : ℝ) (field x) (field s.coeff)

theorem projected_eq {k r : ℕ} (h : k ≤ r) (b : ℚ) (x : Coeff k) (s : Stream r) :
    ‖(FiveCell.trial k).starProjection ((1-(b : ℝ)) • field x-scaledStream h x s)‖^2 =
      (projected h b x s : ℝ) := by
  have hx : field x ∈ FiveCell.trial k := ⟨_,rfl⟩
  rw [scaledStream, map_sub, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr hx,
    project_field h, two_scaled, field_norm_sq, field_inner, field_norm_sq]
  simp [projected]

/-- A conforming gradient contributes its energy and its signed pairing with the trial.
The compact stream and the gradient have identically zero cross term. -/
theorem reconstruction_eq {k r : ℕ} (h : k ≤ r) (x : Coeff k) (s : Stream r)
    (g : PatchField) (hg : g ∈ weakKernelᗮ) :
    ‖field x - scaledStream h x s - g‖ ^ 2 =
      (energy h x s : ℝ) - 2 * inner ℝ (field x) g + ‖g‖ ^ 2 := by
  have ho : inner ℝ (scaledStream h x s) g = 0 :=
    Submodule.inner_right_of_mem_orthogonal (scaledStream_mem h x s) hg
  rw [norm_sub_sq_real, energy_eq, inner_sub_left, ho, sub_zero]

/-- The registered spectral implication with only rational inequalities remaining on the
trial and stream side. The gradient energy and signed trial pairing retain their physical
identifications. All three right hand sides use the unnormalized physical trial energy. -/
theorem nonempty_of_compact_moments {r : ℕ} (hr : 320 ≤ r) (l : Row 320 → ℚ)
    (s : Stream r) (g : PatchField) (hg : g ∈ weakKernelᗮ) (Gg Bg : ℚ)
    (hGg : ‖g‖^2 = (Gg : ℝ)) (hBg : inner ℝ (field (trialCoeff l)) g = (Bg : ℝ))
    (hN : 0 < gram (trialCoeff l) (trialCoeff l))
    (he : energy hr (trialCoeff l) s ≤ 11393/50000 * gram (trialCoeff l) (trialCoeff l))
    (hp : projected hr (11393/50000) (trialCoeff l) s ≤
      (3/1000)^2 * gram (trialCoeff l) (trialCoeff l))
    (hm : energy hr (trialCoeff l) s - 2 * Bg + Gg ≤
      (151/10000)^2 * gram (trialCoeff l) (trialCoeff l)) :
    (∃ μ : ℝ, μ ∈ Set.Ioo (1/20) (2299/10000) ∧
      Module.End.HasEigenvalue (FiveCell.operator 320).toLinearMap μ) ∧ FiveCell.selected ≠ ⊥ := by
  refine FiveCell.nonempty (trial l) (trial_ne_zero l hN) (scaledStream_mem hr (trialCoeff l) s) hg ?_ ?_ ?_
  · rw [trial_norm_sq, trial_coe, energy_eq]
    have hc := (Rat.cast_le (K := ℝ)).mpr he
    push_cast at hc
    exact hc
  · rw [trial_norm_sq, trial_coe, show (11393/50000 : ℝ) = ((11393/50000 : ℚ) : ℝ) by norm_num,
      projected_eq]
    have hc := (Rat.cast_le (K := ℝ)).mpr hp
    push_cast at hc
    exact hc
  · rw [trial_norm_sq, trial_coe, reconstruction_eq hr _ _ _ hg, hBg, hGg]
    have hc := (Rat.cast_le (K := ℝ)).mpr hm
    push_cast at hc
    exact hc

/-- Scalar coordinates of the witness, expressed on the physical sweep cells. Index zero in each
one-dimensional block denotes B₁. Each equal-face block has one shared coefficient vector. -/
structure Hierarchy (r : ℕ) where
  bubble : RectangularSweep.Cell → Fin r → Fin r → ℚ
  coarse : Fin r → ℚ
  lowerVertical : Fin r → ℚ
  upperVertical : Fin r → ℚ
  leftHorizontal : Fin r → ℚ
  rightHorizontal : Fin r → ℚ
  vertex : ℚ

/-- The factor file orders cells C, K00, K01, K10, K11. The geometric sweep orders
C, K00, K10, K11, K01. This lookup takes a geometric sweep index to its input block. -/
def scalarPacketCell : RectangularSweep.Cell → Fin 5 := ![0,1,3,4,2]

/-- Integer factors and the five full edge blocks of the separated stream packet. Each
bubble coefficient is a sum of products. The final edge-array entry is the interior vertex. -/
structure SeparatedHierarchy (r : ℕ) where
  rank : Fin 5 → ℕ
  leftFactor : (c : Fin 5) → Fin (rank c) → Fin r → ℤ
  rightFactor : (c : Fin 5) → Fin (rank c) → Fin r → ℤ
  factorExponent : ℕ
  edgeNumerators : Fin (5*r+1) → ℤ
  edgeExponent : ℕ

def dyadic (e : ℕ) (a : ℤ) : ℚ := (a : ℚ) / 2^e

private def edgeIndex {r : ℕ} (b : Fin 5) (i : Fin r) : Fin (5*r+1) :=
  ⟨b.val*r+i.val, by
    have h := Nat.mul_le_mul_right r (show b.val+1 ≤ 5 from b.isLt)
    rw [Nat.add_mul, one_mul] at h
    omega⟩

def SeparatedHierarchy.decode {r : ℕ} (p : SeparatedHierarchy r) : Hierarchy r :=
  let rd (b : Fin 5) (i : Fin r) := dyadic p.edgeExponent (p.edgeNumerators (edgeIndex b i))
  { bubble := fun c i j =>
      let idx := scalarPacketCell c
      dyadic (2*p.factorExponent) (∑ t, p.leftFactor idx t i * p.rightFactor idx t j)
    coarse := rd 0, lowerVertical := rd 1, upperVertical := rd 2,
    leftHorizontal := rd 3, rightHorizontal := rd 4,
    vertex := dyadic p.edgeExponent (p.edgeNumerators (Fin.last _)) }

/-- B_(i+1)(t) = (P_(i+2)(2t−1) − P_i(2t−1))/2 in the packet orientation. -/
def integratedMode (i : ℕ) (t : ℝ) : ℝ := (mode (i+2) t - mode i t)/2

private theorem mode_at_one (i : ℕ) : mode i 1 = 1 := by
  unfold mode
  rw [sub_self, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, PhysicalRTk.legendre,
    Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  simp

private theorem mode_at_zero (i : ℕ) : mode i 0 = (-1 : ℝ)^i := by
  rw [mode_eq_sum i (i+1) (by omega)]
  rw [Finset.sum_eq_single 0]
  · simp [modeCoeff, PhysicalRTk.legendreCoeff]
  · intro b _ hb
    simp [zero_pow hb]
  · simp

@[simp] theorem integratedMode_zero (i : ℕ) : integratedMode i 0 = 0 := by
  simp [integratedMode, mode_at_zero, pow_add]

@[simp] theorem integratedMode_one (i : ℕ) : integratedMode i 1 = 0 := by
  simp [integratedMode, mode_at_one]

private def edge {r : ℕ} (a : Fin r → ℚ) (t : ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * integratedMode i.val t

private def bubble {r : ℕ} (H : Hierarchy r) (c : RectangularSweep.Cell) (x y : ℝ) : ℝ :=
  ∑ i, ∑ j, (H.bubble c i j : ℝ) * integratedMode i.val x * integratedMode j.val y

@[simp] private theorem edge_zero {r : ℕ} (a : Fin r → ℚ) : edge a 0 = 0 := by simp [edge]
@[simp] private theorem edge_one {r : ℕ} (a : Fin r → ℚ) : edge a 1 = 0 := by simp [edge]
@[simp] private theorem bubble_zero_left {r : ℕ} (H : Hierarchy r) (c) (t) :
    bubble H c 0 t = 0 := by simp [bubble]
@[simp] private theorem bubble_one_left {r : ℕ} (H : Hierarchy r) (c) (t) :
    bubble H c 1 t = 0 := by simp [bubble]
@[simp] private theorem bubble_zero_right {r : ℕ} (H : Hierarchy r) (c) (t) :
    bubble H c t 0 = 0 := by simp [bubble]
@[simp] private theorem bubble_one_right {r : ℕ} (H : Hierarchy r) (c) (t) :
    bubble H c t 1 = 0 := by simp [bubble]

/-- The coarse trace is prolonged from a single polynomial. Its contribution at the hanging
midpoint appears on the interior horizontal edge of the two neighboring fine cells. -/
private def coarseCell {r : ℕ} (H : Hierarchy r) (x y : ℝ) :=
  bubble H 0 x y + x * edge H.coarse y
private def lowerLeft {r : ℕ} (H : Hierarchy r) (x y : ℝ) :=
  bubble H 1 x y + (1-x)*edge H.coarse (y/2) + x*edge H.lowerVertical y +
    y*edge H.leftHorizontal x + x*y*(H.vertex : ℝ)
private def lowerRight {r : ℕ} (H : Hierarchy r) (x y : ℝ) :=
  bubble H 2 x y + (1-x)*edge H.lowerVertical y + y*edge H.rightHorizontal x +
    (1-x)*y*(H.vertex : ℝ)
private def upperRight {r : ℕ} (H : Hierarchy r) (x y : ℝ) :=
  bubble H 3 x y + (1-x)*edge H.upperVertical y + (1-y)*edge H.rightHorizontal x +
    (1-x)*(1-y)*(H.vertex : ℝ)
private def upperLeft {r : ℕ} (H : Hierarchy r) (x y : ℝ) :=
  bubble H 4 x y + (1-x)*edge H.coarse ((1+y)/2) + x*edge H.upperVertical y +
    (1-y)*edge H.leftHorizontal x + x*(1-y)*(H.vertex : ℝ)

private def scalarFn {r : ℕ} (H : Hierarchy r) : RectangularSweep.Cell → ℂ → ℝ :=
  ![fun z => coarseCell H z.re z.im,
    fun z => lowerLeft H (2*(z.re-1)) (2*z.im),
    fun z => lowerRight H (2*(z.re-3/2)) (2*z.im),
    fun z => upperRight H (2*(z.re-3/2)) (2*z.im-1),
    fun z => upperLeft H (2*(z.re-1)) (2*z.im-1)]

private theorem integrated_smooth (i : ℕ) : ContDiff ℝ 1 (integratedMode i) := by
  have m (n : ℕ) : ContDiff ℝ 1 (mode n) := by
    let p := (PhysicalRTk.legendre n).map (algebraMap ℚ ℝ)
    exact (show ContDiff ℝ 1 p.eval by
      simpa only [Polynomial.coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) 1).comp
        (contDiff_const.sub contDiff_id)
  exact ((m _).sub (m _)).div_const _

@[local fun_prop] private theorem edge_smooth {r : ℕ} (a : Fin r → ℚ) (f : ℂ → ℝ)
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun z => edge a (f z)) := by
  exact ContDiff.sum fun i _ => contDiff_const.mul ((integrated_smooth i).comp hf)

@[local fun_prop] private theorem bubble_smooth {r : ℕ} (H : Hierarchy r) (c) (f g : ℂ → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun z => bubble H c (f z) (g z)) := by
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_const.mul ((integrated_smooth i).comp hf)).mul ((integrated_smooth j).comp hg)

private theorem scalar_smooth {r : ℕ} (H : Hierarchy r) (c : RectangularSweep.Cell) :
    ContDiff ℝ 1 (scalarFn H c) := by
  have hr : ContDiff ℝ 1 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  fin_cases c
  · change ContDiff ℝ 1 (fun z : ℂ => coarseCell H z.re z.im)
    unfold coarseCell
    fun_prop
  · change ContDiff ℝ 1 (fun z : ℂ => lowerLeft H (2*(z.re-1)) (2*z.im))
    unfold lowerLeft
    fun_prop
  · change ContDiff ℝ 1 (fun z : ℂ => lowerRight H (2*(z.re-3/2)) (2*z.im))
    unfold lowerRight
    fun_prop
  · change ContDiff ℝ 1 (fun z : ℂ => upperRight H (2*(z.re-3/2)) (2*z.im-1))
    unfold upperRight
    fun_prop
  · change ContDiff ℝ 1 (fun z : ℂ => upperLeft H (2*(z.re-1)) (2*z.im-1))
    unfold upperLeft
    fun_prop

/-- The globally conforming scalar before rotation, in five physical cell charts. -/
def hierarchicalState {r : ℕ} (H : Hierarchy r) : RectangularSweep.Reflection.State :=
  fun c => ⟨scalarFn H c, scalar_smooth H c⟩

/-- The original hierarchy read in the reference square of each physical cell. -/
def Hierarchy.localValue {r : ℕ} (H : Hierarchy r) : RectangularSweep.Cell → ℝ → ℝ → ℝ :=
  ![coarseCell H, lowerLeft H, lowerRight H, upperRight H, upperLeft H]

theorem hierarchicalState_localValue {r : ℕ} (H : Hierarchy r) (c : RectangularSweep.Cell) (z : ℂ) :
    (hierarchicalState H c).val z = H.localValue c (PhysicalRTk.Analytic.locX c z) (PhysicalRTk.Analytic.locY c z) := by
  fin_cases c <;> simp [hierarchicalState, scalarFn, Hierarchy.localValue,
    PhysicalRTk.Analytic.locX, PhysicalRTk.Analytic.locY, RectangularSweep.Reflection.square] <;> congr 1 <;> ring

theorem Hierarchy.localValue_formula {r : ℕ} (H : Hierarchy r) (c : RectangularSweep.Cell) (x y : ℝ) :
    let tr (a : Fin r → ℚ) (t : ℝ) := ∑ i, (a i : ℝ) * integratedMode i t
    H.localValue c x y = (∑ i, ∑ j, (H.bubble c i j : ℝ)*integratedMode i x*integratedMode j y) +
      ![x * tr H.coarse y,
        (1-x)*tr H.coarse (y/2) + x*tr H.lowerVertical y + y*tr H.leftHorizontal x + x*y*(H.vertex : ℝ),
        (1-x)*tr H.lowerVertical y + y*tr H.rightHorizontal x + (1-x)*y*(H.vertex : ℝ),
        (1-x)*tr H.upperVertical y + (1-y)*tr H.rightHorizontal x + (1-x)*(1-y)*(H.vertex : ℝ),
        (1-x)*tr H.coarse ((1+y)/2) + x*tr H.upperVertical y + (1-y)*tr H.leftHorizontal x +
          x*(1-y)*(H.vertex : ℝ)] c := by
  fin_cases c <;> simp [localValue,coarseCell,lowerLeft,lowerRight,upperRight,upperLeft,WitnessFields.bubble,edge,add_assoc]

private def edgeValues (u : RectangularSweep.Reflection.State) (t : ℝ) : Fin 15 → ℝ :=
  let v (c : RectangularSweep.Cell) (x y : ℝ) := (u c).val ⟨x,y⟩
  ![v 0 0 t, v 0 t 0, v 0 t 1, v 1 (1+t/2) 0, v 2 (3/2+t/2) 0,
    v 2 2 (t/2), v 3 2 (1/2+t/2), v 3 (3/2+t/2) 1, v 4 (1+t/2) 1,
    v 0 1 (t/2)-v 1 1 (t/2), v 0 1 (1/2+t/2)-v 4 1 (1/2+t/2),
    v 1 (3/2) (t/2)-v 2 (3/2) (t/2), v 2 (3/2+t/2) (1/2)-v 3 (3/2+t/2) (1/2),
    v 3 (3/2) (1/2+t/2)-v 4 (3/2) (1/2+t/2), v 1 (1+t/2) (1/2)-v 4 (1+t/2) (1/2)]

private theorem edges_apply (u : RectangularSweep.Reflection.State) (t : ℝ) (j : Fin 15) :
    RectangularSweep.Reflection.edges t j u = edgeValues u t j := by
  fin_cases j <;> rfl

set_option maxHeartbeats 1600000 in
/-- Nine zero exterior traces and all six equalities on the physical interfaces. -/
theorem hierarchicalState_glued {r : ℕ} (H : Hierarchy r) :
    hierarchicalState H ∈ RectangularSweep.Reflection.Glued := by
  intro t _ j
  rw [edges_apply]
  fin_cases j
  case' «0» => change coarseCell H (0) (t) = 0
  case' «1» => change coarseCell H (t) (0) = 0
  case' «2» => change coarseCell H (t) (1) = 0
  case' «3» => change lowerLeft H (2*((1+t/2)-1)) (2*(0)) = 0
  case' «4» => change lowerRight H (2*((3/2+t/2)-3/2)) (2*(0)) = 0
  case' «5» => change lowerRight H (2*((2)-3/2)) (2*(t/2)) = 0
  case' «6» => change upperRight H (2*((2)-3/2)) (2*(1/2+t/2)-1) = 0
  case' «7» => change upperRight H (2*((3/2+t/2)-3/2)) (2*(1)-1) = 0
  case' «8» => change upperLeft H (2*((1+t/2)-1)) (2*(1)-1) = 0
  case' «9» => change coarseCell H (1) (t/2) - lowerLeft H (2*((1)-1)) (2*(t/2)) = 0
  case' «10» => change coarseCell H (1) (1/2+t/2) - upperLeft H (2*((1)-1)) (2*(1/2+t/2)-1) = 0
  case' «11» => change lowerLeft H (2*((3/2)-1)) (2*(t/2)) - lowerRight H (2*((3/2)-3/2)) (2*(t/2)) = 0
  case' «12» => change lowerRight H (2*((3/2+t/2)-3/2)) (2*(1/2)) - upperRight H (2*((3/2+t/2)-3/2)) (2*(1/2)-1) = 0
  case' «13» => change upperRight H (2*((3/2)-3/2)) (2*(1/2+t/2)-1) - upperLeft H (2*((3/2)-1)) (2*(1/2+t/2)-1) = 0
  case' «14» => change lowerLeft H (2*((1+t/2)-1)) (2*(1/2)) - upperLeft H (2*((1+t/2)-1)) (2*(1/2)-1) = 0
  all_goals simp only [coarseCell, lowerLeft, lowerRight, upperRight, upperLeft]
  all_goals ring_nf; simp

/-- Every rational hierarchy gives an actual weak stream, without testing a spectral bound
or assuming it admits a continuous zero-trace potential. -/
theorem hierarchicalField_mem {r : ℕ} (H : Hierarchy r) :
    RectangularSweep.Reflection.field (hierarchicalState H) ∈ weakKernel :=
  RectangularSweep.WeakSpace.gluedCurlClosure_le_weakKernel
    ((RectangularSweep.Reflection.Glued.map RectangularSweep.Reflection.field).le_topologicalClosure
      ⟨hierarchicalState H, hierarchicalState_glued H, rfl⟩)

/-- The signed dyadic low-rank constructor always yields a feasible physical stream. -/
theorem separatedField_mem {r : ℕ} (p : SeparatedHierarchy r) :
    RectangularSweep.Reflection.field (hierarchicalState p.decode) ∈ weakKernel :=
  hierarchicalField_mem p.decode

/-- Optimal signed scaling of the actual five-cell hierarchical rotation. -/
def normalizedHierarchy {r : ℕ} (u : PatchField) (H : Hierarchy r) : PatchField :=
  let z := RectangularSweep.Reflection.field (hierarchicalState H)
  (inner ℝ u z / ‖z‖ ^ 2) • z

theorem normalizedHierarchy_mem {r : ℕ} (u : PatchField) (H : Hierarchy r) :
    normalizedHierarchy u H ∈ weakKernel := weakKernel.smul_mem _ (hierarchicalField_mem H)

theorem normalizedHierarchy_minimal {r : ℕ} (u : PatchField) (H : Hierarchy r) (a : ℝ) :
    ‖u - normalizedHierarchy u H‖ ^ 2 ≤
      ‖u - a • RectangularSweep.Reflection.field (hierarchicalState H)‖ ^ 2 := by
  let z := RectangularSweep.Reflection.field (hierarchicalState H)
  change ‖u - (inner ℝ u z / ‖z‖^2) • z‖^2 ≤ ‖u - a • z‖^2
  by_cases hz : z = 0
  · simp [hz]
  · have hpos := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [optimal_stream_residual u z rfl rfl rfl hpos,
      stream_residual_decomposition u z rfl rfl rfl hpos a]
    exact le_add_of_nonneg_right (mul_nonneg hpos.le (sq_nonneg _))

/-- Agreement with this scalar's rotation suffices to pass the compact row test. -/
theorem admitStream_of_hierarchy {r : ℕ} (H : Hierarchy r) (x : Coeff r)
    (hx : field x = RectangularSweep.Reflection.field (hierarchicalState H)) :
    (admitStream x).isSome := by
  apply (admitStream_isSome _).mpr
  apply (compactNativeMatrix_rat_iff r x).mpr
  change field x ∈ weakKernel
  rw [hx]
  exact hierarchicalField_mem H

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields
