import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalStreamEdges
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.UnitMassProjection

/-! The physical unit trace fiber, its orthogonal mass minimizer and its escaping channels. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalMovingQuotient

open MovingQuotient PhysicalTerminal RangeCertificate Filter
open scoped Topology

abbrev BubbleIndex (n : ℕ) := Fin 5 × Fin (n+1) × Fin (n+1)

def bubbleRead (n : ℕ) : PatchField →ₗ[ℝ] (BubbleIndex n → ℝ) :=
  LinearMap.pi fun (c,i,j) => (innerSL ℝ (rotBubble n c i j)).toLinearMap

/-- Terminal fields orthogonal to every registered rotated cell bubble. -/
def physicalDomain (n : ℕ) : Submodule ℝ PatchField := (field (n+1)).range ⊓ (bubbleRead n).ker

instance (n : ℕ) : FiniteDimensional ℝ (physicalDomain n) :=
  Submodule.finiteDimensional_inf_left _ _

def localTrace (n : ℕ) : physicalDomain n →ₗ[ℝ] LocalQuotients ℝ :=
  (PhysicalTerminal.trace n).comp (physicalDomain n).subtype

abbrev eliminated (n : ℕ) : Submodule ℝ PatchField := (localTrace n).ker.map (physicalDomain n).subtype

instance (n : ℕ) : (eliminated n).HasOrthogonalProjection := by
  letI : FiniteDimensional ℝ (eliminated n) := Submodule.finiteDimensional_of_le
    (S₂ := physicalDomain n) (by rintro _ ⟨v,_,rfl⟩; exact v.property)
  letI := FiniteDimensional.complete ℝ (eliminated n)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem field_mem_domain_iff (n : ℕ) (u : Patch) :
    field (n+1) (cap (n+1) u) ∈ physicalDomain n ↔ LocalRows (n+2) u := by
  rw [← bubble_kernel]
  constructor
  · intro h c i j
    exact congrFun (LinearMap.mem_ker.mp h.2) (c,i,j)
  · intro h
    exact ⟨⟨_,rfl⟩, LinearMap.mem_ker.mpr (funext fun (c,i,j) => h c i j)⟩

def target (n : ℕ) := liftTrace ((1/2:ℝ)^(n+2)) unitLoad

/-- This is a set of measured patch fields. The trace reads their physical Legendre moments. -/
def unitFiber (n : ℕ) : Set PatchField :=
  {v | v ∈ physicalDomain n ∧ PhysicalTerminal.trace n v = target n}

theorem field_mem_unitFiber_iff (n : ℕ) (u : Patch) :
    field (n+1) (cap (n+1) u) ∈ unitFiber n ↔ InFiber (n+2) u := by
  change (_ ∈ physicalDomain n ∧ _ = liftTrace _ _) ↔ _
  rw [field_mem_domain_iff, trace_field_cap, trace_eq_liftTrace_iff]
  exact ⟨fun ⟨localRows,zeroRows,freeLoad⟩ => ⟨by omega,localRows,zeroRows,freeLoad⟩,
    fun h => ⟨h.native,h.zeroRows,h.freeLoad⟩⟩

/-- Every physical member has unique finite strip coefficients, recovered by physical moments. -/
theorem unitFiber_recovery {n : ℕ} {v : PatchField} (h : v ∈ unitFiber n) :
    field (n+1) (read (n+1) v) = v ∧ InFiber (n+2) (raw (read (n+1) v)) := by
  obtain ⟨x,hx⟩ := h.1.1
  subst v
  rw [read_field]
  exact ⟨rfl,(field_mem_unitFiber_iff n _).1 (by simpa only [cap_raw] using h)⟩

theorem image_coefficient_fiber (n : ℕ) :
    (fun u => field (n+1) (cap (n+1) u)) '' {u | InFiber (n+2) u} = unitFiber n := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (field_mem_unitFiber_iff ..).2 hu
  · intro h
    obtain ⟨hv,hu⟩ := unitFiber_recovery h
    exact ⟨_,hu,by simpa only [cap_raw] using hv⟩

/-- The two affine fibers have exactly the same attained mass values. -/
theorem mass_values (n : ℕ) :
    {e : ℝ | ∃ u : Patch, InFiber (n+2) u ∧ u.mass (n+2) = e} =
      {e : ℝ | ∃ v : physicalDomain n, localTrace n v = target n ∧ ‖(v:PatchField)‖^2 = e} := by
  ext e
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h := (field_mem_unitFiber_iff n u).2 hu
    exact ⟨⟨_,h.1⟩,h.2,norm_cap (n+1) u⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hw,hu⟩ := unitFiber_recovery (show (v:PatchField) ∈ unitFiber n from ⟨v.property,hv⟩)
    exact ⟨_,hu,(norm_raw _).symm.trans (congrArg (fun z : PatchField => ‖z‖^2) hw)⟩

def representative (n : ℕ) : physicalDomain n :=
  ⟨field (n+1) (cap (n+1) (comparisonPatch (n+2))),
    (field_mem_domain_iff ..).2 (comparisonPatch_inFiber (p := n+2) (by omega)).native⟩

theorem representative_trace (n : ℕ) : localTrace n (representative n) = target n :=
  ((field_mem_unitFiber_iff n _).2 (comparisonPatch_inFiber (by omega))).2

private def impulse (x : ℝ) (j : ℕ) : ℝ := if j=0 then x else 0

private def twoModes (p : ℕ) (x y : ℝ) (j : ℕ) : ℝ :=
  if j=0 then -(2*(p:ℝ)+1)*y/3 else if j=1 then -(2*(p:ℝ)+1)*x else 0

private theorem twoModes_rows {p : ℕ} (hp : 2 ≤ p) (x y : ℝ) :
    Recurrence p (twoModes p x y) (impulse x) ∧
    twoModes p x y (p-1)/(2*(p:ℝ)+1) = -impulse x (p-2)/(2*p-3) := by
  constructor
  · intro j _
    by_cases h : j=0
    · subst j
      simp [twoModes, impulse]
      field_simp
      ring
    · simp [twoModes, impulse, h]
  · by_cases h : p=2
    · subst p
      norm_num [twoModes, impulse]
      ring
    · simp [twoModes, impulse, show p-1 ≠ 0 by omega, show p-1 ≠ 1 by omega, show p-2 ≠ 0 by omega]

private def tracePatch (p : ℕ) (t : LocalQuotients ℝ) : Patch where
  a c := twoModes p (t c 1) (t c 3)
  b c := impulse (t c 0)
  c c := twoModes p (t c 0) (t c 2)
  d c := impulse (t c 1)

/-- All twenty local moment coordinates split on the bubble-orthogonal physical shell. -/
theorem localTrace_surjective (n : ℕ) : Function.Surjective (localTrace n) := by
  intro t
  have rows : LocalRows (n+2) (tracePatch (n+2) t) := by
    intro c
    obtain ⟨ha,hac⟩ := twoModes_rows (p := n+2) (by omega) (t c 1) (t c 3)
    obtain ⟨hb,hbc⟩ := twoModes_rows (p := n+2) (by omega) (t c 0) (t c 2)
    exact ⟨ha,hb,by simp only [tracePatch, sub_div, hac, hbc, neg_div]; abel⟩
  refine ⟨⟨_,(field_mem_domain_iff ..).2 rows⟩,?_⟩
  change PhysicalTerminal.trace n (field _ (cap _ _)) = t
  rw [trace_field_cap]
  ext c s
  fin_cases s <;> simp [tracePatch, Patch.trace, impulse, twoModes] <;> field_simp <;> ring

def sectionTrace (n : ℕ) : LocalQuotients ℝ →ₗ[ℝ] physicalDomain n :=
  ((localTrace n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (localTrace_surjective n))).choose

theorem localTrace_sectionTrace (n : ℕ) (t : LocalQuotients ℝ) :
    localTrace n (sectionTrace n t) = t :=
  LinearMap.congr_fun (((localTrace n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (localTrace_surjective n))).choose_spec) t

/-- The orthogonal field for the one selected free load. -/
def minimumField (n : ℕ) : PatchField := (representative n : PatchField) -
  (eliminated n).starProjection (representative n : PatchField)

theorem minimum_mem (n : ℕ) : minimumField n ∈ unitFiber n := by
  have hm : minimumField n ∈ (physicalDomain n).subtype '' {v | localTrace n v = target n} := by
    rw [field_image_traceFiber_eq _ _ (representative n) (representative_trace n)]
    change minimumField n - (representative n : PatchField) ∈ eliminated n
    rw [minimumField, show (representative n : PatchField) - _ - (representative n : PatchField) =
      -(eliminated n).starProjection (representative n : PatchField) by abel]
    exact (eliminated n).neg_mem ((eliminated n).starProjection_apply_mem _)
  obtain ⟨v,ht,hv⟩ := hm
  rw [← hv]
  exact ⟨v.property,ht⟩

theorem quotientMass_eq_norm (n : ℕ) : quotientMass (n+2) = ‖minimumField n‖^2 := by
  rw [quotientMass, mass_values]
  exact traceFiber_mass_eq_of_representative (localTrace n) (physicalDomain n).subtype
    (representative n) (representative_trace n)

theorem minimum_isLeast (n : ℕ) :
    IsLeast {e : ℝ | ∃ v ∈ unitFiber n, ‖v‖^2 = e} (‖minimumField n‖^2) := by
  refine ⟨⟨_,minimum_mem n,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (isLeast_traceFiber_mass (localTrace n) (physicalDomain n).subtype
    (representative n) (representative_trace n)).2
    ⟨⟨v,hv.1⟩,hv.2,rfl⟩

/-- Every registered lift at this load gives the same FloorTransfer mass entry. -/
theorem quotientMass_eq_FloorTransfer (n : ℕ) (lift : LocalQuotients ℝ →ₗ[ℝ] physicalDomain n)
    (unit : localTrace n (lift (target n)) = target n) :
    quotientMass (n+2) = ‖massOrthogonalComplement (eliminated n)
      ((physicalDomain n).subtype.comp (lift.comp (liftTrace ((1/2:ℝ)^(n+2))))) unitLoad‖^2 := by
  rw [quotientMass, mass_values]
  exact traceFiber_mass_eq_massOrthogonalComplement ((1/2:ℝ)^(n+2)) (localTrace n) lift
    (physicalDomain n).subtype unitLoad unit

/-- The orthogonal FloorTransfer entry with an all-coordinate right inverse of the actual trace. -/
theorem quotientMass_eq_registered_FloorTransfer (n : ℕ) :
    quotientMass (n+2) = ‖massOrthogonalComplement (eliminated n)
      ((physicalDomain n).subtype.comp ((sectionTrace n).comp (liftTrace ((1/2:ℝ)^(n+2)))))
      unitLoad‖^2 :=
  quotientMass_eq_FloorTransfer n (sectionTrace n) (localTrace_sectionTrace n _)

theorem minimum_mass_tendsto : Tendsto (fun n => ‖minimumField n‖^2) atTop (𝓝 1) := by
  simpa only [← quotientMass_eq_norm, Function.comp_def] using
    quotientMass_tendsto.comp (tendsto_add_atTop_nat 2)

private def minimumPatch (p : ℕ) : Patch := raw (read ((p-2)+1) (minimumField (p-2)))

private theorem minimumPatch_shift (n : ℕ) :
    minimumPatch (n+2) = raw (read (n+1) (minimumField n)) := by
  unfold minimumPatch
  rw [show n+2-2 = n by omega]

private theorem minimumPatch_spec (n : ℕ) :
    InFiber (n+2) (minimumPatch (n+2)) ∧
      (minimumPatch (n+2)).mass (n+2) = ‖minimumField n‖^2 := by
  rw [minimumPatch_shift]
  obtain ⟨hr,hu⟩ := unitFiber_recovery (minimum_mem n)
  exact ⟨hu,(norm_raw _).symm.trans (congrArg (fun v : PatchField => ‖v‖^2) hr)⟩

private theorem minimumRaw_mass (n : ℕ) :
    (raw (read (n+1) (minimumField n))).mass (n+2) = ‖minimumField n‖^2 := by
  rw [← minimumPatch_shift, (minimumPatch_spec n).2]

private theorem minimumPatch_compared : Compared minimumPatch := by
  apply compared_of_minimal
  filter_upwards [eventually_ge_atTop 2] with p hp
  obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2,by omega⟩
  refine ⟨(minimumPatch_spec n).1,fun u hu => ?_⟩
  rw [(minimumPatch_spec n).2, ← norm_cap (n+1) u]
  exact (minimum_isLeast n).2 ⟨_,(field_mem_unitFiber_iff n u).2 hu,rfl⟩

/-- The divided coarse d-channel, read by physical moments of the actual minimizer. -/
def minimumProfile (n : ℕ) : ℕ → ℝ := divided ((raw (read (n+1) (minimumField n))).d 0)

theorem minimum_channel_limits :
    Tendsto (fun n => aMass (n+2) (minimumProfile n) 0 (lastIndex (n+2))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => dMass (n+2) (minimumProfile n) 0 (lastIndex (n+2)+1)) atTop (𝓝 (1/2)) := by
  obtain ⟨ha,hd⟩ := minimumPatch_compared.channel_limits
  constructor
  · simpa only [Function.comp_def, minimumPatch_shift, minimumProfile] using
      (ha.comp (tendsto_add_atTop_nat 2))
  · simpa only [Function.comp_def, minimumPatch_shift, minimumProfile] using
      (hd.comp (tendsto_add_atTop_nat 2))

theorem minimum_fixed_cutoff_escape (m : ℕ) :
    Tendsto (fun n => ‖minimumField n‖^2 - tailMass (n+2) (minimumProfile n) m) atTop (𝓝 0) := by
  simpa only [Function.comp_def, minimumPatch_shift, minimumRaw_mass, minimumProfile] using
    (minimumPatch_compared.fixed_cutoff_escape m).comp (tendsto_add_atTop_nat 2)

theorem minimum_normalized_cutoff_escape (m : ℕ) :
    Tendsto (fun n => (‖minimumField n‖^2 - tailMass (n+2) (minimumProfile n) m) /
      ‖minimumField n‖^2) atTop (𝓝 0) := by
  simpa only [Function.comp_def, minimumPatch_shift, minimumRaw_mass, minimumProfile] using
    (minimumPatch_compared.normalized_fixed_cutoff_escape m).comp (tendsto_add_atTop_nat 2)

open PhysicalStreamEdges (rotTensor edge J)
open MeasureTheory Polynomial

theorem rotBubble_eq_rotTensor (n : ℕ) (c : Fin 5) (i j : Fin (n+1)) :
    rotBubble n c i j = rotTensor c (bubble i) (bubble j) := by
  apply PiLp.ext
  intro d
  by_cases h : d = packetCellToSweep c
  · subst d
    apply Lp.ext
    apply (rotBubble_on_cell n c i j).trans
    filter_upwards [PhysicalStreamEdges.rotTensor_ae c (bubble i) (bubble j) (packetCellToSweep c)]
      with z hz
    simp [hz, PhysicalStreamEdges.rot_tensorStream, PhysicalTerminal.side, neg_mul]
  · rw [rotBubble_off_cell n c i j h]
    apply Lp.ext
    apply (Lp.coeFn_zero ℂ 2 (volume.restrict (RectangularSweep.Reflection.square d).cell)).trans
    filter_upwards [PhysicalStreamEdges.rotTensor_ae c (bubble i) (bubble j) d] with z hy
    simpa only [h, if_false, Pi.zero_apply] using hy.symm

theorem rotBubble_native (n : ℕ) (c : Fin 5) (i j : Fin (n+1)) :
    rotBubble n c i j ∈ nativeSpace (n+1) := by
  have idJ (a : ℕ) : bubble a = J (a+2) := by
    simp [bubble, J, PhysicalStreamEdges.L, Strip.increasingMode, DegreeEdgeTraceRepair.mode,
      EndpointRecovery.mode, EndpointRecovery.rescale, smul_eq_C_mul]
  have degree (a : Fin (n+1)) : J (a.val+2) ∈ degreeLE ℝ (n+2) :=
    mem_degreeLE.mpr ((mem_degreeLE.mp (PhysicalStreamEdges.J_degree _)).trans (by
      exact_mod_cast (show a.val+2 ≤ n+2 by omega)))
  rw [rotBubble_eq_rotTensor,idJ,idJ]
  obtain ⟨hi₀,hi₁⟩ := PhysicalStreamEdges.J_endpoints i
  obtain ⟨hj₀,hj₁⟩ := PhysicalStreamEdges.J_endpoints j
  exact PhysicalStreamEdges.rotTensor_native n c (degree i) (degree j) hi₀ hi₁ hj₀ hj₁

/-- The cell bubbles and the five physical top-order edge streams, before terminal cropping. -/
def streamColumns (n : ℕ) : BubbleIndex n ⊕ Fin 5 → PatchField
  | .inl (c,i,j) => rotBubble n c i j
  | .inr e => edge (J (n+2)) e

def streamSpan (n : ℕ) := Submodule.span ℝ (Set.range (streamColumns n))

private theorem orthogonal_streamColumns (n : ℕ) (v : PatchField) :
    v ∈ (streamSpan n)ᗮ ↔ v ∈ (bubbleRead n).ker ∧ (∀ e, inner ℝ (edge (J (n+2)) e) v = 0) := by
  constructor
  · intro h
    refine ⟨LinearMap.mem_ker.mpr (funext fun i => ?_),fun e => ?_⟩
    · exact h _ (Submodule.subset_span ⟨Sum.inl i,rfl⟩)
    · exact h _ (Submodule.subset_span ⟨Sum.inr e,rfl⟩)
  · intro ⟨hb,he⟩ u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      cases i with
      | inl i => exact congrFun (LinearMap.mem_ker.mp hb) i
      | inr e => exact he e
    | zero => exact inner_zero_left _
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul r w _ hw => rw [real_inner_smul_left, hw, mul_zero]

theorem streamSpan_le_native (n : ℕ) : streamSpan n ≤ nativeSpace (n+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨c,i,j⟩ | e,rfl⟩
  · exact rotBubble_native n c i j
  · exact PhysicalStreamEdges.edge_native n e (PhysicalStreamEdges.J_degree _)
      (PhysicalStreamEdges.J_endpoints n).1 (PhysicalStreamEdges.J_endpoints n).2

/-- The selected physical fiber consists exactly of terminal fields orthogonal to every
cell bubble and each correctly glued edge stream, with the prescribed free moments. -/
theorem unitFiber_eq_streamFiber (n : ℕ) :
    unitFiber n = {v | v ∈ (field (n+1)).range ⊓ (streamSpan n)ᗮ ∧
      freeTrace (PhysicalTerminal.trace n v) = unitLoad} := by
  ext v
  change (v ∈ physicalDomain n ∧ PhysicalTerminal.trace n v = liftTrace _ _) ↔ _
  rw [trace_eq_liftTrace_iff]
  have edges (ht : v ∈ (field (n+1)).range) : (∀ e, inner ℝ (edge (J (n+2)) e) v = 0) ↔
      traceLoads ((1/2:ℝ)^(n+2)) (PhysicalTerminal.trace n v) = 0 := by
    obtain ⟨x,rfl⟩ := ht
    simpa only [real_inner_comm (edge _ _)] using (PhysicalStreamEdges.trace_zero_iff n x).symm
  constructor
  · rintro ⟨⟨ht,hb⟩,he,hf⟩
    exact ⟨⟨ht,(orthogonal_streamColumns n v).2 ⟨hb,(edges ht).2 he⟩⟩,hf⟩
  · rintro ⟨⟨ht,hs⟩,hf⟩
    obtain ⟨hb,he⟩ := (orthogonal_streamColumns n v).1 hs
    exact ⟨⟨ht,hb⟩,(edges ht).1 he,hf⟩

def nativeUnitFiber (n : ℕ) : Set PatchField :=
  {v | v ∈ nativeQuotient (n+1) ⊓ (evaluate n).rangeᗮ ∧ freeTrace (PhysicalTerminal.trace n v) = unitLoad}

theorem nativeUnitFiber_subset (n : ℕ) : nativeUnitFiber n ⊆ unitFiber n := by
  rw [unitFiber_eq_streamFiber,range_field]
  rintro v ⟨⟨⟨ht,hz⟩,ho⟩,hf⟩
  exact ⟨⟨⟨ht,ho⟩,Submodule.orthogonal_le (streamSpan_le_native n) hz⟩,hf⟩

theorem quotientMass_le_native {n : ℕ} {v : PatchField} (hv : v ∈ nativeUnitFiber n) :
    quotientMass (n+2) ≤ ‖v‖^2 := by
  rw [quotientMass_eq_norm]
  exact (minimum_isLeast n).2 ⟨v,nativeUnitFiber_subset n hv,rfl⟩

/-- Sufficiency for identification with the repository's global weak-native quotient.
Only column coverage modulo the *old velocity space* is required. -/
theorem unitFiber_eq_native_of_stream_span (n : ℕ)
    (coverage : nativeSpace (n+1) ≤ streamSpan n ⊔ (evaluate n).range) :
    unitFiber n = nativeUnitFiber n := by
  apply Set.Subset.antisymm _ (nativeUnitFiber_subset n)
  rw [unitFiber_eq_streamFiber,range_field]
  rintro v ⟨⟨⟨ht,ho⟩,hs⟩,hf⟩
  have h : v ∈ (streamSpan n ⊔ (evaluate n).range)ᗮ := by
    rw [← Submodule.inf_orthogonal]
    exact ⟨hs,ho⟩
  exact ⟨⟨⟨ht,Submodule.orthogonal_le coverage h⟩,ho⟩,hf⟩

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalMovingQuotient
