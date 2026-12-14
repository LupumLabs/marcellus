import Max.Arithmetic.FiniteProbeRecovery
import Max.Arithmetic.FiniteProbeAffineAttainment
import Max.Fracture.FrozenPatchNoisyProbeCertificates
import Max.Arithmetic.FiniteDimensionalConvexHull

/-! # The fixed design for noisy frozen-patch heat reads

The exact raw prediction and lifetime pairs of finite real patches form the
convex hull of the single-drive outcomes at the prescribed mass. The drive
floor separates the inert drive from the active intervals, making this hull
compact. The fixed-design minimax theorems apply to this physical image.
-/

namespace Max.FrozenPatchNoisyDesign

open Set Matrix
open scoped BigOperators Pointwise
open FiniteProbeRecovery
open FrozenPatchNoisyProbeCertificates (Allowed FeasibleAt Record kernel lifetime pointLifetime prediction)

set_option autoImplicit false

noncomputable section

/-- The exact raw heat predictions and lifetime heat of a finite patch. -/
def patchOutcome {ι : Type*} [Fintype ι] (record : Record) (drive conductance : ι → ℝ) :
    Outcome record.reads.size :=
  (fun j => prediction (record.readAt j) drive conductance, lifetime drive conductance)

/-- All physical outcomes for the declared mass and support. -/
def exactImage (record : Record) : Set (Outcome record.reads.size) :=
  {p | ∃ (n : ℕ) (drive conductance : Fin n → ℝ),
    (∀ i, 0 ≤ conductance i) ∧ (∀ i, Allowed (record.floor : ℝ) (drive i)) ∧
      ∑ i, conductance i = (record.mass : ℝ) ∧ patchOutcome record drive conductance = p}

theorem patchOutcome_mem_exactImage {ι : Type*} [Fintype ι] {record : Record}
    {drive conductance : ι → ℝ} (nonnegative : ∀ i, 0 ≤ conductance i)
    (admitted : ∀ i, Allowed (record.floor : ℝ) (drive i))
    (mass : ∑ i, conductance i = (record.mass : ℝ)) :
    patchOutcome record drive conductance ∈ exactImage record := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, drive ∘ e, conductance ∘ e, fun i => nonnegative (e i), fun i => admitted (e i),
    (e.sum_comp conductance).trans mass, ?_⟩
  refine Prod.ext (funext fun j => ?_) ?_
  · exact e.sum_comp (fun i => conductance i * kernel (record.readAt j) (drive i))
  · exact e.sum_comp (fun i => conductance i * pointLifetime (drive i))

def admittedDrives (record : Record) : Set ℝ := {x | Allowed (record.floor : ℝ) x}

def nodeOutcome (record : Record) (drive : ℝ) : Outcome record.reads.size :=
  (fun j => kernel (record.readAt j) drive, pointLifetime drive)

/-- The image of the patches with all conductance on one allowed drive. -/
def scaledNodeImage (record : Record) : Set (Outcome record.reads.size) :=
  (fun x => (record.mass : ℝ) • nodeOutcome record x) '' admittedDrives record

private theorem patchOutcome_scaled_sum {ι : Type*} [Fintype ι] (record : Record)
    (drive weights : ι → ℝ) :
    patchOutcome record drive (fun i => weights i * (record.mass : ℝ)) =
      ∑ i, weights i • ((record.mass : ℝ) • nodeOutcome record (drive i)) := by
  simp only [smul_smul]
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [patchOutcome, prediction, nodeOutcome, Prod.fst_sum, Prod.smul_fst,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [patchOutcome, lifetime, nodeOutcome, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]

/-- Finite patches and finite convex combinations of scaled single-drive outcomes
have exactly the same predictions and lifetimes. -/
theorem exactImage_eq_convexHull {record : Record} (positive : 0 < (record.mass : ℝ)) :
    exactImage record = convexHull ℝ (scaledNodeImage record) := by
  ext p
  constructor
  · rintro ⟨n, drive, conductance, nonnegative, admitted, mass, rfl⟩
    let weights (i : Fin n) : ℝ := conductance i / (record.mass : ℝ)
    have total : ∑ i, weights i = 1 := by
      simp only [weights, ← Finset.sum_div, mass, div_self positive.ne']
    apply mem_convexHull_of_exists_fintype weights
      (fun i => (record.mass : ℝ) • nodeOutcome record (drive i))
    · exact fun i => div_nonneg (nonnegative i) positive.le
    · exact total
    · exact fun i => ⟨drive i, admitted i, rfl⟩
    · have restore : (fun i => weights i * (record.mass : ℝ)) = conductance :=
        funext fun i => div_mul_cancel₀ _ positive.ne'
      rw [← patchOutcome_scaled_sum, restore]
  · intro h
    obtain ⟨ι, _, weights, nodes, nonnegative, total, membership, equals⟩ :=
      mem_convexHull_iff_exists_fintype.mp h
    have driveWitness (i : ι) : ∃ x, Allowed (record.floor : ℝ) x ∧
        (record.mass : ℝ) • nodeOutcome record x = nodes i := membership i
    choose drive admitted atNode using driveWitness
    have mass : ∑ i, weights i * (record.mass : ℝ) = (record.mass : ℝ) := by
      rw [← Finset.sum_mul, total, one_mul]
    have physical := patchOutcome_mem_exactImage
      (fun i => mul_nonneg (nonnegative i) positive.le) admitted mass
    rw [patchOutcome_scaled_sum] at physical
    simpa only [atNode, equals] using physical

private theorem admittedDrives_eq (record : Record) :
    admittedDrives record = {0} ∪
      (Icc (-1) (-(record.floor : ℝ)) ∪ Icc (record.floor : ℝ) 1) := by
  ext x
  simp only [admittedDrives, Allowed, mem_setOf_eq, mem_union, mem_singleton_iff, mem_Icc]

private theorem pointLifetime_continuousOn (record : Record) (positive : 0 < (record.floor : ℝ)) :
    ContinuousOn (pointLifetime (F := ℝ)) (admittedDrives record) := by
  rw [admittedDrives_eq]
  let active := Icc (-1 : ℝ) (-(record.floor : ℝ)) ∪ Icc (record.floor : ℝ) 1
  have constant : ContinuousOn (fun _ : ℝ => (2 : ℝ)) active := continuous_const.continuousOn
  refine (continuousOn_singleton _ _).union_of_isClosed (constant.congr ?_)
    isClosed_singleton (isClosed_Icc.union isClosed_Icc)
  intro x hx
  have nonzero : x ≠ 0 := by
    rcases hx with left | right
    · exact ne_of_lt (left.2.trans_lt (neg_neg_of_pos positive))
    · exact ne_of_gt (positive.trans_le right.1)
  simp [pointLifetime, nonzero]

private theorem scaledNodeImage_compact {record : Record} (positive : 0 < (record.floor : ℝ)) :
    IsCompact (scaledNodeImage record) := by
  have supportCompact : IsCompact (admittedDrives record) := by
    rw [admittedDrives_eq]
    exact isCompact_singleton.union (isCompact_Icc.union isCompact_Icc)
  have continuousReads : Continuous (fun (x : ℝ) j => kernel (record.readAt j) x) :=
    continuous_pi (fun j => by unfold kernel; fun_prop)
  exact supportCompact.image_of_continuousOn
    (continuous_const.continuousOn.smul
      (continuousReads.continuousOn.prodMk (pointLifetime_continuousOn record positive)))

private theorem scaledNodeImage_nonempty (record : Record) : (scaledNodeImage record).Nonempty :=
  ⟨_, ⟨0, Or.inl rfl, rfl⟩⟩

/-- The physical exact image is nonempty, compact and convex for every valid record. -/
theorem exactImage_geometry {record : Record} (valid : record.Valid) :
    IsCompact (exactImage record) ∧ Convex ℝ (exactImage record) ∧ (exactImage record).Nonempty := by
  have mass : 0 < (record.mass : ℝ) := by exact_mod_cast valid.1
  have floor : 0 < (record.floor : ℝ) := by exact_mod_cast valid.2.1
  rw [exactImage_eq_convexHull mass]
  exact ⟨isCompact_convexHull_of_nonempty (scaledNodeImage_compact floor) (scaledNodeImage_nonempty record),
    convex_convexHull ℝ _, (scaledNodeImage_nonempty record).mono (subset_convexHull ℝ _)⟩

def errorRadii (record : Record) : Reads record.reads.size := fun j => (record.readAt j).radius

def recordedReadings (record : Record) : Reads record.reads.size := fun j => (record.readAt j).observed

/-- Exact physical outcomes with every allowed raw error added to the predictions. -/
def noisyImage (record : Record) : Set (Outcome record.reads.size) :=
  FiniteProbeRecovery.noisyImage (exactImage record) (errorRadii record)

/-- The fiber over the readings in a record is exactly the checker's physical
feasible-target set. -/
theorem feasibleAt_iff_mem_noisyImage (record : Record) (heat : ℝ) :
    FeasibleAt record heat ↔ (recordedReadings record, heat) ∈ noisyImage record := by
  constructor
  · rintro ⟨_, drive, conductance, fits, equals⟩
    let noise (j : Fin record.reads.size) : ℝ :=
      recordedReadings record j - prediction (record.readAt j) drive conductance
    have bounded : noise ∈ errorBox (errorRadii record) := by
      apply mem_errorBox.mpr
      intro j
      change |(record.readAt j).observed - prediction (record.readAt j) drive conductance| ≤ _
      rw [abs_sub_comm]
      exact fits.bounded j
    exact ⟨(patchOutcome record drive conductance, noise),
      ⟨patchOutcome_mem_exactImage fits.nonnegative fits.support fits.mass, bounded⟩,
      Prod.ext (funext fun j => by
        change prediction (record.readAt j) drive conductance + noise j = recordedReadings record j
        simp [noise]) equals⟩
  · rintro ⟨⟨_, noise⟩, ⟨⟨n, drive, conductance, nonnegative, admitted, mass, rfl⟩, bounded⟩, same⟩
    refine ⟨n, drive, conductance, ⟨nonnegative, admitted, mass, ?_⟩, congrArg Prod.snd same⟩
    intro j
    have observed : prediction (record.readAt j) drive conductance + noise j = recordedReadings record j :=
      congrFun (congrArg Prod.fst same) j
    have noise_eq : prediction (record.readAt j) drive conductance - (recordedReadings record j) =
        -noise j := by linarith only [observed]
    change |prediction (record.readAt j) drive conductance - recordedReadings record j| ≤ errorRadii record j
    rw [noise_eq, abs_neg]
    exact mem_errorBox.mp bounded j

/-- The worst common-transcript lifetime gap is attained. Half of that gap is
the unrestricted minimax radius and is also attained by an affine estimator.
A coefficient row attains the corresponding raw envelope width. -/
theorem fixed_design_minimax {record : Record} (valid : record.Valid) :
    ∃ w, IsGreatest (gaps (noisyImage record)) w ∧
      IsLeast {r | ∃ f, riskLe (noisyImage record) f r} (w/2) ∧
      IsLeast {r | ∃ (c : Reads record.reads.size) (b : ℝ),
        riskLe (noisyImage record) (fun y => b + c ⬝ᵥ y) r} (w/2) ∧
      IsLeast {u | ∃ c, rawEnvelope (exactImage record) (errorRadii record) c u} w := by
  obtain ⟨compact, convex, nonempty⟩ := exactImage_geometry valid
  have radii : ∀ j, 0 ≤ errorRadii record j := fun j => by
    change 0 ≤ ((record.readAt j).radius : ℝ)
    exact_mod_cast valid.radius_nonnegative j
  obtain ⟨w, greatest, least, envelopeLower⟩ := fixed_design_value compact convex nonempty radii
  have observedCompact : IsCompact (noisyImage record) := noisyImage_compact compact (errorRadii record)
  have observedConvex : Convex ℝ (noisyImage record) := noisyImage_convex convex (errorRadii record)
  obtain ⟨c, attains⟩ := width_envelope_attained observedCompact observedConvex greatest
  exact ⟨w, greatest, least, affine_minimax_radius observedCompact observedConvex greatest,
    ⟨⟨c, (envelope_noisyImage_iff radii c w).mp attains⟩, envelopeLower.1⟩⟩

end

end Max.FrozenPatchNoisyDesign

/-- info: 'Max.FrozenPatchNoisyDesign.patchOutcome_mem_exactImage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDesign.patchOutcome_mem_exactImage

/-- info: 'Max.FrozenPatchNoisyDesign.exactImage_eq_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDesign.exactImage_eq_convexHull

/-- info: 'Max.FrozenPatchNoisyDesign.exactImage_geometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDesign.exactImage_geometry

/-- info: 'Max.FrozenPatchNoisyDesign.feasibleAt_iff_mem_noisyImage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDesign.feasibleAt_iff_mem_noisyImage

/-- info: 'Max.FrozenPatchNoisyDesign.fixed_design_minimax' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyDesign.fixed_design_minimax
