import Navier.FreeSurface.MixedSupportResponse

/-! Source-rooted partial/full/zero retention and additional unresolved atoms. -/

namespace Navier.FreeSurface.MixedSupportRegressions

open Aeneas Aeneas.Std Result NavierFreeSurfaceCameraSource
open Set Filter MeasureTheory Navier.Semantics Navier.FreeSurface
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceWeightedObservationMeasure
open FreeSurfaceVisibilityCoverage FreeSurfaceAffineCameraFinite FreeSurfaceCameraAdmissionBridge
open FreeSurfaceCamera FreeSurfaceAffineCameraMeasure FreeSurfaceMixedSupportObservation
open MixedSupport
open scoped ENNReal NNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

noncomputable section

private def interval (word : Std.I64) : CameraSource.Interval := ⟨word, word⟩

def identityBranch (retained : Std.U32) : CameraSource.Branch where
  coefficients := Array.make 6#usize [interval 4294967296#i64, interval 0#i64,
    interval 0#i64, interval 4294967296#i64, interval 0#i64, interval 0#i64] (by rfl)
  time_q32 := 0#u64
  original_weight := 3#u32
  retained_weight := retained

def oneBranch (retained : Std.U32) : Slice CameraSource.Branch :=
  ⟨[identityBranch retained], by simp; scalar_tac⟩

@[simp] theorem oneBranch_length (retained : Std.U32) : (oneBranch retained).length = 1 := rfl

instance oneBranch_nonempty (retained : Std.U32) : NeZero (oneBranch retained).length :=
  ⟨by rw [oneBranch_length]; decide⟩

def window : CameraSource.Window := ⟨0#u64, 0#u64⟩

def fixtureReceipt (retained : Std.U32) (retainedMass omittedMass : Std.U64) : CameraSource.Receipt where
  branches := Array.make 16#usize
    (identityBranch retained :: List.replicate 15 free_surface.camera.ZERO_BRANCH) (by rfl)
  count := 1#usize
  window := window
  original_mass := 3#u64
  retained_mass := retainedMass
  omitted_mass := omittedMass
  density_cap := ⟨4294967296#u128⟩

private theorem loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (state : α) (out : β)
    (finished : body state = ok (.done out)) : loop body state = ok out := by
  rw [loop.eq_def]
  simp only [finished]

private theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (state next : α)
    (out : β) (step : body state = ok (.cont next)) (remaining : loop body next = ok out) :
    loop body state = ok out := by
  rw [loop.eq_def]
  simpa only [step] using remaining

private theorem fixture_success (retained : Std.U32) (retainedMass omittedMass : Std.U64)
    (step : free_surface.camera.admit_loop.body 0#u64 0#u64 (oneBranch retained) 1#usize
      (Array.repeat 16#usize free_surface.camera.ZERO_BRANCH) 0#u64 0#u64 0#u128 none 0#usize =
      ok (.cont ((fixtureReceipt retained retainedMass omittedMass).branches,
        3#u64, retainedMass, 4294967296#u128, none, 1#usize)))
    (subtract : (3#u64 : Std.U64) - retainedMass = ok omittedMass) :
    free_surface.camera.admit window (oneBranch retained) =
      ok (.Ok (fixtureReceipt retained retainedMass omittedMass)) := by
  have finished := loop_done
    (fun state : CameraSource.LoopState => free_surface.camera.admit_loop.body 0#u64 0#u64
      (oneBranch retained) 1#usize state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2)
    ((fixtureReceipt retained retainedMass omittedMass).branches,
      3#u64, retainedMass, 4294967296#u128, none, 1#usize)
    ((fixtureReceipt retained retainedMass omittedMass).branches,
      3#u64, retainedMass, 4294967296#u128, none)
    (by simp only [free_surface.camera.admit_loop.body,
      show ¬(1#usize : Std.Usize) < 1#usize by decide, if_false])
  have called := loop_step _
    (Array.repeat 16#usize free_surface.camera.ZERO_BRANCH, 0#u64, 0#u64, 0#u128, none, 0#usize)
    _ _ step finished
  have length : Slice.len (oneBranch retained) = 1#usize := UScalar.eq_of_val_eq (by rfl)
  have room : ¬(1#usize : Std.Usize) > free_surface.camera.MAX_AFFINE_BRANCHES := by
    unfold free_surface.camera.MAX_AFFINE_BRANCHES
    scalar_tac
  simp only [free_surface.camera.admit, window,
    show ¬(0#u64 : Std.U64) > 0#u64 by decide, if_false, length, if_neg room]
  unfold free_surface.camera.admit_loop
  rw [called]
  simp only [bind_tc_ok]
  change (if (3#u64 : Std.U64) = 0#u64 then
      ok (core.result.Result.Err free_surface.camera.CameraAdmissionError.ZeroOriginalMass)
    else do
      let omitted ← (3#u64 : Std.U64) - retainedMass
      ok (core.result.Result.Ok
        (⟨(fixtureReceipt retained retainedMass omittedMass).branches, 1#usize, window,
          3#u64, retainedMass, omitted, ⟨4294967296#u128⟩⟩ : CameraSource.Receipt))) = _
  simp only [bind_tc_ok, show ¬(3#u64 : Std.U64) = 0#u64 by decide, if_false, subtract]
  rfl

private theorem advance : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := by
  obtain ⟨next, called, value⟩ := Aeneas.Std.WP.spec_imp_exists
    (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 1#usize := by scalar_tac
  simpa only [same] using called

private theorem zero_add (word : Std.U64) : (0#u64 + word : Result Std.U64) = ok word := by
  obtain ⟨next, called, value⟩ := Aeneas.Std.WP.spec_imp_exists
    (Std.U64.add_spec (x := 0#u64) (y := word) (by scalar_tac))
  have same : next = word := by scalar_tac
  simpa only [same] using called

private theorem fixture_update (retained : Std.U32) (retainedMass omittedMass : Std.U64) :
    Array.update (Array.repeat 16#usize free_surface.camera.ZERO_BRANCH) 0#usize (identityBranch retained) =
      ok (fixtureReceipt retained retainedMass omittedMass).branches := by
  obtain ⟨next, called, value⟩ := Aeneas.Std.WP.spec_imp_exists
    (Array.update_spec (Array.repeat 16#usize free_surface.camera.ZERO_BRANCH) 0#usize
      (identityBranch retained) (by simp))
  have same : next = (fixtureReceipt retained retainedMass omittedMass).branches := by rw [value]; rfl
  simpa only [same] using called

private theorem fixture_step (retained : Std.U32) (retainedMass omittedMass : Std.U64)
    (cast : core.convert.num.FromU64U32.from retained = retainedMass)
    (density : free_surface.camera.branch_density (identityBranch retained) 0#usize window =
      ok (.Ok 4294967296#u128)) :
    free_surface.camera.admit_loop.body 0#u64 0#u64 (oneBranch retained) 1#usize
      (Array.repeat 16#usize free_surface.camera.ZERO_BRANCH) 0#u64 0#u64 0#u128 none 0#usize =
      ok (.cont ((fixtureReceipt retained retainedMass omittedMass).branches,
        3#u64, retainedMass, 4294967296#u128, none, 1#usize)) := by
  have read : Slice.index_usize (oneBranch retained) 0#usize = ok (identityBranch retained) := rfl
  have originalCast : core.convert.num.FromU64U32.from (3#u32 : Std.U32) = 3#u64 := rfl
  simp only [window] at density
  simp only [free_surface.camera.admit_loop.body,
    if_pos (by scalar_tac : (0#usize : Std.Usize) < 1#usize), core.option.Option.is_none,
    Option.isNone, ↓reduceIte, read, density, bind_tc_ok,
    if_pos (by decide : (4294967296#u128 : Std.U128) > 0#u128), lift]
  rw [show (identityBranch retained).original_weight = 3#u32 from rfl,
    show (identityBranch retained).retained_weight = retained from rfl]
  rw [originalCast, cast, zero_add, zero_add, fixture_update retained retainedMass omittedMass, advance]
  rfl

theorem full_admitted :
    free_surface.camera.admit window (oneBranch 3#u32) =
      ok (.Ok (fixtureReceipt 3#u32 3#u64 0#u64)) := by
  exact fixture_success 3#u32 3#u64 0#u64
    (fixture_step 3#u32 3#u64 0#u64 rfl (by with_unfolding_all rfl)) (by rfl)

theorem partial_admitted :
    free_surface.camera.admit window (oneBranch 1#u32) =
      ok (.Ok (fixtureReceipt 1#u32 1#u64 2#u64)) := by
  exact fixture_success 1#u32 1#u64 2#u64
    (fixture_step 1#u32 1#u64 2#u64 rfl (by with_unfolding_all rfl)) (by rfl)

theorem zero_admitted :
    free_surface.camera.admit window (oneBranch 0#u32) =
      ok (.Ok (fixtureReceipt 0#u32 0#u64 3#u64)) := by
  exact fixture_success 0#u32 0#u64 3#u64
    (fixture_step 0#u32 0#u64 3#u64 rfl (by with_unfolding_all rfl)) (by rfl)

theorem full_public_getters :
    free_surface.camera.AdmittedAffineCamera.impl.original_mass (fixtureReceipt 3#u32 3#u64 0#u64) = ok 3#u64 ∧
      free_surface.camera.AdmittedAffineCamera.impl.retained_mass (fixtureReceipt 3#u32 3#u64 0#u64) = ok 3#u64 ∧
      free_surface.camera.AdmittedAffineCamera.impl.omitted_mass (fixtureReceipt 3#u32 3#u64 0#u64) = ok 0#u64 := by
  have view := MixedSupport.public_view full_admitted
  exact ⟨view.original, view.retained, view.omitted⟩

theorem partial_public_getters :
    free_surface.camera.AdmittedAffineCamera.impl.original_mass (fixtureReceipt 1#u32 1#u64 2#u64) = ok 3#u64 ∧
      free_surface.camera.AdmittedAffineCamera.impl.retained_mass (fixtureReceipt 1#u32 1#u64 2#u64) = ok 1#u64 ∧
      free_surface.camera.AdmittedAffineCamera.impl.omitted_mass (fixtureReceipt 1#u32 1#u64 2#u64) = ok 2#u64 := by
  have view := MixedSupport.public_view partial_admitted
  exact ⟨view.original, view.retained, view.omitted⟩

theorem zero_public_getters :
    free_surface.camera.AdmittedAffineCamera.impl.original_mass (fixtureReceipt 0#u32 0#u64 3#u64) = ok 3#u64 ∧
      free_surface.camera.AdmittedAffineCamera.impl.retained_mass (fixtureReceipt 0#u32 0#u64 3#u64) = ok 0#u64 ∧
      free_surface.camera.AdmittedAffineCamera.impl.omitted_mass (fixtureReceipt 0#u32 0#u64 3#u64) = ok 3#u64 := by
  have view := MixedSupport.public_view zero_admitted
  exact ⟨view.original, view.retained, view.omitted⟩

theorem excessive_retention_refused :
    free_surface.camera.admit window (oneBranch 4#u32) =
      ok (.Err (.RetentionExceedsOriginal 0#usize)) := by
  let stored := Array.repeat 16#usize free_surface.camera.ZERO_BRANCH
  let error := free_surface.camera.CameraAdmissionError.RetentionExceedsOriginal 0#usize
  let body := fun state : CameraSource.LoopState => free_surface.camera.admit_loop.body 0#u64 0#u64
    (oneBranch 4#u32) 1#usize state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2
  have rejected : free_surface.camera.branch_density (identityBranch 4#u32) 0#usize window =
      ok (.Err error) := by with_unfolding_all rfl
  simp only [window] at rejected
  have read : Slice.index_usize (oneBranch 4#u32) 0#usize = ok (identityBranch 4#u32) := rfl
  have first : body (stored, 0#u64, 0#u64, 0#u128, none, 0#usize) =
      ok (.cont (stored, 0#u64, 0#u64, 0#u128, some error, 1#usize)) := by
    simp only [body, free_surface.camera.admit_loop.body,
      if_pos (by scalar_tac : (0#usize : Std.Usize) < 1#usize), core.option.Option.is_none,
      Option.isNone, ↓reduceIte, read, rejected, bind_tc_ok, advance]
    rfl
  have finished : body (stored, 0#u64, 0#u64, 0#u128, some error, 1#usize) =
      ok (.done (stored, 0#u64, 0#u64, 0#u128, some error)) := by
    simp only [body, free_surface.camera.admit_loop.body,
      if_neg (by scalar_tac : ¬(1#usize : Std.Usize) < 1#usize)]
  have called := loop_step body (stored, 0#u64, 0#u64, 0#u128, none, 0#usize)
    (stored, 0#u64, 0#u64, 0#u128, some error, 1#usize)
    (stored, 0#u64, 0#u64, 0#u128, some error) first (loop_done body _ _ finished)
  have length : Slice.len (oneBranch 4#u32) = 1#usize := UScalar.eq_of_val_eq (by rfl)
  have room : ¬(1#usize : Std.Usize) > free_surface.camera.MAX_AFFINE_BRANCHES := by
    unfold free_surface.camera.MAX_AFFINE_BRANCHES
    scalar_tac
  simp only [free_surface.camera.admit, window,
    show ¬(0#u64 : Std.U64) > 0#u64 by decide, if_false, length, if_neg room]
  unfold free_surface.camera.admit_loop
  rw [called]
  rfl

def identityChoices (retained : Std.U32) : Choices (oneBranch retained) :=
  fun _ => ![4294967296, 0, 0, 4294967296, 0, 0]

theorem identity_selected (retained : Std.U32) : Selected (oneBranch retained) (identityChoices retained) := by
  intro j i
  have same : j = 0 := Fin.eq_zero j
  subst j
  fin_cases i <;> norm_num [FreeSurfaceAffineCameraGeometry.selection, identityChoices, branch,
    CameraSource.coefficients, CameraSource.coefficient, CameraSource.inputBranch, CameraSource.box,
    oneBranch, identityBranch, interval, Array.make]

theorem matrices_identity (retained : Std.U32) : matrices (identityChoices retained) = fun _ => 1 := by
  funext j i k
  fin_cases i <;> fin_cases k <;>
    norm_num [matrices, identityChoices, FreeSurfaceAffineCameraGeometry.matrix, CameraModel.scale,
      Matrix.one_apply, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem offsets_zero (retained : Std.U32) : offsets (identityChoices retained) = fun _ => 0 := by
  funext j i
  fin_cases i <;> change (0 : ℝ) / CameraModel.scale = 0 <;> exact zero_div _

theorem times_zero (retained : Std.U32) : times 0 (oneBranch retained) = fun _ => 0 := by
  funext j
  have same : j = 0 := Fin.eq_zero j
  subst j
  norm_num [times, branch, CameraSource.inputBranch, oneBranch, identityBranch]

theorem fixture_hit (retained : Std.U32) (z : Source (oneBranch retained).length) :
    FreeSurfaceAffineCameraFinite.hit (matrices (identityChoices retained))
      (offsets (identityChoices retained)) z = physicalScale z.2 := by
  rw [matrices_identity, offsets_zero]
  simp [FreeSurfaceAffineCameraFinite.hit, FreeSurfaceAffineCameraMeasure.hit, affine]

private theorem contains_window : Icc (first 0 window) (last 0 window) ⊆ Icc (0 : ℝ) 1 := by
  intro t inside
  have same : t = 0 := by simpa [first, last, window] using inside
  subst t
  norm_num

private theorem empty_inside (retained : Std.U32) : ∀ᵐ z ∂(0 : Measure (Source (oneBranch retained).length)),
    FreeSurfaceAffineCameraFinite.time (times 0 (oneBranch retained)) z ∈ Icc (0 : ℝ) 1 := by
  rw [ae_zero]
  exact Filter.eventually_bot

def fullObservation : Observation (Source (oneBranch 3#u32).length) 0 1 :=
  observation 0 full_admitted (identityChoices 3#u32) (identity_selected 3#u32) 0 1 contains_window 0 (empty_inside _)

def partialObservation : Observation (Source (oneBranch 1#u32).length) 0 1 :=
  observation 0 partial_admitted (identityChoices 1#u32) (identity_selected 1#u32) 0 1 contains_window 0 (empty_inside _)

def zeroObservation : Observation (Source (oneBranch 0#u32).length) 0 1 :=
  observation 0 zero_admitted (identityChoices 0#u32) (identity_selected 0#u32) 0 1 contains_window 0 (empty_inside _)

theorem full_masses : fullObservation.mass = 3 ∧ fullObservation.retained.real univ = 3 ∧
    fullObservation.omitted.real univ = 0 := by
  simp only [fullObservation, MixedSupport.original_mass, MixedSupport.retained_mass, MixedSupport.omitted_mass]
  norm_num [fixtureReceipt, measureReal_def]

theorem partial_masses : partialObservation.mass = 3 ∧ partialObservation.retained.real univ = 1 ∧
    partialObservation.omitted.real univ = 2 := by
  simp only [partialObservation, MixedSupport.original_mass, MixedSupport.retained_mass, MixedSupport.omitted_mass]
  norm_num [fixtureReceipt, measureReal_def]

theorem zero_masses : zeroObservation.mass = 3 ∧ zeroObservation.retained.real univ = 0 ∧
    zeroObservation.omitted.real univ = 3 := by
  simp only [zeroObservation, MixedSupport.original_mass, MixedSupport.retained_mass, MixedSupport.omitted_mass]
  norm_num [fixtureReceipt, measureReal_def]

def partialCamera : RetainedCamera partialObservation :=
  diffuse 0 partial_admitted (identityChoices 1#u32) (identity_selected 1#u32) 0 1 contains_window 0
    (empty_inside _) (by decide)

theorem partial_camera_identities :
    partialCamera.camera.original = partialObservation.retained ∧
      partialCamera.camera.time = partialObservation.time ∧
      partialCamera.camera.hit = partialObservation.hit ∧ partialCamera.camera.mass = 1 := by
  exact ⟨partialCamera.original_eq, partialCamera.time_eq, partialCamera.hit_eq,
    partialCamera.mass_eq.trans partial_masses.2.1⟩

theorem partial_time_hit (z : Source (oneBranch 1#u32).length) :
    partialObservation.time z = 0 ∧ partialObservation.hit z = physicalScale z.2 := by
  constructor
  · change FreeSurfaceAffineCameraFinite.time (times 0 (oneBranch 1#u32)) z = 0
    rw [times_zero]
    rfl
  · exact fixture_hit 1#u32 z

theorem partial_time_marginal : partialCamera.camera.timeMarginal = Measure.dirac 0 := by
  change (retainedCamera 0 partial_admitted (identityChoices 1#u32) (identity_selected 1#u32)
    0 1 contains_window (by decide)).timeMarginal = _
  rw [retained_camera_marginal, times_zero]
  have weights : retainedWeights (oneBranch 1#u32) = fun _ => 1 := by
    funext j
    have same : j = 0 := Fin.eq_zero j
    subst j
    norm_num [retainedWeights, branch, CameraSource.inputBranch, oneBranch, identityBranch]
  rw [weights]
  simp [Measure.sum_fintype]

theorem zero_retained_empty : zeroObservation.retained = 0 :=
  MixedSupport.zero_retained 0 zero_admitted (identityChoices 0#u32) (identity_selected 0#u32)
    0 1 contains_window 0 (empty_inside _) (by decide)

theorem zero_has_no_camera : IsEmpty (RetainedCamera zeroObservation) :=
  RetainedCamera.no_camera_of_zero zero_retained_empty

theorem zero_response_all_charged :
    CameraSource.PublicView (oneBranch 0#u32) window (fixtureReceipt 0#u32 0#u64 3#u64) ∧
      |output zeroObservation (fun _ => 1) - output zeroObservation (fun _ => 0)| ≤ 1 := by
  have bound := public_zero_response 0 zero_admitted (identityChoices 0#u32) (identity_selected 0#u32)
    0 1 contains_window 0 (empty_inside _) (by decide)
    (integrable_const (0 : ℝ)) (integrable_const (1 : ℝ)) (oscillation := 1)
    (by norm_num) (by filter_upwards [] with z; norm_num)
  refine ⟨bound.1, ?_⟩
  have estimate := bound.2
  norm_num [fixtureReceipt, measureReal_def] at estimate
  exact estimate

/-- This atom uses the existing branch label and therefore the existing time zero. -/
def atom : Measure (Source (oneBranch 1#u32).length) := Measure.dirac (0, 0)

instance atom_finite : IsFiniteMeasure atom := by unfold atom; infer_instance

private theorem atoms_inside : ∀ᵐ z ∂(atom + atom),
    FreeSurfaceAffineCameraFinite.time (times 0 (oneBranch 1#u32)) z ∈ Icc (0 : ℝ) 1 := by
  apply Eventually.of_forall
  intro z
  rw [times_zero]
  norm_num [FreeSurfaceAffineCameraFinite.time]

def mixedObservation : Observation (Source (oneBranch 1#u32).length) 0 1 :=
  observation 0 partial_admitted (identityChoices 1#u32) (identity_selected 1#u32) 0 1 contains_window
    (atom + atom) atoms_inside

theorem mixed_masses : mixedObservation.mass = 5 ∧ mixedObservation.retained.real univ = 1 ∧
    mixedObservation.omitted.real univ = 4 := by
  simp only [mixedObservation, MixedSupport.original_mass, MixedSupport.retained_mass, MixedSupport.omitted_mass]
  norm_num [fixtureReceipt, measureReal_def, atom]

def atomResponse : Source (oneBranch 1#u32).length → ℝ := by
  classical
  exact fun z => if FreeSurfaceAffineCameraFinite.hit (matrices (identityChoices 1#u32))
    (offsets (identityChoices 1#u32)) z = 0 then 1 else 0

theorem mixed_atom_exact : output mixedObservation atomResponse = 2 / 5 := by
  let c := cameraOfMeaning 0 (oneBranch 1#u32) window (fixtureReceipt 1#u32 1#u64 2#u64)
    (MixedSupport.meaning partial_admitted) (identityChoices 1#u32) (identity_selected 1#u32)
  have away : atomResponse =ᵐ[c.original] fun _ => 0 := by
    have null := spatial_atom_zero c 0
    have avoid : ∀ᵐ z ∂c.original, c.hit z ≠ 0 := by
      simpa only [ae_iff, not_not] using null
    exact avoid.mono (fun z hz => by simp [atomResponse, c] at hz ⊢; exact hz)
  have diffuseIntegrable : Integrable atomResponse c.original :=
    (integrable_const (0 : ℝ)).congr away.symm
  have atomIntegrable : Integrable atomResponse atom := by
    unfold atom
    exact integrable_dirac (by finiteness)
  unfold output
  rw [mixed_masses.1]
  change (∫ z, atomResponse z ∂(c.original + (atom + atom))) / 5 = _
  rw [integral_add_measure diffuseIntegrable (atomIntegrable.add_measure atomIntegrable),
    integral_add_measure atomIntegrable atomIntegrable, integral_congr_ae away, integral_zero]
  norm_num [atom, atomResponse, fixture_hit, physicalScale]

end
end Navier.FreeSurface.MixedSupportRegressions
