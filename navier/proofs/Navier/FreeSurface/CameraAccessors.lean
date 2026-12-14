import Navier.FreeSurface.CameraAdmission

/-! The public receipt and coefficient accessors preserve the admitted words. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceCameraSource

namespace Navier.FreeSurface.CameraSource

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem branch_constructor_total (values : Array Interval 6#usize) (time : Std.U64)
    (original retained : Std.U32) :
    free_surface.camera.AffineBranch.new values time original retained =
      ok ⟨values, time, original, retained⟩ := rfl

theorem branch_accessors_total (branch : Branch) :
    free_surface.camera.AffineBranch.impl.coefficients branch = ok branch.coefficients ∧
    free_surface.camera.AffineBranch.impl.time_q32 branch = ok branch.time_q32 ∧
    free_surface.camera.AffineBranch.impl.original_weight branch = ok branch.original_weight ∧
    free_surface.camera.AffineBranch.impl.retained_weight branch = ok branch.retained_weight :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem interval_accessors_total (interval : Interval) :
    free_surface.camera.ClosedQ32.lower_q32 interval = ok interval.lower ∧
    free_surface.camera.ClosedQ32.upper_q32 interval = ok interval.upper := ⟨rfl, rfl⟩

theorem window_accessors_total (window : Window) :
    free_surface.camera.TimeWindow.impl.first_q32 window = ok window.first_q32 ∧
    free_surface.camera.TimeWindow.impl.last_q32 window = ok window.last_q32 := ⟨rfl, rfl⟩

theorem receipt_branch_total (receipt : Receipt) (index : Std.Usize) :
    ∃ result, free_surface.camera.AdmittedAffineCamera.branch receipt index = ok result := by
  by_cases count : index < receipt.count
  · by_cases bound : index < free_surface.camera.MAX_AFFINE_BRANCHES
    · have inside : index.val < receipt.branches.length := by
        have := limit_value
        have := receipt.branches.property
        scalar_tac
      obtain ⟨branch, called, _⟩ := spec_imp_exists (Array.index_usize_spec receipt.branches index inside)
      exact ⟨some branch, by simp only [free_surface.camera.AdmittedAffineCamera.branch,
        if_pos count, if_pos bound, called, bind_tc_ok]⟩
    · exact ⟨none, by simp only [free_surface.camera.AdmittedAffineCamera.branch, if_pos count, if_neg bound]⟩
  · exact ⟨none, by simp only [free_surface.camera.AdmittedAffineCamera.branch, if_neg count]⟩

def publicBranch (receipt : Receipt) (index : Std.Usize) :
    Result (Option (Array Interval 6#usize × Std.U64 × Std.U32 × Std.U32)) := do
  let entry ← free_surface.camera.AdmittedAffineCamera.branch receipt index
  match entry with
  | none => ok none
  | some branch =>
    let values ← free_surface.camera.AffineBranch.impl.coefficients branch
    let time ← free_surface.camera.AffineBranch.impl.time_q32 branch
    let original ← free_surface.camera.AffineBranch.impl.original_weight branch
    let retained ← free_surface.camera.AffineBranch.impl.retained_weight branch
    ok (some (values, time, original, retained))

structure PublicView (branches : Slice Branch) (window : Window) (receipt : Receipt) : Prop where
  count : free_surface.camera.AdmittedAffineCamera.branch_count receipt = ok (Slice.len branches)
  window_call : free_surface.camera.AdmittedAffineCamera.impl.window receipt = ok window
  first : (do let stored ← free_surface.camera.AdmittedAffineCamera.impl.window receipt
              free_surface.camera.TimeWindow.impl.first_q32 stored) = ok window.first_q32
  last : (do let stored ← free_surface.camera.AdmittedAffineCamera.impl.window receipt
             free_surface.camera.TimeWindow.impl.last_q32 stored) = ok window.last_q32
  original : free_surface.camera.AdmittedAffineCamera.impl.original_mass receipt = ok receipt.original_mass
  retained : free_surface.camera.AdmittedAffineCamera.impl.retained_mass receipt = ok receipt.retained_mass
  omitted : free_surface.camera.AdmittedAffineCamera.impl.omitted_mass receipt = ok receipt.omitted_mass
  density : (do let bound ← free_surface.camera.AdmittedAffineCamera.impl.density_cap receipt
                free_surface.camera.DensityCapQ32.raw_q32 bound) = ok receipt.density_cap.«raw»
  branch : ∀ index : Std.Usize, index.val < branches.length →
    publicBranch receipt index = ok (some ((inputBranch branches index.val).coefficients,
      (inputBranch branches index.val).time_q32, (inputBranch branches index.val).original_weight,
      (inputBranch branches index.val).retained_weight))
  endpoints : ∀ index : Std.Usize, index.val < branches.length → ∀ axis : Fin 6,
    free_surface.camera.ClosedQ32.lower_q32 (coefficient (inputBranch branches index.val) axis) =
      ok (coefficient (inputBranch branches index.val) axis).lower ∧
    free_surface.camera.ClosedQ32.upper_q32 (coefficient (inputBranch branches index.val) axis) =
      ok (coefficient (inputBranch branches index.val) axis).upper

theorem public_view (branches : Slice Branch) (window : Window) (receipt : Receipt)
    (meaning : Meaning branches window receipt) : PublicView branches window receipt := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact congrArg ok meaning.length_eq
  · exact congrArg ok meaning.window_eq
  · change ok receipt.window.first_q32 = ok window.first_q32
    rw [meaning.window_eq]
  · change ok receipt.window.last_q32 = ok window.last_q32
    rw [meaning.window_eq]
  · intro index inside
    have count : index < receipt.count := by rw [meaning.length_eq]; scalar_tac
    have receiptBound := meaning.length_bound
    have bound : index < free_surface.camera.MAX_AFFINE_BRANCHES := by have := limit_value; scalar_tac
    have arrayInside : index.val < receipt.branches.length := by have := receipt.branches.property; scalar_tac
    obtain ⟨branch, called, same⟩ := spec_imp_exists (Array.index_usize_spec receipt.branches index arrayInside)
    have stored := meaning.stored index.val inside
    have branchSame : branch = inputBranch branches index.val := by
      rw [same]
      simpa only [getElem!_pos receipt.branches.val index.val arrayInside] using stored
    simp only [publicBranch, free_surface.camera.AdmittedAffineCamera.branch, if_pos count, if_pos bound,
      called, bind_tc_ok, branchSame, free_surface.camera.AffineBranch.impl.coefficients,
      free_surface.camera.AffineBranch.impl.time_q32, free_surface.camera.AffineBranch.impl.original_weight,
      free_surface.camera.AffineBranch.impl.retained_weight]
  · intro index _ axis
    exact interval_accessors_total _

theorem admit_public_success (window : Window) (branches : Slice Branch) (receipt : Receipt)
    (actual : free_surface.camera.admit window branches = ok (.Ok receipt)) :
    Meaning branches window receipt ∧ PublicView branches window receipt := by
  have meaning := admit_success window branches receipt actual
  exact ⟨meaning, public_view branches window receipt meaning⟩

end Navier.FreeSurface.CameraSource
