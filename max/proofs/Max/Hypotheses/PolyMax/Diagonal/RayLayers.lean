import Max.Hypotheses.PolyMax.Resolution.SplitScale

/-! # Continuity of the nearest-site scale -/
namespace Max.Hypotheses.PolyMax.Diagonal.RayLayers

open Resolution.SplitScale Finset
set_option autoImplicit false

variable {n : ℕ} [NeZero n]

theorem gap_cont (p : Fin n → Space) : Continuous (gap p) := by
  have h := Continuous.finset_inf' (f := fun i x => dist x (p i)) univ_nonempty
    (fun _ _ => continuous_id.dist continuous_const)
  convert h using 1
  funext x
  rw [Finset.inf'_apply]
  rfl

end Max.Hypotheses.PolyMax.Diagonal.RayLayers
