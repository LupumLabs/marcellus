import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local
import Max.Hypotheses.PolyMax.Offplane.Split.Stable

/-! # Lower semicontinuity of the count of planar maxima

For each fixed open set the count cannot decrease under sufficiently
small perturbations within the site plane. The other equilibria may be singular.
The charges may change sign and labels need not be distinct for this result.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Transfer

open Statement Geometry Filter Topology Offplane.Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

theorem maximum_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v,p j⟫ = b) {x : Space} :
    x ∈ maxima p q v b ↔ Peak.Maximum p q v b x :=
  ⟨fun h => Peak.maximum hv level h.2.1 h.1 h.2.2, fun m => ⟨m.crit,m.plane,m.down⟩⟩

/-- Simultaneous lower bound for all selected maxima in an open set. -/
theorem local_count (hv : ‖v‖ = 1) (level : ∀ j, ⟪v,p j⟫ = b) (q : Fin n → ℝ)
    {U : Set Space} (openU : IsOpen U) :
    ∀ᶠ d : Stable.Data n in 𝓝 (p,q), (∀ j, ⟪v,d.1 j⟫ = b) →
      (maxima p q v b ∩ U).encard ≤ (maxima d.1 d.2 v b ∩ U).encard := by
  let J := maxima p q v b ∩ U
  have finite : J.Finite := (Local.finite_maxima hv level).inter_of_left U
  letI : Fintype J := finite.fintype
  have h (j : J) : Peak.Maximum p q v b j.1 := (maximum_iff hv level).mp j.2.1
  have near (j : J) : U ∈ 𝓝 j.1 := openU.mem_nhds j.2.2
  have retain := Stable.retain (X := fun j : J => j.1) (U := fun _ => U)
    hv level Subtype.val_injective h near
  filter_upwards [retain] with d r plane
  obtain ⟨Y, inj, hy⟩ := r plane
  let F : J → (maxima d.1 d.2 v b ∩ U : Set Space) := fun j =>
    ⟨Y j, (maximum_iff hv plane).mpr (hy j).2, (hy j).1⟩
  exact ENat.card_le_card_of_injective (f := F) fun _ _ eq => inj (congrArg Subtype.val eq)

theorem total (hv : ‖v‖ = 1) (level : ∀ j, ⟪v,p j⟫ = b) (q : Fin n → ℝ) :
    ∀ᶠ d : Stable.Data n in 𝓝 (p,q), (∀ j, ⟪v,d.1 j⟫ = b) →
      (maxima p q v b).encard ≤ (maxima d.1 d.2 v b).encard := by
  simpa using local_count hv level q isOpen_univ

theorem side (hv : ‖v‖ = 1) (level : ∀ j, ⟪v,p j⟫ = b) (q : Fin n → ℝ)
    (o e : Space) :
    ∀ᶠ d : Stable.Data n in 𝓝 (p,q), (∀ j, ⟪v,d.1 j⟫ = b) →
      (above (maxima p q v b) o e).encard ≤ (above (maxima d.1 d.2 v b) o e).encard :=
  local_count hv level q (U := {x | 0 < ⟪e,x-o⟫}) (isOpen_lt continuous_const (by fun_prop))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Transfer
