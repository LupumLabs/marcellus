import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinGuard
import Max.Hypotheses.Electrostatics.ExteriorStability
import Max.Hypotheses.PolyMax.SignSpread.StableCompact

/-! # Exact local count for the old regular root after insertion

All model zeros persist, and the inverse-square guard prevents
any unscaled loss. This gives an exact count at each sufficiently
small scale, even after shrinking the fixed observation region.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinZoom

open Electrostatics Electrostatics.ExteriorStability Cascade Cascade.Scale
open BranchPairsRayTwinSmooth Filter Topology Metric Set SignSpread.StableCompact

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}

theorem regular (root : Equilibrium p q s) (tp : 0 < t) (ne : z ≠ a)
    (away : ∀ i, point s t z ≠ p i) (zero : extended p q s a c t z = 0)
    (bij : Function.Bijective (fderiv ℝ (extended p q s a c t) z)) :
    Nondegenerate (Scale.insert p s a t) (load q c t) (point s t z) := by
  have germ : extended p q s a c t =ᶠ[𝓝 z] scaled p q s a c t := by
    have ok : ∀ᶠ y in 𝓝 z, ∀ i, point s t y ≠ p i :=
      eventually_all.mpr fun i => (point_deriv s z t).continuousAt.eventually_ne (away i)
    filter_upwards [ok] with y hy using same root tp a c hy
  rw [germ.fderiv_eq,physical_deriv tp ne away] at bij
  rw [same root tp a c away,scaled_eq tp,smul_eq_zero] at zero
  exact ⟨⟨off tp ne away,zero.resolve_left (inv_ne_zero tp.ne')⟩,bij⟩

theorem zoom (reg : Nondegenerate p q s) (cp : 0 < c) (V : Finset Space)
    (all : ∀ z, z ∈ V ↔ z ≠ a ∧ model (Limit.linear p q s) a c z = 0)
    (bij : ∀ z ∈ V, Function.Bijective (Limit.slope (Limit.linear p q s) a c z)) :
    ∃ U ∈ 𝓝 s, ∀ W ∈ 𝓝 s, W ⊆ U → ∀ᶠ t in 𝓝[>] (0:ℝ),
      let H := {x ∈ W | Equilibrium (Scale.insert p s a t) (load q c t) x}
      H.Finite ∧ H.ncard = V.card ∧
        ∀ x ∈ H, Nondegenerate (Scale.insert p s a t) (load q c t) x := by
  obtain ⟨K,hK,out,ev⟩ := BranchPairsRayTwinGuard.guard reg a cp
  obtain ⟨U,hu,ou,us⟩ := _root_.mem_nhds_iff.mp ev
  obtain ⟨J,hJ,sub,avoid⟩ := exists_compact_between
    (hK.union V.finite_toSet.isCompact) (isClosed_singleton (x := a)).isOpen_compl
    (union_subset out fun z hz => ((all z).mp hz).1)
  let F := extended p q s a c
  have hv : zeros J (F 0) = (V : Set Space) := by
    ext z
    constructor
    · intro hz
      exact (all z).mpr ⟨avoid hz.1, (value reg.1 (avoid hz.1) c).symm.trans hz.2⟩
    intro hz
    obtain ⟨ne,zero⟩ := (all z).mp hz
    exact ⟨interior_subset (sub (Or.inr hz)),(value reg.1 ne c).trans zero⟩
  have uniformCount := (exact_count (F := F) (p := 0) hJ
    (fun z hz => (smooth reg.1.1 q (avoid hz) c).continuousAt)
    (fun z hz => sub (Or.inr (hv ▸ hz)))
    (fun z hz => smooth reg.1.1 q (avoid hz.1) c)
    (fun z hz => by
      rw [show F 0 = extended p q s a c 0 from rfl,
        BranchPairsRayTwinSmooth.derivative reg.1 (avoid hz.1)]
      exact bij z (show z ∈ (V : Set Space) from hv ▸ hz))).2
  refine ⟨U,ou.mem_nhds us,?_⟩
  intro W hw subW
  have loc : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ J, point s t z ∈ W ∧ ∀ i, point s t z ≠ p i := by
    apply uniform (test := fun w : ℝ × Space => point s w.1 w.2 ∈ W ∧
      ∀ i, point s w.1 w.2 ≠ p i) hJ
    intro z _
    have td : Tendsto (fun w : ℝ × Space => point s w.1 w.2) (𝓝 (0,z)) (𝓝 s) := by
      simpa [point] using (show Continuous (fun w : ℝ × Space => s + w.1 • w.2) by
        fun_prop).continuousAt (x := (0,z)) |>.tendsto
    exact (td.eventually hw).and (eventually_all.mpr fun i =>
      td.eventually (isOpen_ne.mem_nhds (reg.1.1 i)))
  filter_upwards [self_mem_nhdsWithin,loc.filter_mono nhdsWithin_le_nhds,
    uniformCount.filter_mono nhdsWithin_le_nhds] with t ht ht' hs
  have tp : 0 < t := ht
  have nd : ∀ z ∈ zeros J (F t),
      Nondegenerate (Scale.insert p s a t) (load q c t) (point s t z) := fun z hz =>
    regular reg.1 tp (avoid hz.1) (ht' z hz.1).2 hz.2 (hs.2.2 z hz).2
  have eq : {x ∈ W | Equilibrium (Scale.insert p s a t) (load q c t) x} =
      point s t '' zeros J (F t) := by
    ext x
    constructor
    · rintro ⟨hx,hit⟩
      obtain ⟨z,hz,rfl⟩ := hu (subW hx) t tp hit
      have mem := interior_subset (sub (Or.inl hz))
      exact ⟨z,⟨mem,by rw [show F t = extended p q s a c t from rfl,same reg.1 tp a c (ht' z mem).2,
        scaled_eq tp,hit.2,smul_zero]⟩,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨(ht' z hz.1).1,(nd z hz).1⟩
  dsimp only
  rw [eq,ncard_image_of_injective _ (show Function.Injective (point s t) from
    fun _ _ h => smul_right_injective _ tp.ne' (add_left_cancel h)),hs.2.1,hv,
    ncard_coe_finset]
  exact ⟨hs.1.image _,rfl,forall_mem_image.mpr nd⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinZoom
