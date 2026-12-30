import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinCount
import Max.Hypotheses.PolyMax.Diagonal.JointPolynomialGate

/-! # All seven original labels for the polynomial angular test

The inventory is exhaustive on each physical array. Its size is
not presumed maximal. The order of quantifiers leaves t free
until after h and any further finite collection of open tests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSeven

open Electrostatics Electrostatics.ExteriorStability Cascade Cascade.Scale
open BranchPairsRayTwinSmooth Filter Topology Metric SignSpread.StableCompact
open BranchPairsRayTwinRadii BranchPairsRayTwinModel BranchPairsRayTwinOld
open Set hiding center
open BranchPairsRayTwinCount Diagonal JointPolynomialGate Level

set_option autoImplicit false
noncomputable section


variable {h : ℝ}

theorem eligible (g : Radii h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Eligible (w h t) ∧ (∀ i, 0 < (w h t).2 i) ∧
      ∃ z : Fin 7 → Space, Nonempty (Sample (w h t).1 (w h t).2 0 z) ∧
        ∀ x, Equilibrium (w h t).1 (w h t).2 x ↔ x ∈ Set.range z := by
  have sep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, point center t (shift h) ≠ p h i := by
    apply eventually_all.mpr
    intro i
    exact (show Continuous (fun u => point center u (shift h)) by
      unfold point; fun_prop).continuousAt.eventually_ne (by
        simpa [point] using (initial g.positive g.small).1 i)
  filter_upwards [BranchPairsRayTwinCount.count g,sep.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t stated good ht
  obtain ⟨fin,size,reg⟩ := stated
  have tp : 0 < t := ht
  have hp : Function.Injective (w h t).1 :=
    Fin.cons_injective_of_injective (by rintro ⟨i,e⟩; exact good i e.symm)
      (BranchPairsRayTwinData.inj (A h))
  have act : ∀ i, 0 < (w h t).2 i := by
    intro i
    cases i using Fin.cases with
    | zero => exact mul_pos (pow_pos tp 3) (cp g.positive g.small)
    | succ i => exact old_pos g i
  letI := fin.fintype
  let e := (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard (roots h t)).trans size)).symm
  refine ⟨⟨hp,fun i => (act i).ne',reg⟩,act,Subtype.val ∘ e,
    ⟨⟨Subtype.val_injective.comp e.injective,fun j =>
      Level.zero_iff.mpr (reg _ (e j).property)⟩⟩,fun x => ?_⟩
  constructor
  · exact fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩
  rintro ⟨j,rfl⟩
  exact (e j).property

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinSeven
