import Max.Hypotheses.PolyMax.ComplexDegree.Site.Shape
import Max.Hypotheses.PolyMax.ComplexDegree.Site.Regular
import Max.Hypotheses.PolyMax.ComplexDegree.Power

/-! # Four choices at a weak site and two at every other label -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Site

variable {n : ℕ} {p : Fin n → Space} {i j : Fin n}

/-- The complete site list, including simplicity at every listed point. -/
theorem count (hp : Function.Injective p) (ne : j ≠ i) :
    ∃ S : Finset (Lift.Point n), S.card = 4 * 2^(n-1) ∧
      (∀ z ∈ S, Seed.Valid p j ⟨.site i,z⟩) ∧
      ∀ z, (model p j i).system z = 0 → z ∈ S := by
  classical
  obtain ⟨F, size, mem⟩ := power_choices (k := 4) {i} (by decide) (target_ne hp ne)
  let f (u : Fin n → ℂ) := pack (atSite p j i u) u
  have inj : Function.Injective f := fun _ _ h => congrArg invDist h
  refine ⟨F.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, size, Finset.card_singleton, pow_one]
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    have h : Powers p j i u := (mem u).mp hu
    exact valid ne ((root_iff ne).mpr (h.solution hp ne))
  intro z hz
  obtain ⟨pow, x⟩ := ((root_iff ne).mp hz).shape ne
  exact Finset.mem_image.mpr ⟨invDist z, (mem _).mpr pow,
    point_ext (by simpa only [f, pos_pack] using x.symm) rfl⟩

end Site

end
end Max.Hypotheses.PolyMax.ComplexDegree
