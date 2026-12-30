import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Balance
import Max.Hypotheses.PolyMax.Annulus.Fractional.Geometry

/-! # A distance margin for every array in general position -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Annulus.Distance Finset

namespace General

variable {n : ℕ} {p : Fin n → Space}

private theorem with_infinity (gp : General p) {s : Finset (Fin n)} (hs : s.card ≤ 4) :
    LinearIndependent ℂ (fun i : Option s => column p (i.map Subtype.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c rel
  rw [Fintype.sum_option] at rel
  let f (i : Fin n) := if h : i ∈ s then c (some ⟨i,h⟩) else (0 : ℂ)
  have total : ∑ i ∈ s, f i = 0 := by
    rw [← s.sum_coe_sort]
    simpa [f,column,lift,Prod.fst_sum] using congrArg Prod.fst rel
  have mom : ∑ i ∈ s, f i • embed (p i) = 0 := by
    rw [← s.sum_coe_sort]
    change ∑ i : s, f i • coords (p i) = (0 : Fin 3 → ℂ)
    simpa [f,column,lift,Prod.fst_sum,Prod.snd_sum] using congrArg (fun x => x.2.1) rel
  have zero (i : s) : c (some i) = 0 := by
    simpa [f] using gp.moment_constant hs total (r := 0)
      (fun _ _ => by rw [mom,zero_dotProduct]) i i.property
  rintro (_|i)
  · simpa [zero,column] using congrArg (fun x => x.2.2) rel
  exact zero i

theorem lifted (gp : General p) (s : Finset (Option (Fin n))) (hs : s.card ≤ 4) :
    LinearIndependent ℂ (fun i : s => column p i) := by
  let t := s.eraseNone
  have cover (i : s) : ∃ j : Option t, j.map Subtype.val = i.val := by
    rcases i with ⟨_|i,hi⟩
    · exact ⟨none,rfl⟩
    exact ⟨some ⟨i,mem_eraseNone.mpr hi⟩,rfl⟩
  choose g hg using cover
  have inj : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    rw [← hg i,← hg j,h]
  have ht : t.card ≤ 4 := (card_eraseNone_le s).trans hs
  have eq : (fun i : s => column p i) =
      (fun i : Option t => column p (i.map Subtype.val)) ∘ g := by
    funext i
    exact congrArg (column p) (hg i).symm
  rw [eq]
  exact (gp.with_infinity ht).comp g inj

theorem geometry (gp : General p) : ∃ M, Fractional.Geometry p M := by
  obtain ⟨M,hM,m⟩ := (exists_margin_iff p).mpr gp.lifted
  refine ⟨max M (max n ‖p‖),hM.trans (le_max_left ..),
    le_max_of_le_right (le_max_left ..),fun i => ?_,m.mono (le_max_left ..)⟩
  exact le_max_of_le_right (le_max_of_le_right (norm_le_pi_norm p i))

end General

end
end Max.Hypotheses.PolyMax.ComplexDegree
