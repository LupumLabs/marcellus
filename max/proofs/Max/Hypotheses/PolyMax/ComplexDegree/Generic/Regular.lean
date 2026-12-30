import Max.Hypotheses.PolyMax.ComplexDegree.Exact
import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Projection

/-! # Eventual regularity of every root along a degeneration -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}

theorem Flow.regular (h : Flow p j a u z) (gp : General p) :
    ∀ᶠ t in u, Simple (Lift.system p (strengths j a t)) (z t) := by
  obtain ⟨S,list⟩ := Seed.catalog gp j
  obtain ⟨s,mem,lim⟩ := list.covers gp a u h.near z h.root
  have good := list.valid s mem
  have reg := good.simple.regular
  rw [← s.chart.frame_zero p j a] at reg
  have pen := s.chart.pencil p j a
  have op := pen.open_regular (t := 0) (x := s.point) reg
  filter_upwards [(h.zero.prodMk_nhds lim).eventually op,h.nonzero,h.root] with t ht ne root
  have sol : Simple (s.chart.frame p j a t).system ((s.chart.scale p t).encode (z t)) :=
    ⟨Chart.encoded_root good.weak ne root,ht⟩
  simpa only [(s.chart.regular p ne).decode_encode] using Chart.simple good.weak ne sol

/-- Every root is simple for all but finitely many parameters,
including when the terminal strengths have singular roots. -/
theorem pencil_regular (gp : General p) (j : Fin n) (a : Fin n → ℂ) :
    ∀ᶠ t in cofinite, ∀ w, Lift.system p (strengths j a t) w = 0 →
      Simple (Lift.system p (strengths j a t)) w := by
  let F := Lift.system p ∘ strengths j a
  let bad : Set ℂ := {t | ∃ w, F t w = 0 ∧ ¬ Simple (F t) w}
  have finite : bad.Finite := by
    by_contra inf
    have all := singular_cofinite (F := F) (pencil_strengths p j a) inf
    have pick (t : ℂ) : ∃ w, t ∈ bad → F t w = 0 ∧ ¬ Simple (F t) w := by
      by_cases e : t ∈ bad
      · obtain ⟨w,hw⟩ := e
        exact ⟨w,fun _ => hw⟩
      exact ⟨0,fun h => (e h).elim⟩
    choose z hz using pick
    let u := Ultrafilter.of (𝓝[≠] (0 : ℂ))
    have near : (u : Filter ℂ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
    have sol := (all.filter_mono (near.trans (nhdsNE_le_cofinite _))).mono fun t ht => hz t ht
    have h : Flow p j a u z := ⟨near,sol.mono fun _ e => e.1⟩
    obtain ⟨_,⟨_,notreg⟩,reg⟩ := (sol.and (h.regular gp)).exists
    exact notreg reg
  filter_upwards [finite.compl_mem_cofinite] with t ht w hw
  exact by_contra fun ne => ht ⟨w,hw,ne⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
