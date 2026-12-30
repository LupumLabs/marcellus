import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Direction
import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Scale
import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Compact

/-! # No escape along the degeneration to a single anchor -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}
  {r b : ℂ → ℂ} {x : V} {w : ℂ} {f : Fin n → ℂ}

private theorem Flow.cross (h : Flow p j a u z) (i : Fin n) (b r : ℂ → ℂ) :
    ∀ᶠ t in u,
      ((b t • Flow.weights j a z t) i)^2 * (r t * quad (pos (z t)) (p i))^3 *
        strengths j a t j ^ 2 =
      ((b t • Flow.weights j a z t) j)^2 * (r t * quad (pos (z t)) (p j))^3 *
        strengths j a t i ^ 2 := by
  filter_upwards [h.radial i, h.radial j] with t hi hj
  rw [← hj, ← hi, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Weak weights can survive only on the zero level of their scaled
quadratic distances. Cross multiplication also covers the case in
which the scaled anchor weight vanishes. -/
theorem EscapeLimit.level (d : EscapeLimit u z r x w) (h : Flow p j a u z)
    (hf : Tendsto (fun t => b t • Flow.weights j a z t) u (𝓝 f))
    (i : Fin n) (ne : i ≠ j) (nz : f i ≠ 0) : w - 2 * (x ⬝ᵥ embed (p i)) = 0 := by
  have t (i k : Fin n) :=
    (((tendsto_pi_nhds.mp hf i).pow 2).mul ((d.quad_limit (p i)).pow 3)).mul
      ((h.strength_limit k).pow 2)
  have e := tendsto_nhds_unique_of_eventuallyEq (t i j) (t j i) (h.cross i b r)
  simpa [ne,nz] using e

theorem EscapeLimit.absurd (d : EscapeLimit u z r x w)
    (gp : General p) (h : Flow p j a u z) : False := by
  obtain ⟨b,f,nz,hf⟩ := Escape.direction h.weights_ne
  exact Escape.impossible gp d.nz d.null nz (d.total h hf) (d.wedge h hf) (d.level h hf)

theorem Flow.position (h : Flow p j a u z) (gp : General p) :
    ∃ x : V, Tendsto (fun t => pos (z t)) u (𝓝 x) := by
  obtain ⟨r,⟨x,w⟩,d,nz,lim,hr⟩ := Escape.compactify u
    (fun t => (pos (z t),square (pos (z t))))
  have hx : Tendsto (fun t => r t • pos (z t)) u (𝓝 x) := lim.fst_nhds
  by_cases e : d = 0
  · subst d
    have bad : EscapeLimit u z r x w := by
      refine ⟨?_,hr,hx,lim.snd_nhds⟩
      contrapose! nz
      exact ⟨Prod.ext nz.1 nz.2, rfl⟩
    exact (bad.absurd gp h).elim
  exact ⟨_,Escape.rescale hx hr e⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
