import Max.Hypotheses.PolyMax.MarkedSite.Components.Tight.Lines

/-! # Incidence tests for infinite remainders

Remove all the lines and circles counted by `finite_curves`. At any
level with infinitely many remaining equilibria the eligible sections
must satisfy `Obstruction`. Keep only the sections on which every
equal-total integer certificate is tight. Those sections must admit a
fractional exact cover. Through each label there must be at least two
different tight sections and at most one other label common to all of
them. Inclusion of incidence columns already implies equality.

At nonzero level use infinity as one extra label. In `two_lines`
the two distinct lines must pass a charge test only when they carry
exactly three sites. Longer lines retain geometry and maximality,
with their full balance available in `obstruction_maximal`. In
`two_triples` a no-four-collinear assumption gives explicit cubic
tests at one common level involving only triples of original charges.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Electrostatics.Kelvin Set

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → Space} {q : ι → ℝ}

/-- The critical values are finite in number, so an infinite remainder
forces the incidence test on the original array or on an augmentation
by infinity at some nonzero level. -/
theorem obstruction (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : (remainder p q).Infinite) :
    Obstruction (ChargedRound p q) ∨ ∃ L ≠ 0, Obstruction (MaximalSection p q L) := by
  have many : ∃ L, (residual p q L).Infinite := by
    by_contra! fin
    apply inf
    apply Set.Finite.of_finite_fibers (potential p q)
      ((finite_critical_values p q).subset (image_mono sdiff_subset))
    exact fun L _ => fin L
  obtain ⟨L,hL⟩ := many
  by_cases zero : L = 0
  · subst L
    exact .inl (obstruction_zero hp hq hL)
  exact .inr ⟨L,zero,obstruction_maximal hp hq zero hL⟩

/-- A sufficient test for finiteness outside the counted curves.
On the nonzero levels it suffices to preclude two different line
supports at one common level. -/
theorem finite_of_tests (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (zero : ¬Obstruction (ChargedRound p q))
    (lines : ∀ L ≠ 0, ∀ A B, CandidateLine p q L A → CandidateLine p q L B → A = B) :
    (remainder p q).Finite := by
  by_contra inf
  obtain ⟨L,ne,h⟩ := (obstruction hp hq inf).resolve_left zero
  obtain ⟨A,B,a,b,diff⟩ := h.lines
  exact diff (by rw [lines L ne A B a b,union_self]; exact b.line)

end Max.Hypotheses.PolyMax.MarkedSite.Components
