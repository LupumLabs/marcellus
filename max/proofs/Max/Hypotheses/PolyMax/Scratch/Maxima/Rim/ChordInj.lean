import Max.Hypotheses.PolyMax.Offplane.Three.Line
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A map whose derivative is negative along chords is injective (claim L-chord)

`ne_of_chord`: if a map F of the plane has the derivative H along the closed chord from u₁ to u₂,
and d · H d < 0 on the open chord, d = u₂ - u₁, then F u₁ ≠ F u₂. `injOn_of_chords`: if this holds
on every chord between two points of K, inside an open set U where F has the derivative H, then F
is injective on K.

This is D1 of `reports/Rim.txt` (claim L-chord, verdict valid in `reports/RimCheck.txt`), the Lean
half of repair (b): with F = ∇ P in the chart u = (1/r_a, 1/r_b) the derivative is Hess_u P, so the
conjecture (CC) of chord concavity (claim C-CC, open) gives T1. Written by the rim prover of the
fifteenth session, round two (`ChordInj.lean` of `max.NIYItRdl`; the checker's copy in
`max.oLBHV4sy` is the same file); axioms propext, Classical.choice, Quot.sound. Moved here with a
namespace, the statements and the proofs unchanged; the `#print axioms` line is dropped.

The source's docstring:

Scratch file of the fifteenth session (not part of the library). If a map F of the plane has a
derivative H along the chord from u₁ to u₂ and the product of the chord direction d = u₂ - u₁
with H d is negative on the open chord, then F u₁ ≠ F u₂: the function t ↦ d · F (u₁ + t d) is
strictly decreasing. For the charge map F = ∇ P in the chart u = (1/r_a, 1/r_b) the derivative is
the Hessian of P, so concavity of P along the chords of K gives injectivity of F on K.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.ChordInj

open Set Max.Hypotheses.PolyMax.Offplane.Line

set_option autoImplicit false

/-- If the derivative H of F satisfies d · H d < 0 on the open chord from u₁ to u₂, where
d = u₂ - u₁, then F u₁ ≠ F u₂. -/
theorem ne_of_chord {F : ℝ × ℝ → ℝ × ℝ} {H : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ} {u₁ u₂ : ℝ × ℝ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt F (H (u₁ + t • (u₂ - u₁))) (u₁ + t • (u₂ - u₁)))
    (neg : ∀ t ∈ Ioo (0 : ℝ) 1,
      dot (u₂ - u₁) (H (u₁ + t • (u₂ - u₁)) (u₂ - u₁)) < 0) :
    F u₁ ≠ F u₂ := by
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u₁ + t • (u₂ - u₁)) (u₂ - u₁) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (u₂ - u₁)).const_add u₁
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => dot (u₂ - u₁) (F (u₁ + t • (u₂ - u₁))))
        (dot (u₂ - u₁) (H (u₁ + t • (u₂ - u₁)) (u₂ - u₁))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => F (u₁ + t • (u₂ - u₁)))
        (H (u₁ + t • (u₂ - u₁)) (u₂ - u₁)) t :=
      (hF t ht).comp_hasDerivAt t (hpath t)
    have h2 := (dotL (u₂ - u₁)).hasFDerivAt.comp_hasDerivAt t h1
    simpa only [Function.comp_def,dotL_apply] using h2
  have anti : StrictAntiOn (fun t : ℝ => dot (u₂ - u₁) (F (u₁ + t • (u₂ - u₁)))) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t (Ioo_subset_Icc_self ht)).deriv]
      exact neg t ht
  intro e
  have lt := anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp only [zero_smul,add_zero,one_smul,add_sub_cancel] at lt
  rw [e] at lt
  exact lt_irrefl _ lt

/-- Let F have derivative H on U. If for any two points of K the chord joining them lies in U
and d · H d < 0 on the open chord, d the difference of the two points, then F is injective
on K. -/
theorem injOn_of_chords {F : ℝ × ℝ → ℝ × ℝ} {H : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    {U K : Set (ℝ × ℝ)} (hF : ∀ u ∈ U, HasFDerivAt F (H u) u)
    (chord : ∀ u₁ ∈ K, ∀ u₂ ∈ K, u₁ ≠ u₂ →
      (∀ t ∈ Icc (0 : ℝ) 1, u₁ + t • (u₂ - u₁) ∈ U) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, dot (u₂ - u₁) (H (u₁ + t • (u₂ - u₁)) (u₂ - u₁)) < 0) :
    InjOn F K := by
  intro u₁ h₁ u₂ h₂ e
  by_contra ne
  obtain ⟨inU,neg⟩ := chord u₁ h₁ u₂ h₂ ne
  exact ne_of_chord (fun t ht => hF _ (inU t ht)) neg e

end Max.Hypotheses.PolyMax.Scratch.Maxima.Rim.ChordInj
