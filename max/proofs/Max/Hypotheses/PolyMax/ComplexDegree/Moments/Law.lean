import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Geometry
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Estimate
import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Full

/-! # Exact moment laws on full Coulomb fibers -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n D : ℕ} {p : Fin n → Space} {P : (Fin n → ℂ) → ℂ}
  {h : Bounded (Lift.system p) D} {a b : Fin n → ℂ}

theorem full_mem (gp : General p) (bnd : Bounded (Lift.system p) D)
    (full : Full p a) (nz : ∀ i, a i ≠ 0) : a ∈ locus bnd := ⟨full.good gp bnd,nz⟩

theorem Form.independent (u : Form P) (gp : General p) (ha : a ∈ locus h) (hb : b ∈ locus h) :
    trace h (evaluate P) a = trace h (evaluate P) b := by
  obtain ⟨_,m⟩ := gp.geometry
  exact (u.test m).independent ha hb

/-- A sign change in the summand leaves the trace on a single fiber unchanged. -/
theorem Form.reflect (u : Form P) (gp : General p) (ha : a ∈ locus h) (s : Fin n → Bool) :
    trace h (evaluate P) a =
      ∑ z ∈ h.fiber a, quotient P (Path.flip s (Lift.radii z)) := by
  obtain ⟨_,m⟩ := gp.geometry
  simpa only [evaluate,Lift.radii_sign] using (u.test m).reflect ha s

theorem Form.vanish (u : Form P) (gp : General p) (ha : a ∈ locus h) (s : Fin n → Bool)
    (odd : ∀ r : Fin n → ℂ, (∀ i, r i ≠ 0) → quotient P (Path.flip s r) = -quotient P r) :
    trace h (evaluate P) a = 0 := by
  have neg : trace h (evaluate P) a = -trace h (evaluate P) a := by
    refine (u.reflect gp ha s).trans ?_
    rw [trace,← sum_neg_distrib]
    exact sum_congr rfl fun z hz => odd _ (Lift.nonzero ((h.mem).mp hz).root)
  have eq : 2 * trace h (evaluate P) a = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr neg
  exact (mul_eq_zero.mp eq).resolve_left two_ne_zero

/-- The sum on the right averages the *summand* over formal sign choices.
The flipped points need not themselves belong to the chosen fiber. -/
theorem Form.average (u : Form P) (gp : General p) (ha : a ∈ locus h) :
    2^n * trace h (evaluate P) a =
      ∑ z ∈ h.fiber a, ∑ s : Fin n → Bool, quotient P (Path.flip s (Lift.radii z)) := by
  rw [sum_comm]
  simp_rw [← u.reflect gp ha]
  simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
