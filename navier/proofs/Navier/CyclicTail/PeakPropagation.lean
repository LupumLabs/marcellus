import Navier.Analysis.PolynomialTransport
import Navier.CyclicTail.PeakCenter

/-!
# A posteriori bounds for the two passes of a Gram action

Use the sign convention G′ = -B G of the center replay. A pass may
start at a rounded input. Both this discrepancy and the polynomial
defects are charged in the full lattice norm.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation

open ContinuousLinearMap Navier.Analysis MeasuredOrbit

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

def B : Op := -weightedGenerator

/-- The zero sentinel forces the last residual to include B applied to
the highest coefficient, even for degree zero. -/
structure Path where
  degree : ℕ
  coeff : ℕ → Lattice
  stop : coeff (degree + 1) = 0

namespace Path

variable (p : Path)

def endpoint : Lattice :=
  ∑ j ∈ Finset.range (p.degree + 1), center ^ j • p.coeff j

def defect (A : Op) (j : ℕ) : Lattice :=
  ((j : ℝ) + 1) • p.coeff (j + 1) + A (p.coeff j)

def error (A : Op) (x : Lattice) : ℝ :=
  1.026 * (‖x - p.coeff 0‖ + ∑ j ∈ Finset.range (p.degree + 1),
    center ^ (j + 1) * (‖p.defect A j‖ / (j + 1 : ℝ)))

private theorem bound {G : ℝ → Op} {A : Op}
    (d : ∀ t, HasDerivAt G (-(G t * A)) t) (zero : G 0 = 1)
    (cap : ∀ t ∈ Set.Icc 0 center, ‖G t‖ ≤ 1.026) (x : Lattice) :
    ‖G center x - p.endpoint‖ ≤ p.error A x := by
  let Q (t : ℝ) := G (center - t)
  have ht : 0 ≤ center := by norm_num [center]
  have diff (t : ℝ) : HasDerivAt Q (Q t * A) t := by
    refine ((d _).scomp t ((hasDerivAt_id' t).const_sub center)).congr_deriv ?_
    simp [Q]
  have grow (t) (h : t ∈ Set.Icc 0 center) : ‖Q t‖ ≤ 1.026 :=
    cap _ ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have h := PolynomialTransport.polynomial ht diff grow (r := fun j => ‖p.defect A j‖)
    p.stop (fun _ _ => le_rfl)
  simp only [Q, sub_self, zero, one_apply_eq_self, sub_zero] at h
  rw [error, mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G center (p.coeff 0)) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact (G center).le_of_opNorm_le (cap _ ⟨ht, le_rfl⟩) _
  · rw [norm_sub_rev]
    exact h

private theorem local_norm (t : ℝ) (h : t ∈ Set.Icc 0 center) : ‖weightedFlow t‖ ≤ 1.026 :=
  weightedFlow_local_norm h.1 (h.2.trans (by norm_num [center]))

theorem forward_error (x : Lattice) :
    ‖weightedFlow center x - p.endpoint‖ ≤ p.error B x := by
  apply p.bound _ _ local_norm
  · intro t
    simpa only [B, mul_neg, neg_neg] using weightedFlow_deriv_right t
  · simp [weightedFlow]

theorem adjoint_error (x : Lattice) :
    ‖adjoint (weightedFlow center) x - p.endpoint‖ ≤ p.error (adjoint B) x := by
  apply p.bound (G := fun t => star (weightedFlow t))
  · intro t
    simpa only [B, star_mul, map_neg, mul_neg, neg_neg, ContinuousLinearMap.star_eq_adjoint]
      using (weightedFlow_deriv t).star
  · simp [weightedFlow]
  · intro t h
    rw [norm_star]
    exact local_norm t h

end Path

structure GramPass where
  forward : Path
  backward : Path

namespace GramPass

variable (p : GramPass)

def value : Lattice := p.backward.endpoint

def error (x : Lattice) : ℝ :=
  1.026 * p.forward.error B x + p.backward.error (adjoint B) p.forward.endpoint

theorem bound (x : Lattice) : ‖flowGram center x - p.value‖ ≤ p.error x := by
  let G := weightedFlow center
  have cap : ‖adjoint G‖ ≤ 1.026 := by
    rw [adjoint.norm_map]
    exact Path.local_norm _ ⟨by norm_num [center], le_rfl⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (adjoint G p.forward.endpoint) _).trans
    (add_le_add ?_ (p.backward.adjoint_error _))
  change ‖adjoint G (G x) - adjoint G p.forward.endpoint‖ ≤ _
  rw [← map_sub]
  exact ((adjoint G).le_of_opNorm_le cap _).trans
    (mul_le_mul_of_nonneg_left (p.forward.forward_error _) (by norm_num))

end GramPass

end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Path.forward_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Path.forward_error

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Path.adjoint_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Path.adjoint_error

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.GramPass.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.GramPass.bound
