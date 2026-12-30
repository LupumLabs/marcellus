import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A common tangent calculation for sites and multiple contacts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Frame

variable {n : ℕ} {D : Frame n} {x v : V} {u e : Fin n → ℂ}

/-- The auxiliary tangent equations are divided by twice the corresponding
inverse distance. They apply to nonzero scaled inverse distances. -/
structure Tangent (D : Frame n) (x : V) (u : Fin n → ℂ) (v : V) (e : Fin n → ℂ) : Prop where
  force : (∑ i, D.mass i * u i ^ 3 * D.rate i) • v +
    ∑ i, (D.mass i * (3 * u i ^ 2 * e i)) • D.delta x i = 0
  aux : ∀ i, e i * square (D.delta x i) +
    u i * D.rate i * (D.delta x i ⬝ᵥ v) = 0

private theorem line (z w : Lift.Point n) (i : Lift.Coord n) :
    HasDerivAt (fun t : ℂ => (z + t • w) i) (w i) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (w i)).const_add (z i)

private theorem delta_line (D : Frame n) (z w : Lift.Point n) (i : Fin n) :
    HasDerivAt (fun t : ℂ => D.delta (pos (z + t • w)) i)
      (D.rate i • pos w) 0 := by
  apply hasDerivAt_pi.mpr
  intro k
  exact ((line z w (.inl k)).const_mul (D.rate i)).sub_const (D.offset i k)

private theorem square_line {f : ℂ → V} {v : V} (d : HasDerivAt f v 0) :
    HasDerivAt (fun t => square (f t)) (2 * (f 0 ⬝ᵥ v)) 0 := by
  simp only [square_eq, dotProduct, Finset.mul_sum, ← mul_assoc]
  apply HasDerivAt.fun_sum
  intro k _
  simpa using! (hasDerivAt_pi.mp d k).pow 2

private theorem force_line (D : Frame n) (z w : Lift.Point n) :
    HasDerivAt (fun t : ℂ => D.force (pos (z + t • w)) (invDist (z + t • w)))
      ((∑ i, D.mass i * invDist z i ^ 3 * D.rate i) • pos w +
        ∑ i, (D.mass i * (3 * invDist z i ^ 2 * invDist w i)) • D.delta (pos z) i) 0 := by
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  unfold force
  apply HasDerivAt.fun_sum
  intro i _
  have m := ((line z w (.inr i)).pow 3).const_mul (D.mass i)
  simpa [invDist, Function.comp_def, ← mul_smul] using!
    m.smul (delta_line D z w i)

private theorem aux_line (D : Frame n) (z w : Lift.Point n) (i : Fin n) :
    HasDerivAt (fun t : ℂ => D.system (z + t • w) (.inr i))
      (2 * invDist z i * (invDist w i * square (D.delta (pos z) i) +
        invDist z i * D.rate i * (D.delta (pos z) i ⬝ᵥ pos w))) 0 := by
  have d := (((line z w (.inr i)).pow 2).mul
    (square_line (delta_line D z w i))).sub_const (D.target i)
  simp only [zero_smul, add_zero, dotProduct_smul, smul_eq_mul] at d
  convert d using 1 <;> try rfl
  simp only [invDist, Function.comp_apply]
  norm_num
  ring

theorem tangent {z w : Lift.Point n} (nz : ∀ i, invDist z i ≠ 0)
    (hw : fderiv ℂ D.system z w = 0) :
    D.Tangent (pos z) (invDist z) (pos w) (invDist w) := by
  have l : HasDerivAt (fun t : ℂ => z + t • w) w 0 := hasDerivAt_pi.mpr (line z w)
  have d : HasDerivAt (fun t : ℂ => D.system (z + t • w)) 0 0 := by
    have a := (D.analytic (z + (0 : ℂ) • w)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 l
    simpa [Function.comp_def, hw] using a
  constructor
  · apply (force_line D z w).unique
    apply hasDerivAt_pi.mpr
    exact fun j => hasDerivAt_pi.mp d (.inl j)
  intro i
  have e := (aux_line D z w i).unique (hasDerivAt_pi.mp d (.inr i))
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero (nz i))

/-- Tangent solutions lie in the kernel even in a limiting frame.
The converse above needs nonzero inverse distances. -/
theorem Tangent.kernel {z : Lift.Point n} (t : D.Tangent (pos z) (invDist z) v e) :
    fderiv ℂ D.system z (pack v e) = 0 := by
  let w := pack v e
  have l : HasDerivAt (fun s : ℂ => z + s • w) w 0 := hasDerivAt_pi.mpr (line z w)
  have d : HasDerivAt (fun s : ℂ => D.system (z + s • w)) 0 0 := by
    apply hasDerivAt_pi.mpr
    rintro (j | i)
    · have row := force_line D z w
      rw [show pos w = v from rfl,show invDist w = e from rfl,t.force] at row
      exact hasDerivAt_pi.mp row j
    · have row := aux_line D z w i
      rw [show pos w = v from rfl,show invDist w = e from rfl,t.aux,mul_zero] at row
      exact row
  have a := (D.analytic (z + (0 : ℂ) • w)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 l
  simpa only [zero_smul, add_zero] using a.unique d

theorem simple {z : Lift.Point n} (root : D.system z = 0) (nz : ∀ i, invDist z i ≠ 0)
    (rigid : ∀ v e, D.Tangent (pos z) (invDist z) v e → v = 0 ∧ e = 0) :
    Simple D.system z := by
  refine ⟨root, fun a b h => sub_eq_zero.mp ?_⟩
  have ker : fderiv ℂ D.system z (a-b) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨l, r⟩ := rigid _ _ (tangent nz ker)
  exact point_ext l r

end Frame

end
end Max.Hypotheses.PolyMax.ComplexDegree
