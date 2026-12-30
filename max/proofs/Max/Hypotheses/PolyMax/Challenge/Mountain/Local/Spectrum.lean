import Max.Hypotheses.PolyMax.Challenge.Mountain.Local.Ascent
import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # A connecting arc of positive directions for one sign of the potential

A regular equilibrium has both signs of curvature. The sign of the middle
eigenvalue determines which of the potential and its negative has a
positive plane. Two segments in that plane connect antipodal directions.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain.Local

open Electrostatics Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def Arc (Q : Space → ℝ) : Prop :=
  ∃ (K : Set Space) (v : Space), IsCompact K ∧ IsPreconnected K ∧
    v ∈ K ∧ -v ∈ K ∧ ∀ w ∈ K, 0 < Q w

private theorem arc {Q : Space → ℝ} {u v : Space} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (form : ∀ s t : ℝ, Q (s • u + t • v) = a*s^2 + b*t^2) : Arc Q := by
  let g (s : ℝ) := s • u + (1-|s|) • v
  have cont : Continuous g := by unfold g; fun_prop
  refine ⟨g '' Icc (-1) 1,u,isCompact_Icc.image cont,
    isPreconnected_Icc.image g cont.continuousOn,
    ⟨1,by simp,by simp [g]⟩,⟨-1,by simp,by simp [g]⟩,?_⟩
  rintro _ ⟨s,_,rfl⟩
  rw [show g s = _ from rfl,form]
  by_cases h : s = 0
  · simpa [h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero h))
    (mul_nonneg hb.le (sq_nonneg _))

private theorem spectrum {D : Space →ₗ[ℝ] Space} (sym : D.IsSymmetric)
    (tr : LinearMap.trace ℝ Space D = 0) (inj : Function.Injective D) :
    (∃ v, 0 < -⟪D v,v⟫) ∧
      (Arc (fun v => -⟪D v,v⟫) ∨ Arc (fun v => ⟪D v,v⟫)) := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  let L := sym.eigenvalues dim
  let E := sym.eigenvectorBasis dim
  have eigen (i : Fin 3) : D (E i) = L i • E i := sym.apply_eigenvectorBasis dim i
  have total : L 0 + L 1 + L 2 = 0 := by
    rw [sym.trace_eq_sum_eigenvalues dim, Fin.sum_univ_three] at tr
    exact tr
  have order : Antitone L := sym.eigenvalues_antitone dim
  have lt := order (show (0 : Fin 3) ≤ 1 by decide)
  have rt := order (show (1 : Fin 3) ≤ 2 by decide)
  have mid : L 1 ≠ 0 := by
    intro zero
    apply (map_ne_zero_iff D inj).mpr (E.orthonormal.ne_zero 1)
    rw [eigen,zero,zero_smul]
  have pos : 0 < L 0 := by rcases mid.lt_or_gt with h | h <;> linarith
  have neg : L 2 < 0 := by rcases mid.lt_or_gt with h | h <;> linarith
  have form (i : Fin 3) (hi : i ≠ 1) (s t : ℝ) :
      ⟪D (s • E i + t • E 1),s • E i + t • E 1⟫ = L i*s^2 + L 1*t^2 := by
    simp only [map_add, map_smul, eigen, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, E.inner_eq_ite, if_pos, if_neg hi, if_neg hi.symm]
    ring
  refine ⟨⟨E 2,?_⟩,?_⟩
  · rw [eigen,real_inner_smul_left, E.inner_eq_ite, if_pos rfl, mul_one]
    exact neg_pos.mpr neg
  rcases mid.lt_or_gt with m | m
  · left
    refine arc (u := E 2) (v := E 1) (neg_pos.mpr neg) (neg_pos.mpr m) ?_
    intro s t
    rw [form 2 (by decide)]
    ring
  exact Or.inr (arc pos m (form 0 (by decide)))

theorem directions {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    (h : Nondegenerate p q x) :
    (∃ v, 0 < curvature (potential q p) x v) ∧
      (Arc (curvature (potential q p) x) ∨ Arc (curvature (-(potential q p)) x)) := by
  have quad : curvature (potential q p) x = fun v => -⟪fderiv ℝ (field p q) x v,v⟫ := by
    funext v
    have H := hessian_apply h.1.1 q v v
    rw [iteratedFDeriv_two_apply] at H
    exact H
  have opp : curvature (-(potential q p)) x = fun v => ⟪fderiv ℝ (field p q) x v,v⟫ := by
    funext v
    have H := hessian_apply h.1.1 q v v
    have E := iteratedFDeriv_two_apply (𝕜 := ℝ) (-(potential q p)) x ![v,v]
    rw [iteratedFDeriv_neg, Pi.neg_apply, ContinuousMultilinearMap.neg_apply, H, neg_neg] at E
    exact E.symm
  rw [quad,opp]
  exact spectrum (D := (fderiv ℝ (field p q) x).toLinearMap)
    (symmetric_fderiv_field h.1.1 q) (trace_fderiv_field h.1.1 q) h.2.1

end
end Max.Hypotheses.PolyMax.Challenge.Mountain.Local
