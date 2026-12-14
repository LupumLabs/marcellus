import Max.Hypotheses.Electrostatics.CriticalValues
import Max.Hypotheses.Electrostatics.OrdinaryProjection

/-! # Finiteness away from the exceptional locus

The normalized weights determine the position when their denominator is
nonzero. Finitely many levels suffice, and the complex projection argument
gives finitely many normalized weights at each level.

The qualitative conclusion of Enciso and Peralta-Salas, arXiv:2609.03965,
Theorem 1.1, holds in any real inner product space. No counting bound is used.
-/

namespace Max.Hypotheses.Electrostatics

open Kelvin

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x : V}

namespace Ordinary

private theorem barycenter (hx : Equilibrium p q x) (hs : ∑ i, weight p q x i ≠ 0) :
    ∑ i, (weight p q x i / ∑ j, weight p q x j) • p i = x := by
  have h := hx.2
  rw [field_eq, sub_eq_zero] at h
  simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, ← h, inv_smul_smul₀ hs]

section Coordinates

variable {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V)

private def coord (x : V) (j : κ) := inner ℝ (e j) x

omit [Fintype ι] in
private theorem coord_injective : Function.Injective (coord e) := by
  intro x y h
  exact (e.sum_repr' x).symm.trans
    ((Finset.sum_congr rfl fun j _ => congrArg (· • e j) (congrFun h j)).trans
      (e.sum_repr' y))

private theorem distance (x y : V) :
    (dist x y : ℂ) ^ 2 = gap (coord e y) 1 (fun j => coord e x j)
      (∑ j, (coord e x j : ℂ) ^ 2) := by
  have h : dist x y ^ 2 = ∑ j, (coord e x j - coord e y j) ^ 2 := by
    rw [dist_eq_norm, ← e.sum_sq_norm_inner_right]
    simp [coord, inner_sub_right, Real.norm_eq_abs]
  rw [← Complex.ofReal_pow, h, Complex.ofReal_sum, gap]
  simp only [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one, one_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem lift (hx : Equilibrium p q x) (hs : ∑ i, weight p q x i ≠ 0) :
    Solution (coord e ∘ p) q (potential p q x) (fun j => coord e x j)
      (fun i => dist x (p i)) (fun i => (weight p q x i / ∑ j, weight p q x j : ℝ))
      (fun i => (dist x (p i) : ℂ)⁻¹) := by
  have dn (i) := dist_ne_zero.mpr (hx.1 i)
  refine ⟨fun i => mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (dn i)),
    fun i => distance e x (p i), ?_, ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self hs, Complex.ofReal_one]
  · intro j
    have h := congrArg (inner ℝ (e j)) (barycenter hx hs)
    simp only [inner_sum, real_inner_smul_right] at h
    simpa [coord] using congrArg Complex.ofReal h
  · intro i l
    have h : (weight p q x i / ∑ j, weight p q x j) * dist x (p i) ^ 3 * q l =
        (weight p q x l / ∑ j, weight p q x j) * dist x (p l) ^ 3 * q i := by
      unfold weight
      field_simp [dn]
    simpa using congrArg Complex.ofReal h
  · simp [potential, div_eq_mul_inv]

end Coordinates

private theorem finite_of_basis {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    {x | Equilibrium p q x ∧ ∑ i, weight p q x i ≠ 0}.Finite := by
  by_contra inf
  obtain ⟨L, many⟩ := infinite_equilibrium_level (p := p) (q := q) (fun _ h => h.1) inf
  apply many
  apply ((finite_weights ((coord_injective e).comp hp) hq L).image
    (fun w => ∑ i, (w i).re • p i)).subset
  rintro x ⟨⟨hx, hs⟩, rfl⟩
  exact ⟨_, ⟨_, _, _, lift e hx hs⟩, barycenter hx hs⟩

end Ordinary

/-- For distinct sites and nonzero charges, all but finitely many equilibria
are exceptional. A nonempty one-sign support has no exceptional points. -/
theorem finite_nonexceptional (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    {x | Equilibrium p q x ∧ ∑ i, weight p q x i ≠ 0}.Finite := by
  let W := Submodule.span ℝ (Set.range p)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  let P (i : ι) : W := ⟨p i, Submodule.subset_span (Set.mem_range_self i)⟩
  have inj : Function.Injective P := fun _ _ h => hp (congrArg Subtype.val h)
  apply ((Ordinary.finite_of_basis (stdOrthonormalBasis ℝ W) inj hq).image W.subtype).subset
  rintro x ⟨hx, hs⟩
  have mem : x ∈ W := by
    rw [← Ordinary.barycenter hx hs]
    exact W.sum_mem fun i _ => W.smul_mem _ (P i).property
  let y : W := ⟨x, mem⟩
  refine ⟨y, ⟨⟨fun i h => hx.1 i (congrArg Subtype.val h), ?_⟩, hs⟩, rfl⟩
  apply Subtype.ext
  rw [field, Submodule.coe_sum]
  exact hx.2

end
end Max.Hypotheses.Electrostatics
