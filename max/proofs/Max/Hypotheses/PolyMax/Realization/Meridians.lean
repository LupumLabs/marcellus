import Max.Hypotheses.PolyMax.Realization.Meridians.Nodes

/-! # A positive spherical rule with two densely sampled meridians

Use just over `D` equally spaced longitudes. The four coordinate
longitudes each have `D+1` nodes and the others have `D/2+1`.
Grouping by quarter turns makes the quadrature independent of this
choice for every test of degree at most `D`.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace Meridians

variable {D : ℕ}

/-- The height-dependent part of a complex monomial. -/
private def profile (a b c : ℕ) (k : Fin (groups D)) : ℂ :=
  ∑ i, ((rule k).w i : ℂ) * ((rule k).t i : ℂ)^a *
    (radius ((rule k).t i) : ℂ)^(b+c)

private theorem common {a b c : ℕ} (deg : a+b+c ≤ D) (j : ℕ)
    (h : b+c = 2*j) (k : Fin (groups D)) :
    profile a b c k = ↑(moment a j) := by
  have dj : (radial a j).natDegree ≤ D := (radial_degree _ _).trans (by omega)
  rw [profile, moment, ← (rule k).integrate _ dj, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h, pow_mul, ← Complex.ofReal_pow (radius ((rule k).t i)) 2, radius_sq ((rule k).inside i)]
  simp [radial, mul_assoc]

private theorem mode_at (a b c : ℕ) (z : ℂ) (t : ℝ) :
    mode a b c (place z t) = (t : ℂ)^a * (radius t : ℂ)^(b+c) * phase z b c := by
  simp only [mode, place_height, place_transverse, map_mul, Complex.conj_ofReal,
    phase, mul_pow, pow_add]
  ring

theorem mode_exact (a b c : ℕ) (deg : a+b+c ≤ D) :
    ∑ i : Node D, (weight i : ℂ) * mode a b c (point i) = mean (mode a b c) := by
  have nz : (count D : ℂ) ≠ 0 := by
    exact_mod_cast ((Nat.zero_le D).trans_lt (count_gt D)).ne'
  apply mul_left_cancel₀ nz
  rw [← angular deg (profile a b c) (common deg), Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [profile, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [weight, point, mode_at, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

end Meridians

open Meridians

/-- A positive degree-`D` area rule with `D²/2 + O(D)` nodes and at least
`2D+1` nodes in each of the two coordinate meridians through the height axis. -/
theorem meridians (D : ℕ) :
    ∃ (p : Fin (gridSize D) → Space) (w : Fin (gridSize D) → ℝ),
      Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧ (∀ i, 0 < w i) ∧ Area p w D ∧
      (∀ a : Fin 3, a ≠ 1 → 2*D+1 ≤ Fintype.card {i // p i a = 0}) := by
  let e : Node D ≃ Fin (gridSize D) := Fintype.equivFinOfCardEq (card_node D)
  refine ⟨Meridians.point ∘ e.symm, weight ∘ e.symm, (point_injective D).comp e.symm.injective,
    fun i => point_unit _, fun i => weight_pos _, ?_, ?_⟩
  · intro f hf
    exact (e.symm.sum_comp (fun i => weight i * f (Meridians.point i))).trans
      (exact_of_modes mode_exact f hf)
  · intro a ha
    let g : {i : Node D // Meridians.point i a = 0} →
        {i : Fin (gridSize D) // (Meridians.point ∘ e.symm) i a = 0} :=
      fun i => ⟨e i.val, by simpa using i.property⟩
    exact (many_special D a ha).trans (Fintype.card_le_of_injective g
      fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

end
end Max.Hypotheses.PolyMax.Realization
