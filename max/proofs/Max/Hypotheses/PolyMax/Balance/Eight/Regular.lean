import Max.Hypotheses.PolyMax.Balance.Eight
import Max.Hypotheses.PolyMax.Balance.Four
import Max.Hypotheses.PolyMax.Realization.Lattice
import Max.Hypotheses.PolyMax.WeightGeneric.Retention

/-! # Global regularity at the five-site maximum

Keep the planar sites, the signs and the eight off-plane roots under
small rational strength perturbations. Clearing denominators gives
integer inputs for the globally regular version of the problem.
-/

namespace Max.Hypotheses.PolyMax.Balance.Eight

open Electrostatics Set Filter Topology Realization

set_option autoImplicit false
noncomputable section

theorem noncollinear : ¬ Collinear ℝ (range positions) := by
  obtain ⟨x,_,reg,_⟩ := exhaustive
  have h := (reg 0).1
  exact noncollinear_of_isolated injective (q := strengths) ⟨h.1,h.isolated.mono
    fun _ u eq => u eq.2⟩ (off_span (reg 0).2)

theorem nearby :
    ∃ᶠ r in 𝓝 strengths, (∃ w : Fin 5 → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, 0 < r i * strengths i) ∧ (∀ i, r i ≠ 0) ∧ (∑ i, r i) ≠ 0 ∧
      {x | Equilibrium positions r x}.Finite ∧
      (∀ x, Equilibrium positions r x → Nondegenerate positions r x) ∧
      ∃ y : Fin 8 → Space, Function.Injective y ∧
        ∀ j, Nondegenerate positions r (y j) ∧ y j ∉ affineSpan ℝ (range positions) := by
  obtain ⟨x,inj,reg,_⟩ := exhaustive
  have op := (affineSpan ℝ (range positions)).closed_of_finiteDimensional.isOpen_compl
  exact frequently_regular_signed_in noncollinear injective charged inj (fun j => (reg j).1)
    (U := (affineSpan ℝ (range positions) : Set Space)ᶜ)
    (fun j => op.mem_nhds (off_span (reg j).2))

theorem certified :
    ∃ C : Certificate 5 8, C.Valid ∧
      let a := latticeSite ∘ C.sites
      let r := fun i => (C.charges i : ℝ)
      (∀ i, 0 < r i * strengths i) ∧ (∑ i, r i) ≠ 0 ∧
      (∀ x, Equilibrium a r x → Nondegenerate a r x) ∧
      ∃ y : Fin 8 → Space, Function.Injective y ∧
        ∀ j, Nondegenerate a r (y j) ∧ y j ∉ affineSpan ℝ (range a) := by
  obtain ⟨q,rat,sign,nz,mass,_,reg,y,inj,hy⟩ := nearby.exists
  obtain ⟨C,a,b,pass,ha,hb,ps,qs⟩ := lattice_certificate injective nz
    ⟨sites,fun _ _ => rfl⟩ rat inj (fun j => (hy j).1)
  have ua : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have ub : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨C,pass,?_⟩
  dsimp only
  rw [ps,qs]
  refine ⟨fun i => ?_,dilate_mass ub.ne' mass,dilate_regular ua ub.ne' reg,
    (a : ℝ) • y,(smul_right_injective Space ua.ne').comp inj,
    fun j => ⟨regular_dilate (hy j).1 ua ub.ne',?_⟩⟩
  · rw [show (C.charges i : ℝ) = (b : ℝ) * q i from congrFun qs i,mul_assoc]
    exact mul_pos ub (sign i)
  let f := ((a : ℝ) • (LinearMap.id : Space →ₗ[ℝ] Space)).toAffineMap
  have map : affineSpan ℝ (range ((a : ℝ) • positions)) =
      (affineSpan ℝ (range positions)).map f := by
    rw [AffineSubspace.map_span,← Set.range_comp]
    rfl
  rw [map]
  exact fun mem => (hy j).2 ((AffineSubspace.mem_map_iff_mem_of_injective
    (f := f) (smul_right_injective Space ua.ne')).mp mem)

end
end Max.Hypotheses.PolyMax.Balance.Eight
