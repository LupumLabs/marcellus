import Max.Whitney.WhitneyFiniteReturnPhysical
import Max.Whitney.WhitneyReturnFanSpectrum
import Max.Whitney.WhitneyReturnRunCover

/-! # Typed real transfers for the square Whitney fans

Each visit uses the five active fields of its own fan. The transfers solve the
target normal equations, including both orientations of the direct peripheral
passage, and act by the physical Whitney projections on active combinations.
-/

namespace Max.WhitneyReturnFanTransfer

open Matrix
open FanConstantOne (block)
open FanConstantOneData (middleGram)
open PlanarL2 (Plane)
open WhitneyFanGeometry (activeField activeField_orthogonal block_31_inner box commonSpace tables)
open WhitneyFiniteReturnControls (Gram A10 A01 A30 A03 transfer_rows)
open WhitneyFiniteReturnPhysical (benchmark_tables fanProjection fanProjection_eq_mesh)
open WhitneyReturnRuns (Visit Peripheral LinearTransfer)
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Visits name the center fan and the two peripheral fans of the benchmark. -/
def label : Visit → Fin 4
  | .center => 0
  | .outer .one => 1
  | .outer .three => 3

/-- The coefficients of the five active fields at a visit. -/
abbrev Coord (_ : Visit) := Fin 5 → ℝ

noncomputable section

/-- Assemble the real active coordinates in the Whitney field space of the square fan. -/
def state (v : Visit) : Coord v →ₗ[ℝ] Plane box :=
  Fintype.linearCombination ℝ (activeField (label v))

theorem state_apply (v : Visit) (x : Coord v) :
    state v x = ∑ k, x k • activeField (label v) k := rfl

theorem state_range (v : Visit) :
    LinearMap.range (state v) = Submodule.span ℝ (Set.range (activeField (label v))) :=
  Fintype.range_linearCombination ℝ _

private theorem transpose_block (i j : Fin 4) :
    (block middleGram i j)ᵀ = block middleGram j i := by
  ext k l
  exact congrFun (congrFun FanConstantOne.middle_symm _) _

/-- The geometric Gram entry at any pair of visits, including both direct bridge directions. -/
theorem fields_inner (target source : Visit) (k l : Fin 5) :
    ⟪activeField (label target) k, activeField (label source) l⟫_ℝ =
      block middleGram (label target) (label source) k l := by
  cases target <;> cases source
  · exact tables.gram _ k l
  · rename_i p
    cases p <;> exact FanConstantOne.inner_adjacent tables FanConstantOne.middle_symm (by decide) k l
  · rename_i p
    cases p <;> exact FanConstantOne.inner_adjacent tables FanConstantOne.middle_symm (by decide) k l
  · rename_i p q
    cases p <;> cases q
    · exact tables.gram _ k l
    · rw [real_inner_comm, ← transpose_block]
      exact block_31_inner l k
    · exact block_31_inner k l
    · exact tables.gram _ k l

/-- Pull the physical inner product back to the source and target active coordinates. -/
theorem state_gram (target source : Visit) (x : Coord target) (y : Coord source) :
    ⟪state target x, state source y⟫_ℝ =
      x ⬝ᵥ ((Rat.castHom ℝ).mapMatrix (block middleGram (label target) (label source)) *ᵥ y) :=
  FanBridgeGain.inner_combR (fields_inner target source) x y

private def reverseDirect : Gram := FanBridgeGain.ofL (FanBridgeGain.transferL 3 1)

private theorem reverse_direct_normal :
    block middleGram 1 1 * reverseDirect = block middleGram 1 3 := by
  decide +kernel

/-- Rational matrices of the transfers, indexed by target and then source. -/
def transferMatrix : Visit → Visit → Gram
  | .center, .outer .one => A01
  | .center, .outer .three => A03
  | .outer .one, .center => A10
  | .outer .three, .center => A30
  | .outer .one, .outer .three => reverseDirect
  | .outer .three, .outer .one => FanBridgeGain.directN
  | _, _ => 1

/-- Every rational transfer solves the normal equations of its target fan. -/
theorem transfer_normal (target source : Visit) :
    block middleGram (label target) (label target) * transferMatrix target source =
      block middleGram (label target) (label source) := by
  obtain ⟨gram0, gram1, gram3, cross10, cross30, _⟩ := benchmark_tables
  obtain ⟨rows10, rows01, rows30, rows03⟩ := transfer_rows
  cases target <;> cases source
  · exact Matrix.mul_one _
  · rename_i p
    cases p
    · simpa only [label, transferMatrix, gram0, cross10, transpose_block] using rows01
    · simpa only [label, transferMatrix, gram0, cross30, transpose_block] using rows03
  · rename_i p
    cases p
    · simpa only [label, transferMatrix, gram1, cross10] using rows10
    · simpa only [label, transferMatrix, gram3, cross30] using rows30
  · rename_i p q
    cases p <;> cases q
    · exact Matrix.mul_one _
    · exact reverse_direct_normal
    · exact FanBridgeGain.direct_normal
    · exact Matrix.mul_one _

/-- The physical transfers as linear maps on the indexed real coordinate spaces. -/
def transfer : LinearTransfer Coord := fun target source =>
  Matrix.toLinAlgEquiv' ((Rat.castHom ℝ).mapMatrix (transferMatrix target source))

theorem transfer_self (v : Visit) : transfer v v = LinearMap.id := by
  have same : transferMatrix v v = 1 := by
    cases v with
    | center => rfl
    | outer p => cases p <;> rfl
  simp only [transfer, same, map_one, Module.End.one_eq_id]

/-- Projecting a real active field from the source fan gives the target field of its transfer. -/
theorem transfer_on_fields (target source : Visit) (x : Coord source) :
    fanProjection (label target) (state source x) =
      state target (transfer target source x) := by
  rw [fanProjection_eq_mesh]
  exact FanBridgeGain.mesh_combR commonSpace activeField_orthogonal
    (fields_inner target target) (fields_inner target source) (transfer_normal target source) x

/-- The typed round trip through the center is the operator with the checked peripheral spectrum. -/
theorem excursion_eq (p : Peripheral) :
    transfer.excursion p = Matrix.toLinAlgEquiv' (WhitneyReturnFanSpectrum.T p) := by
  cases p with
  | one =>
    rw [WhitneyReturnFanSpectrum.T_one, map_mul, Module.End.mul_eq_comp]
    rfl
  | three =>
    rw [WhitneyReturnFanSpectrum.T_three, map_mul, Module.End.mul_eq_comp]
    rfl

end

end Max.WhitneyReturnFanTransfer
