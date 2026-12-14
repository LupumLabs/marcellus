import Navier.Channel3.Certificate.PressureCoordinates
import Navier.Semantics.PressureBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The connected compact pressure graph and its mathematical mean-zero inverse. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.PressureGraph

open FaceTable PressureCoordinates
noncomputable section

def Positive (c : Axis3 → ℝ≥0) : Prop := ∀ direction, 0 < c direction

theorem cells_positive (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) : 0 < grid.cells.val := by
  rw [admitted.cells_exact]
  have := admitted.nx_min
  have := admitted.ny_min
  have := admitted.nz_min
  positivity

def cell0 (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) : Cells grid :=
  ⟨0, cells_positive grid admitted⟩

def Edge (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (a b : Cells grid) : Prop :=
  ∃ face : Faces grid, (tail grid admitted face = a ∧ head grid admitted face = b) ∨
    (tail grid admitted face = b ∧ head grid admitted face = a)

theorem connected (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (cell : Cells grid) :
    Relation.ReflTransGen (Edge grid admitted) (cell0 grid admitted) cell := by
  have all_points (p : Product grid) :
      Relation.ReflTransGen (Edge grid admitted) (cell0 grid admitted) (flatten grid admitted p) := by
    induction p using (measure (fun p : Product grid => p.1.val + p.2.1.val + p.2.2.val)).wf.induction with
    | h p ih =>
      by_cases hx : p.1.val = 0
      · by_cases hy : p.2.1.val = 0
        · by_cases hz : p.2.2.val = 0
          · have zero : flatten grid admitted p = cell0 grid admitted := by
              apply Fin.ext
              simp only [flatten_val, hx, hy, hz, cell0, Nat.mul_zero, Nat.add_zero]
            simpa only [zero] using (show Relation.ReflTransGen (Edge grid admitted)
              (cell0 grid admitted) (cell0 grid admitted) from .refl)
          · let previous : Fin (nz grid) := ⟨p.2.2.val - 1, by have := p.2.2.isLt; omega⟩
            let before : Product grid := (p.1, p.2.1, previous)
            have reached := ih before (by change p.1.val + p.2.1.val + (p.2.2.val - 1) < p.1.val + p.2.1.val + p.2.2.val; omega)
            have step : nextZ grid before = p := by
              apply Prod.ext
              · rfl
              apply Prod.ext
              · rfl
              apply Fin.ext
              change (finRotate (nz grid) previous).val = p.2.2.val
              rw [rotate_val]
              simp only [periodicDigit, ↓reduceIte, previous]
              split_ifs <;> have := p.2.2.isLt <;> omega
            apply reached.tail
            refine ⟨faceZ grid admitted (flatten grid admitted before), Or.inl ⟨(faceZ_axis_tail grid admitted _).2, ?_⟩⟩
            rw [faceZ_head, step]
        · let previous : Fin (ny grid - 1) := ⟨p.2.1.val - 1, by have := p.2.1.isLt; omega⟩
          let point : NormalProduct grid := (p.1, previous, p.2.2)
          let before : Product grid := (p.1, ⟨previous.val, by have := previous.isLt; omega⟩, p.2.2)
          have reached := ih before (by change p.1.val + (p.2.1.val - 1) + p.2.2.val < p.1.val + p.2.1.val + p.2.2.val; omega)
          apply reached.tail
          refine ⟨normalFace grid admitted point, Or.inl ⟨?_, ?_⟩⟩
          · exact (normal_axis_tail grid admitted point).2
          · rw [normal_head]
            apply congrArg (flatten grid admitted)
            apply Prod.ext
            · rfl
            apply Prod.ext
            · apply Fin.ext
              change p.2.1.val - 1 + 1 = p.2.1.val
              omega
            · rfl
      · let previous : Fin (nx grid) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
        let before : Product grid := (previous, p.2)
        have reached := ih before (by change (p.1.val - 1) + p.2.1.val + p.2.2.val < p.1.val + p.2.1.val + p.2.2.val; omega)
        have step : nextX grid before = p := by
          apply Prod.ext
          · apply Fin.ext
            change (finRotate (nx grid) previous).val = p.1.val
            rw [rotate_val]
            simp only [periodicDigit, ↓reduceIte, previous]
            split_ifs <;> have := p.1.isLt <;> omega
          · rfl
        apply reached.tail
        refine ⟨faceX grid admitted (flatten grid admitted before), Or.inl ⟨(faceX_axis_tail grid admitted _).2, ?_⟩⟩
        rw [faceX_head, step]
  simpa only [flatten, Equiv.apply_symm_apply] using all_points ((cellEquiv grid admitted).symm cell)

theorem gradient_kernel (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) :
    (FaceTable.model grid admitted c).gradient q = 0 ↔ ∀ cell, q cell = q (cell0 grid admitted) := by
  constructor
  · intro zero cell
    have each (face : Faces grid) : q (head grid admitted face) = q (tail grid admitted face) := by
      have at_face := congrFun zero face
      change (c (axis grid admitted face) : ℝ) * (q (head grid admitted face) - q (tail grid admitted face)) = 0 at at_face
      have coefficient : (c (axis grid admitted face) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (ne_of_gt (positive _))
      exact sub_eq_zero.mp ((mul_eq_zero.mp at_face).resolve_left coefficient)
    have path := connected grid admitted cell
    induction path with
    | refl => rfl
    | @tail before after reached edge ih =>
      obtain ⟨face, ⟨a, b⟩ | ⟨a, b⟩⟩ := edge
      · have equal : q after = q before := by simpa only [a, b] using each face
        exact equal.trans ih
      · have equal : q after = q before := by simpa only [a, b] using (each face).symm
        exact equal.trans ih
  · intro constant
    rw [show q = fun _ => q (cell0 grid admitted) from funext constant]
    exact (FaceTable.model grid admitted c).gradient_constant _

theorem laplacian_kernel_gradient (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) :
    (FaceTable.model grid admitted c).laplacian q = 0 ↔ (FaceTable.model grid admitted c).gradient q = 0 := by
  constructor
  · intro zero
    have energy := (FaceTable.model grid admitted c).laplacian_energy q
    rw [zero] at energy
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at energy
    have each := (sum_eq_zero_iff_of_nonneg (fun face (_ : face ∈ (univ : Finset (Faces grid))) =>
      sq_nonneg ((FaceTable.model grid admitted c).gradient q face))).mp energy.symm
    funext face
    exact sq_eq_zero_iff.mp (each face (mem_univ face))
  · intro zero
    funext cell
    simp [Semantics.CartesianProjection.Model.laplacian, zero, Semantics.CartesianProjection.Model.divergence]

theorem laplacian_kernel (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) :
    (FaceTable.model grid admitted c).laplacian q = 0 ↔ ∀ cell, q cell = q (cell0 grid admitted) :=
  (laplacian_kernel_gradient grid admitted c q).trans (gradient_kernel grid admitted c positive q)

def gradientMap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    (Cells grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ) where
  toFun := (FaceTable.model grid admitted c).gradient
  map_add' q r := by
    funext face
    simp only [Semantics.CartesianProjection.Model.gradient, Pi.add_apply]
    ring
  map_smul' t q := by
    funext face
    simp only [Semantics.CartesianProjection.Model.gradient, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def divergenceMap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    (Faces grid → ℝ) →ₗ[ℝ] (Cells grid → ℝ) where
  toFun := (FaceTable.model grid admitted c).divergence
  map_add' u v := by
    funext cell
    simp only [Semantics.CartesianProjection.Model.divergence, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro face _
    split_ifs <;> ring
  map_smul' t u := by
    funext cell
    simp only [Semantics.CartesianProjection.Model.divergence, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro face _
    split_ifs <;> ring

def laplacianMap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    (Cells grid → ℝ) →ₗ[ℝ] (Cells grid → ℝ) := -(divergenceMap grid admitted c).comp (gradientMap grid admitted c)

@[simp] theorem laplacianMap_apply (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) :
    laplacianMap grid admitted c q = (FaceTable.model grid admitted c).laplacian q := rfl

def totalMap (grid : ChannelLayout3) : (Cells grid → ℝ) →ₗ[ℝ] ℝ where
  toFun q := ∑ cell, q cell
  map_add' q r := sum_add_distrib
  map_smul' t q := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]

def MeanZero (grid : ChannelLayout3) : Submodule ℝ (Cells grid → ℝ) := (totalMap grid).ker

@[simp] theorem meanZero_iff (grid : ChannelLayout3) (q : Cells grid → ℝ) : q ∈ MeanZero grid ↔ ∑ cell, q cell = 0 := Iff.rfl

def SourceSolenoidal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : Prop := ∀ cell, (FaceTable.model grid admitted c).divergence u cell = 0

def S (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    Submodule ℝ (Faces grid → ℝ) := (divergenceMap grid admitted c).ker

theorem mem_S (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : u ∈ S grid admitted c ↔ SourceSolenoidal grid admitted c u := by
  change (FaceTable.model grid admitted c).divergence u = 0 ↔ _
  exact ⟨fun h cell => congrFun h cell, fun h => funext h⟩

def center (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) :
    (Cells grid → ℝ) →ₗ[ℝ] MeanZero grid where
  toFun q := ⟨Semantics.PressureBounds.centered q,
    Semantics.PressureBounds.centered_total (cells_positive grid admitted) q⟩
  map_add' q r := by
    apply Subtype.ext
    funext cell
    change Semantics.PressureBounds.centered (q + r) cell =
      Semantics.PressureBounds.centered q cell + Semantics.PressureBounds.centered r cell
    simp only [Semantics.PressureBounds.centered, Semantics.PressureBounds.mean,
      Pi.add_apply, sum_add_distrib, add_div]
    ring
  map_smul' t q := by
    apply Subtype.ext
    funext cell
    change Semantics.PressureBounds.centered (t • q) cell = t * Semantics.PressureBounds.centered q cell
    simp only [Semantics.PressureBounds.centered, Semantics.PressureBounds.mean,
      Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring

theorem center_of_meanZero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (q : MeanZero grid) : (center grid admitted q : Cells grid → ℝ) = q := by
  funext cell
  change Semantics.PressureBounds.centered q cell = (q : Cells grid → ℝ) cell
  simp only [Semantics.PressureBounds.centered, Semantics.PressureBounds.mean,
    (meanZero_iff grid q).mp q.property, zero_div, sub_zero]

theorem laplacian_meanZero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) : laplacianMap grid admitted c q ∈ MeanZero grid := by
  change ∑ cell, -(FaceTable.model grid admitted c).divergence ((FaceTable.model grid admitted c).gradient q) cell = 0
  rw [sum_neg_distrib, divergence_total, neg_zero]

def meanZeroL (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    MeanZero grid →ₗ[ℝ] MeanZero grid where
  toFun q := ⟨laplacianMap grid admitted c q, laplacian_meanZero grid admitted c q⟩
  map_add' q r := Subtype.ext ((laplacianMap grid admitted c).map_add q r)
  map_smul' t q := Subtype.ext ((laplacianMap grid admitted c).map_smul t q)

theorem meanZeroL_injective (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : Function.Injective (meanZeroL grid admitted c) := by
  intro q r same
  have equation : (FaceTable.model grid admitted c).laplacian ((q : Cells grid → ℝ) - r) = 0 := by
    change laplacianMap grid admitted c ((q : Cells grid → ℝ) - r) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val same)
  have constant := (laplacian_kernel grid admitted c positive _).mp equation
  have zero_total : ∑ cell, ((q : Cells grid → ℝ) - r) cell = 0 :=
    (meanZero_iff grid _).mp ((MeanZero grid).sub_mem q.property r.property)
  have zero_value : ((q : Cells grid → ℝ) - r) (cell0 grid admitted) = 0 := by
    have nonzero : (grid.cells.val : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (cells_positive grid admitted))
    simp only [constant, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at zero_total
    exact (mul_eq_zero.mp zero_total).resolve_left nonzero
  apply Subtype.ext
  apply sub_eq_zero.mp
  funext cell
  exact (constant cell).trans zero_value

def poissonEquiv (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : MeanZero grid ≃ₗ[ℝ] MeanZero grid :=
  LinearEquiv.ofBijective (meanZeroL grid admitted c) ⟨meanZeroL_injective grid admitted c positive,
    LinearMap.surjective_of_injective (meanZeroL_injective grid admitted c positive)⟩

def Lplus (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : (Cells grid → ℝ) →ₗ[ℝ] (Cells grid → ℝ) :=
  (MeanZero grid).subtype.comp ((poissonEquiv grid admitted c positive).symm.toLinearMap.comp (center grid admitted))

theorem Lplus_meanZero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) :
    Lplus grid admitted c positive q ∈ MeanZero grid :=
  ((poissonEquiv grid admitted c positive).symm (center grid admitted q)).property

theorem L_Lplus (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) :
    laplacianMap grid admitted c (Lplus grid admitted c positive q) = center grid admitted q := by
  exact congrArg Subtype.val ((poissonEquiv grid admitted c positive).apply_symm_apply (center grid admitted q))

theorem Lplus_L (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) :
    Lplus grid admitted c positive (laplacianMap grid admitted c q) = center grid admitted q := by
  have identity : meanZeroL grid admitted c (center grid admitted q) = center grid admitted (laplacianMap grid admitted c q) := by
    apply Subtype.ext
    rw [center_of_meanZero grid admitted ⟨laplacianMap grid admitted c q, laplacian_meanZero grid admitted c q⟩]
    change (FaceTable.model grid admitted c).laplacian (Semantics.PressureBounds.centered q) = _
    rw [Semantics.PressureBounds.laplacian_centered]
    rfl
  have inverse := (poissonEquiv grid admitted c positive).symm_apply_apply (center grid admitted q)
  rw [show poissonEquiv grid admitted c positive (center grid admitted q) =
    center grid admitted (laplacianMap grid admitted c q) from identity] at inverse
  exact congrArg Subtype.val inverse

theorem Lplus_constant (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (value : ℝ) :
    Lplus grid admitted c positive (fun _ => value) = 0 := by
  have zero : center grid admitted (fun _ => value) = 0 := by
    apply Subtype.ext
    funext cell
    change value - (∑ _ : Cells grid, value) / (grid.cells.val : ℝ) = 0
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have nonzero : (grid.cells.val : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (cells_positive grid admitted))
    field_simp
    ring
  change ((poissonEquiv grid admitted c positive).symm (center grid admitted (fun _ => value)) : Cells grid → ℝ) = 0
  rw [zero, map_zero]
  rfl

theorem range_divergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : (divergenceMap grid admitted c).range = MeanZero grid := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    exact divergence_total grid admitted c u
  · intro zero_total
    refine ⟨-gradientMap grid admitted c (Lplus grid admitted c positive q), ?_⟩
    rw [map_neg]
    change laplacianMap grid admitted c (Lplus grid admitted c positive q) = q
    rw [L_Lplus]
    exact center_of_meanZero grid admitted ⟨q, zero_total⟩

theorem meanZero_finrank (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) :
    Module.finrank ℝ (MeanZero grid) = grid.cells.val - 1 := by
  have onto : Function.Surjective (totalMap grid) := by
    intro value
    refine ⟨fun _ => value / (grid.cells.val : ℝ), ?_⟩
    change (∑ _ : Cells grid, value / (grid.cells.val : ℝ)) = value
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have nonzero : (grid.cells.val : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (cells_positive grid admitted))
    field_simp
  have rank := (totalMap grid).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at rank
  simp only [finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rank
  change 1 + Module.finrank ℝ (MeanZero grid) = grid.cells.val at rank
  omega

theorem divergence_rank (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) :
    Module.finrank ℝ (divergenceMap grid admitted c).range = grid.cells.val - 1 := by
  rw [range_divergence grid admitted c positive, meanZero_finrank grid admitted]

def constants (grid : ChannelLayout3) : ℝ →ₗ[ℝ] (Cells grid → ℝ) where
  toFun value := fun _ => value
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gradient_kernel_range_constants (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : (gradientMap grid admitted c).ker = (constants grid).range := by
  ext q
  change (FaceTable.model grid admitted c).gradient q = 0 ↔ ∃ value, constants grid value = q
  rw [gradient_kernel grid admitted c positive]
  constructor
  · intro constant
    exact ⟨q (cell0 grid admitted), (funext constant).symm⟩
  · rintro ⟨value, rfl⟩
    intro cell
    rfl

theorem gradient_kernel_finrank (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : Module.finrank ℝ (gradientMap grid admitted c).ker = 1 := by
  rw [gradient_kernel_range_constants grid admitted c positive]
  have injective : Function.Injective (constants grid) := by
    intro first second same
    exact congrFun same (cell0 grid admitted)
  rw [LinearMap.finrank_range_of_inj injective]
  simp

theorem gradient_rank (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) :
    Module.finrank ℝ (gradientMap grid admitted c).range = grid.cells.val - 1 := by
  have rank := (gradientMap grid admitted c).finrank_range_add_finrank_ker
  rw [gradient_kernel_finrank grid admitted c positive] at rank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rank
  omega

theorem laplacian_kernel_finrank (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : Module.finrank ℝ (laplacianMap grid admitted c).ker = 1 := by
  have same : (laplacianMap grid admitted c).ker = (gradientMap grid admitted c).ker := by
    ext q
    exact laplacian_kernel_gradient grid admitted c q
  rw [same, gradient_kernel_finrank grid admitted c positive]

theorem laplacian_rank (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) :
    Module.finrank ℝ (laplacianMap grid admitted c).range = grid.cells.val - 1 := by
  have rank := (laplacianMap grid admitted c).finrank_range_add_finrank_ker
  rw [laplacian_kernel_finrank grid admitted c positive] at rank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rank
  omega

theorem solenoidal_finrank (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : Module.finrank ℝ (S grid admitted c) = grid.faces.val - grid.cells.val + 1 := by
  have rank := (divergenceMap grid admitted c).finrank_range_add_finrank_ker
  rw [divergence_rank grid admitted c positive] at rank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at rank
  change grid.cells.val - 1 + Module.finrank ℝ (S grid admitted c) = grid.faces.val at rank
  have := cells_positive grid admitted
  have := admitted.faces_exact
  omega

end
end Navier.Channel3.Certificate.PressureGraph
