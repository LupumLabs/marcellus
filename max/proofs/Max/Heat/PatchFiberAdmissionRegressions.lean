import Max.Heat.PatchFiberAdmission
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coupled restrictions with positive graph mass, and a separate three-patch
obstruction invisible on every pair of private coordinates. -/

namespace Max.PatchFiberAdmissionRegressions

open Matrix Max.PatchFiberAdmission

set_option autoImplicit false

noncomputable section

namespace GroundedStar

/-- Orient the three edges from their grounded leaves towards the free hub.
The two bags use edges `(0,1)` and `(1,2)`; edge 1 is the common scalar trace. -/
abbrev Vertex := Option (Fin 3)

def graph := SimpleGraph.starGraph (none : Vertex)
def gradient : Matrix (Fin 3) (Fin 1) ℝ := fun _ _ => 1
noncomputable def mass : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 1]

/-- Every grounded graph gradient is the displayed column times the hub potential. -/
theorem tree_mass_and_gradient :
    graph.IsTree ∧ (∀ i : Fin 3, graph.Adj (some i) none) ∧ mass.PosDef ∧
    ∀ p : Vertex → ℝ, (∀ i, p (some i) = 0) →
      (fun i => p none - p (some i)) = gradient *ᵥ ![p none] := by
  refine ⟨SimpleGraph.isTree_starGraph _, fun _ => SimpleGraph.starGraph_center_adj' (by simp),
    Matrix.PosDef.diagonal (fun i => ?_), ?_⟩
  · fin_cases i <;> norm_num
  · intro p grounded
    funext i
    simp [gradient, Matrix.mulVec, dotProduct, grounded]

/-- Mass orthogonality on the full graph edge space in edge order `(x,z,y)`. -/
def admitted (z x y : ℝ) : Prop := (gradientᵀ * mass) *ᵥ ![x, z, y] = 0

theorem admitted_iff (z x y : ℝ) : admitted z x y ↔ x + 2 * z + y = 0 := by
  have row : (gradientᵀ * mass) *ᵥ ![x, z, y] = ![x + 2 * z + y] := by
    rw [← mulVec_mulVec]
    funext i
    fin_cases i
    simp [gradient, mass, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change (gradientᵀ * mass) *ᵥ ![x, z, y] = 0 ↔ _
  rw [row]
  exact ⟨fun h => congrFun h 0, fun h => by ext i; fin_cases i; exact h⟩

/-- At every trace each patch separately attains every real private value.
The complete complement misses a pair of those values at every trace. -/
theorem separate_projections_surjective_but_no_gluing (z : ℝ) :
    Function.Surjective (fun p : Fiber (admitted z) => p.val.1) ∧
    Function.Surjective (fun p : Fiber (admitted z) => p.val.2) ∧
    ¬ Function.Surjective (jointRestriction (admitted z)) := by
  refine ⟨fun x => ⟨⟨(x, -(x + 2 * z)), (admitted_iff ..).mpr (by ring)⟩, rfl⟩,
    fun y => ⟨⟨(-(2 * z + y), y), (admitted_iff ..).mpr (by ring)⟩, rfl⟩, ?_⟩
  intro onto
  have cross := (jointRestriction_surjective_iff_cross _).mp onto
  have h := cross (1 - 2 * z) (-1) (-(2 * z)) 0
    ((admitted_iff ..).mpr (by ring)) ((admitted_iff ..).mpr (by ring))
  linarith only [(admitted_iff ..).mp h]

def leftSextic (x _z : ℝ) : ℝ := -(x ^ 6)
def rightSextic (y z : ℝ) : ℝ := 2 * (y + 2 * z) ^ 6 + z ^ 6

theorem local_sextics_homogeneous :
    Max.SixthMomentSeparator.HomogeneousSixth leftSextic ∧
    Max.SixthMomentSeparator.HomogeneousSixth rightSextic := by
  constructor <;> intro a x z <;> simp only [leftSextic, rightSextic, smul_eq_mul] <;> ring

theorem joint_sextic_value {x z y : ℝ} (h : admitted z x y) :
    leftSextic x z + rightSextic y z = x ^ 6 + z ^ 6 := by
  have row := (admitted_iff ..).mp h
  have hy : y + 2 * z = -x := by linarith only [row]
  simp [leftSextic, rightSextic, hy]
  ring

/-- The additive polynomial is strictly positive on all nonzero admitted
states, yet even an arbitrary function of the shared trace cannot transfer it. -/
theorem strict_joint_sextic_without_transfer :
    (∀ x z y, admitted z x y → (x, z, y) ≠ (0, 0, 0) →
      0 < leftSextic x z + rightSextic y z) ∧
    ¬ ∃ h : ℝ → ℝ,
      (∀ z (x : LeftImage (admitted z)), 0 ≤ leftSextic x.val z + h z) ∧
      (∀ z (y : RightImage (admitted z)), 0 ≤ rightSextic y.val z - h z) := by
  constructor
  · intro x z y h nonzero
    rw [joint_sextic_value h]
    have even : Even (6 : ℕ) := by decide
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        intro hz
        have hy : y = 0 := by simpa [hx, hz] using (admitted_iff ..).mp h
        exact nonzero (by simp [hx, hz, hy])
      exact add_pos_of_nonneg_of_pos (even.pow_nonneg x) (even.pow_pos hz)
    · exact add_pos_of_pos_of_nonneg (even.pow_pos hx) (even.pow_nonneg z)
  · rintro ⟨h, hl, hr⟩
    have a := hl 0 ⟨1, -1, (admitted_iff ..).mpr (by norm_num)⟩
    have b := hr 0 ⟨0, 0, (admitted_iff ..).mpr (by norm_num)⟩
    norm_num [leftSextic, rightSextic] at a b
    linarith only [a, b]

end GroundedStar

namespace ThreePrivate

/-- Three private coordinates on one fixed trace, subject to a single global row. -/
abbrev Plane := {p : ℝ × ℝ × ℝ // p.1 + p.2.1 + p.2.2 = 0}

/-- All three pairwise tests pass, including the two adjacent pairs of a path.
The joint restriction still misses the triple `(1,0,0)`. -/
theorem pairwise_surjective_but_joint_missing :
    Function.Surjective (fun p : Plane => (p.val.1, p.val.2.1)) ∧
    Function.Surjective (fun p : Plane => (p.val.1, p.val.2.2)) ∧
    Function.Surjective (fun p : Plane => (p.val.2.1, p.val.2.2)) ∧
    ¬ Function.Surjective (fun p : Plane => p.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    exact ⟨⟨(x, y, -(x + y)), by dsimp; ring⟩, rfl⟩
  · rintro ⟨x, w⟩
    exact ⟨⟨(x, -(x + w), w), by dsimp; ring⟩, rfl⟩
  · rintro ⟨y, w⟩
    exact ⟨⟨(-(y + w), y, w), by dsimp; ring⟩, rfl⟩
  · intro onto
    obtain ⟨p, h⟩ := onto (1, 0, 0)
    have row := p.property
    change p.val = (1, 0, 0) at h
    norm_num [h] at row

/-- The three private row images are the two coordinate axes and the diagonal. -/
def axisRows : Fin 3 → ℚ →ₗ[ℚ] ℚ × ℚ :=
  ![LinearMap.inl ℚ ℚ ℚ, LinearMap.inr ℚ ℚ ℚ, LinearMap.id.prod LinearMap.id]

/-- Pairwise disjoint row images do not imply the finite-family criterion.
The three nonzero contributions at private values `(1,1,-1)` cancel jointly. -/
theorem pairwise_disjoint_ranges_but_no_gluing :
    Pairwise (fun i j => Disjoint (LinearMap.range (axisRows i)) (LinearMap.range (axisRows j))) ∧
    ¬ Function.Surjective (familyRestriction (X := fun _ => ℚ) axisRows 0) := by
  constructor
  · intro i j hij
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨u, rfl⟩ ⟨v, h⟩
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> simp_all [axisRows, Prod.ext_iff]
  · intro onto
    let anchor : FamilyFiber (X := fun _ => ℚ) axisRows 0 := ⟨fun _ => 0, by simp⟩
    have separate := (familyRestriction_surjective_iff _ _ anchor).mp onto
    have cancel : (∑ i, axisRows i (![1, 1, -1] i)) = 0 := by
      rw [Fin.sum_univ_three]
      exact Prod.ext (by change (1 : ℚ) + 0 + -1 = 0; norm_num)
        (by change (0 : ℚ) + 1 + -1 = 0; norm_num)
    have h := congrArg Prod.fst (separate ![1, 1, -1] cancel 0)
    norm_num [axisRows] at h

end ThreePrivate

end

end Max.PatchFiberAdmissionRegressions

/-- info: 'Max.PatchFiberAdmissionRegressions.GroundedStar.strict_joint_sextic_without_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchFiberAdmissionRegressions.GroundedStar.strict_joint_sextic_without_transfer
