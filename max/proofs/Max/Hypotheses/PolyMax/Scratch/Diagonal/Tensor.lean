import Max.Hypotheses.PolyMax.Scratch.Diagonal.Projector

/-! # Three independent cuts of a real tensor

The three operators transform separate indices and commute. Orthogonal
projection along one index splits the squared error additively. These
identities apply to any real array on a finite set, without choosing an
order on the labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Tensor

open Finset Projector

set_option autoImplicit false
noncomputable section

abbrev Cube (I : Type*) := I → I → I → ℝ
abbrev Operator (I : Type*) := Cube I →ₗ[ℝ] Cube I

variable {I : Type*}

def rotate : Operator I where
  toFun T i j k := T j k i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def third (P : Transform I) : Operator I where
  toFun T i j := P (T i j)
  map_add' T U := by
    funext i j
    exact map_add P (T i j) (U i j)
  map_smul' c T := by
    funext i j
    exact map_smul P c (T i j)

def first (P : Transform I) : Operator I :=
  rotate.comp ((third P).comp (rotate.comp rotate))

def second (P : Transform I) : Operator I :=
  (rotate.comp rotate).comp ((third P).comp rotate)

variable (P Q : Transform I) (T : Cube I)

theorem x (i j k : I) : first P T i j k = P (fun a => T a j k) i := rfl
theorem y (i j k : I) : second P T i j k = P (fun b => T i b k) j := rfl
theorem z (i j k : I) : third P T i j k = P (T i j) k := rfl

variable [Fintype I]

theorem expand [DecidableEq I] (v : I → ℝ) (i : I) :
    P v i = ∑ a, v a * P (Pi.single a 1) i := by
  have rep : ∑ a, v a • (Pi.single a 1 : I → ℝ) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← rep,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem commute (A : I → I → ℝ) (i j : I) :
    P (fun a => Q (A a) j) i = Q (fun b => P (fun a => A a b) i) j := by
  classical
  rw [expand,expand Q]
  conv =>
    lhs
    arg 2
    ext a
    rw [expand Q,sum_mul]
  conv =>
    rhs
    arg 2
    ext b
    rw [expand P,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem xy : first P (second Q T) = second Q (first P T) := by
  funext i j k
  exact commute P Q (fun a b => T a b k) i j

theorem xz : first P (third Q T) = third Q (first P T) := by
  funext i j k
  exact commute P Q (fun a b => T a j b) i k

theorem yz : second P (third Q T) = third Q (second P T) := by
  funext i j k
  exact commute P Q (T i) j k

def mass (T : Cube I) := ∑ i, ∑ j, energy (T i j)

theorem nonneg : 0 ≤ mass T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem turn : mass (rotate T) = mass T := by
  change (∑ i, ∑ j, ∑ k, T j k i ^ 2) = ∑ i, ∑ j, ∑ k, T i j k ^ 2
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem partition (V : Submodule ℝ (Euclid I)) :
    mass T = mass (third (project V) T) + mass (third (project Vᗮ) T) := by
  rw [mass,mass,mass,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => pythagoras V (T i j)

theorem partitionX (V : Submodule ℝ (Euclid I)) :
    mass T = mass (first (project V) T) + mass (first (project Vᗮ) T) := by
  simpa only [first,LinearMap.comp_apply,turn] using partition (rotate (rotate T)) V

theorem partitionY (V : Submodule ℝ (Euclid I)) :
    mass T = mass (second (project V) T) + mass (second (project Vᗮ) T) := by
  simpa only [second,LinearMap.comp_apply,turn] using partition (rotate T) V

theorem contractX (V : Submodule ℝ (Euclid I)) :
    mass (first (project Vᗮ) T) ≤ mass T :=
  (le_add_of_nonneg_left (nonneg _)).trans_eq (partitionX T V).symm

theorem contractY (V : Submodule ℝ (Euclid I)) :
    mass (second (project Vᗮ) T) ≤ mass T :=
  (le_add_of_nonneg_left (nonneg _)).trans_eq (partitionY T V).symm

theorem contractZ (V : Submodule ℝ (Euclid I)) :
    mass (third (project Vᗮ) T) ≤ mass T :=
  (le_add_of_nonneg_left (nonneg _)).trans_eq (partition T V).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Tensor
