import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDifferential
import Max.Hypotheses.PolyMax.SignSpread.FoldCramer

/-! # A movable unit kernel vector for a directed merge

At a simple event the derivative of the force in the original signed
transfer parameter supplies a fixed right-hand side for Cramer's rule.
The numerator varies with both time and space.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedKernel

open Electrostatics Challenge Folds SignSpread EventModel FoldCramer
open JointWeakDeleteSpine JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointWeakDeleteDirection JointMixedRows JointMixedComponent JointMixedLinear
open scoped Matrix

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {w : Input} {b : Space}

def matrix (p : Fin n → Space) (q Q : Fin n → ℝ) (z : Input) :=
  J p (load q Q z.1) z.2

def vector (p : Fin n → Space) (q Q : Fin n → ℝ) (b : Space) (z : Input) : Space :=
  WithLp.toLp 2 ((matrix p q Q z).cramer (coord b))

def axis (p : Fin n → Space) (q Q : Fin n → ℝ) (b : Space) (z : Input) :=
  ‖vector p q Q b z‖⁻¹ • vector p q Q b z

theorem acts (off : ∀ k, w.2 ≠ p k) (q Q : Fin n → ℝ) (v : Space) :
    matrix p q Q w *ᵥ coord v = coord (jacobian p (load q Q w.1) w.2 v) := by
  have eq : matrix p q Q w = EventPhysical.coeff p (load q Q w.1) w.2 := by
    ext a c
    exact (EventPhysical.entries off _ a c).symm
  rw [eq,FoldCramer.entry,fderiv_field off]

theorem solves (off : ∀ k, w.2 ≠ p k) (q Q : Fin n → ℝ) (b : Space) :
    jacobian p (load q Q w.1) w.2 (axis p q Q b w) =
      (matrix p q Q w).det • (‖vector p q Q b w‖⁻¹ • b) := by
  have e := (acts off q Q (vector p q Q b w)).symm.trans
    (Matrix.mulVec_cramer (matrix p q Q w) (coord b))
  have v : jacobian p (load q Q w.1) w.2 (vector p q Q b w) = (matrix p q Q w).det • b := by
    ext a
    exact congrFun e a
  rw [axis,map_smul,v,smul_comm]

theorem nonzero (r : Ready p q) (d : Directed q i j)
    (s : w ∈ singular p q (merge q i j)) : ∃ b, vector p q (merge q i j) b w ≠ 0 := by
  let Q := merge q i j
  let t := w.1*q i
  have eq : path p q i j t = (p,load q Q w.1) := segment ..
  have sm : ContDiff ℝ 1 (path p q i j) := contDiff_const.add (smooth i j)
  have crit : ∃ v, Critical (path p q i j t) w.2 v := by
    rw [eq]
    exact Folds.not_regular s.2.1 (fun reg => (det_ne_iff_bijective _).mpr reg.2 s.2.2)
  obtain ⟨v,hv⟩ := crit
  have fold := (r.smooth i j d w.1 ⟨s.1.1.le,s.1.2⟩).fold w.2 v hv
  let D := fderiv ℝ (force (path p q i j)) (t,w.2)
  let b := D (1,0)
  have zero : matrix p q Q w *ᵥ coord v = 0 := by
    rw [acts s.2.1.1]
    have ker := hv.ker
    rw [eq] at ker
    exact congrArg coord ker
  have ne : coord v ≠ 0 := fun h => hv.ne (by ext a; exact congrFun h a)
  have onto (y : Coords) : ∃ (u : Coords) (a : ℝ), matrix p q Q w *ᵥ u + a • coord b = y := by
    obtain ⟨⟨a,u⟩,e⟩ := fold.onto_force sm hv.root.1 (WithLp.toLp 2 y)
    have fixed : D (0,u) = jacobian p (load q Q w.1) w.2 u := by
      have g := force_fixed sm hv.root.1 u
      rw [eq] at g
      exact g
    change D (a,u) = _ at e
    rw [show (a,u) = ((0:ℝ),u) + a • ((1:ℝ),(0:Space)) by simp,map_add,map_smul,fixed] at e
    refine ⟨coord u,a,?_⟩
    rw [acts s.2.1.1]
    exact congrArg coord e
  exact ⟨b,fun h => FoldCramer.nonzero zero ne onto (congrArg coord h)⟩

theorem entry (off : ∀ k, w.2 ≠ p k) (q Q : Fin n → ℝ) (a c : Axis) :
    DifferentiableAt ℝ (fun z => matrix p q Q z a c) w := by
  have d (k) : DifferentiableAt ℝ (fun z : Input => dist z.2 (p k)) w :=
    differentiableAt_snd.dist ℝ (differentiableAt_const _) (off k)
  have e (k l) : DifferentiableAt ℝ (fun z : Input => (z.2 - p k) l) w :=
    (EuclideanSpace.proj l : Space →L[ℝ] ℝ).differentiableAt.comp w
      (differentiableAt_snd.sub_const (p k))
  have t (k) : DifferentiableAt ℝ (fun z : Input => tidal z.2 (p k) a c) w :=
    (((d k).pow 2).mul (differentiableAt_const _)).sub
      (((e k a).const_mul 3).mul (e k c))
  simp only [matrix,JointMixedLinear.entry]
  apply DifferentiableAt.fun_sum
  intro k _
  have l : DifferentiableAt ℝ (fun z : Input => load q Q z.1 k) w :=
    differentiableAt_const _ |>.add (differentiableAt_fst.mul_const (Q k - q k))
  exact (l.mul (((d k).pow 5).inv (pow_ne_zero _ (dist_ne_zero.mpr (off k))))).mul (t k)

theorem smooth_vector (off : ∀ k, w.2 ≠ p k) (q Q : Fin n → ℝ) (b : Space) :
    DifferentiableAt ℝ (vector p q Q b) w := by
  apply (differentiableAt_piLp 2).mpr
  intro a
  change DifferentiableAt ℝ (fun z => (matrix p q Q z).cramer (coord b) a) w
  have d (i j : Axis) :
      DifferentiableAt ℝ (fun z => (matrix p q Q z).updateCol a (coord b) i j) w := by
    by_cases h : j = a
    · simp only [Matrix.updateCol_apply,h,if_true]
      exact differentiableAt_const _
    simp only [Matrix.updateCol_apply,h,if_false]
    exact entry off q Q i j
  simp only [Matrix.cramer_apply,Matrix.det_fin_three]
  fun_prop

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedKernel
