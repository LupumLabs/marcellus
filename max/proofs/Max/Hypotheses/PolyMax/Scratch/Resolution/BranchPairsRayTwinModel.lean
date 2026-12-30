import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinDerivative
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinRadii

/-! # A linear field with one positive pole

The translation of the inserted pole is chosen to prescribe two
components of the constant background. Distinguish the pole of
the scalar elimination from the excluded physical source at v=0.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinModel

open BranchPairsRayTwinCurve BranchPairsRayTwinDerivative

set_option autoImplicit false
noncomputable section


variable {h r : ℝ} {v : Space}

def axial (h : ℝ) := 2 + 2*h^3

def D (h : ℝ) := diagonal (-(axial h)) (2*h^3) 2

def shift (h : ℝ) : Space := !₂[0,(3+h)/(2*h),(3+h)/2]

def bias (h : ℝ) : Space := !₂[0,(3+h)*h^2,3+h]

def response (h : ℝ) (v : Space) := D h v + bias h + ‖v‖⁻¹^3 • v

def Root (h : ℝ) (v : Space) := v ≠ 0 ∧ response h v = 0

def second (h r : ℝ) := -((3+h)*h^2)/(2*h^3+r^3)

def third (h r : ℝ) := -(3+h)/(2+r^3)

def lift (h r u : ℝ) : Space := !₂[u,second h r,third h r]

theorem translate (hp : 0 < h) (v : Space) : D h (shift h + v) = D h v + bias h := by
  ext i
  fin_cases i <;> simp [D,diagonal,shift,bias] <;> field_simp <;> ring

theorem radius (h r u : ℝ) :
    r^2*‖lift h r u‖^2 = (r*u)^2 + score h r := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp [lift,score,bump,second,third]
  ring

theorem length (rp : 0 < r) {u : ℝ} (sphere : (r*u)^2 + score h r = 1) :
    0 < ‖lift h r u‖ ∧ ‖lift h r u‖⁻¹ = r := by
  have eq : r * ‖lift h r u‖ = 1 := by
    rw [← sq_eq_sq₀ (by positivity) zero_le_one,mul_pow,radius,sphere,one_pow]
  have pos := pos_of_mul_pos_right (eq.trans_gt zero_lt_one) rp.le
  exact ⟨pos,inv_eq_of_mul_eq_one_left eq⟩

theorem create (hp : 0 < h) (rp : 0 < r) {u : ℝ}
    (sphere : (r*u)^2 + score h r = 1) (pole : (r^3-axial h)*u = 0) :
    Root h (lift h r u) := by
  obtain ⟨pos,inv⟩ := length rp sphere
  refine ⟨norm_pos_iff.mp pos,?_⟩
  rw [response,inv]
  ext j
  fin_cases j <;> simp [D,diagonal,bias,lift,second,third]
  · linarith only [pole]
  · field_simp
    ring
  field_simp
  ring

theorem read (hp : 0 < h) (root : Root h v) (len : ‖v‖⁻¹ = r) :
    0 < r ∧ v = lift h r (v 0) ∧ (r*(v 0))^2 + score h r = 1 ∧
      (r^3-axial h) * v 0 = 0 := by
  have np := norm_pos_iff.mpr root.1
  have rp : 0 < r := len ▸ inv_pos.mpr np
  have eq := root.2
  rw [response,len] at eq
  have e (i : Fin 3) := congrArg (fun z : Space => z i) eq
  have id : v = lift h r (v 0) := by
    ext j
    fin_cases j
    · rfl
    · change v 1 = second h r
      have f := e 1
      simp [D,diagonal,bias] at f
      unfold second
      field_simp
      linarith only [f]
    change v 2 = third h r
    have f := e 2
    simp [D,diagonal,bias] at f
    unfold third
    field_simp
    linarith only [f]
  refine ⟨rp,id,?_,?_⟩
  · rw [← radius,← id,← len]
    field_simp
  have f := e 0
  simp [D,diagonal,bias] at f
  linarith only [f]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinModel
