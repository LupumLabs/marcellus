import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcTerms

/-! # An order-two test and its two exceptional inclinations

The fourth coefficient never needs inspection. If the constant
and linear terms vanish then the quadratic coefficient is proportional
to a (12b−a²). At either exceptional inclination, strict positivity of
the arc scale still detects the third coefficient.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcPolynomial

open BranchArcFrame BranchArcTangent BranchArcTerms
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x e v : Space} {a b u w z : ℝ}

def budget (a b : ℝ) : ℕ := if a*(12*b-a^2) = 0 then 3 else 2

def c0 (a u w : ℝ) := 3*a*u-2*w

def c1 (v : Space) (a b u w z : ℝ) := a*w+(6*b+4*‖v‖^2)*u-4*z

def c2 (v : Space) (a b u w z : ℝ) := -a*z+4*b*w+a*‖v‖^2*u

def c3 (v : Space) (a b u w z : ℝ) :=
  (2*b-4*‖v‖^2)*z-a*‖v‖^2*w+4*‖v‖^2*(b+‖v‖^2)*u

def c4 (v : Space) (a b w z : ℝ) := -3*a*‖v‖^2*z + 2*‖v‖^2*(b+‖v‖^2)*w

theorem expand (v : Space) (a b t u w z : ℝ) :
    poly v a b t u w z = c0 a u w + t * (c1 v a b u w z + t *
      (c2 v a b u w z + t * (c3 v a b u w z + t * c4 v a b w z))) := by
  unfold poly S N c0 c1 c2 c3 c4
  ring

theorem detect (h : Frame p x e v a b) (live : a ≠ 0 ∨ b ≠ 0)
    (ne : ¬ (u = 0 ∧ w = 0 ∧ z = 0)) (h0 : c0 a u w = 0)
    (h1 : c1 v a b u w z = 0) (h2 : c2 v a b u w z = 0) :
    budget a b = 3 ∧ c3 v a b u w z ≠ 0 := by
  unfold c0 at h0
  unfold c1 at h1
  have ew : w = 3*a*u/2 := by linarith only [h0]
  have ez : z = (3*a^2/8+3*b/2+‖v‖^2)*u := by
    rw [ew] at h1
    linarith only [h1]
  have un : u ≠ 0 := by
    rintro rfl
    exact ne ⟨rfl,by simp [ew],by simp [ez]⟩
  rw [c2,ew,ez] at h2
  have prod : a*(12*b-a^2) = 0 := by
    apply (mul_eq_zero.mp (show a*(12*b-a^2)*u = 0 by linarith only [h2])).resolve_right un
  refine ⟨if_pos prod,?_⟩
  rw [c3,ez,ew]
  rcases mul_eq_zero.mp prod with rfl|ha
  · have bn := live.resolve_left (by simp)
    convert mul_ne_zero (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (pow_ne_zero 2 bn)) un using 1
    ring
  have aa : a^2 = 12*b := by linarith only [ha]
  have ap : a ≠ 0 := fun eq => (live.resolve_left (not_not.mpr eq)) (by rw [eq] at aa; linarith)
  have bp : 0 < b := by linarith only [aa,sq_pos_of_ne_zero ap]
  have gap : b - 3*‖v‖^2 < 0 := by linarith only [h.positive,aa,bp]
  convert mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) bp.ne')
    gap.ne) un using 1
  linear_combination (3/4*b-3*‖v‖^2)*u * aa

theorem visible (h : Frame p x e v a b) (live : a ≠ 0 ∨ b ≠ 0)
    (ne : ¬ (u = 0 ∧ w = 0 ∧ z = 0)) :
    ∃ k ≤ budget a b, ∃ g : ℝ → ℝ, ContDiffAt ℝ ω g 0 ∧ g 0 ≠ 0 ∧
      ∀ t, poly v a b t u w z = t^k * g t := by
  by_cases h0 : c0 a u w = 0
  · by_cases h1 : c1 v a b u w z = 0
    · by_cases h2 : c2 v a b u w z = 0
      · obtain ⟨eq,nd⟩ := detect h live ne h0 h1 h2
        refine ⟨3,le_of_eq eq.symm,fun t => c3 v a b u w z + t * c4 v a b w z,
          by fun_prop,by simpa using nd,fun t => ?_⟩
        rw [expand,h0,h1,h2]
        ring
      refine ⟨2,by unfold budget; split <;> decide,
        fun t => c2 v a b u w z + t * (c3 v a b u w z + t * c4 v a b w z),
        by fun_prop,by simpa using h2,fun t => ?_⟩
      rw [expand,h0,h1]
      ring
    refine ⟨1,by unfold budget; split <;> decide,fun t => c1 v a b u w z + t *
      (c2 v a b u w z + t * (c3 v a b u w z + t * c4 v a b w z)),
      by fun_prop,by simpa using h1,fun t => ?_⟩
    rw [expand,h0]
    ring
  refine ⟨0,Nat.zero_le _,fun t => poly v a b t u w z,?_,?_,by simp⟩
  · simp only [expand]
    fun_prop
  · simpa [expand] using h0

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcPolynomial
