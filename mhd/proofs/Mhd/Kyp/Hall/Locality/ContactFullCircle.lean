import Mhd.Kyp.Hall.Locality.ContactFull

/-!
# Two symmetric witnesses with zero residual

The compressed test compares the squared norm after a two-by-two map
with a diagonal form. Factoring out the two radii, there are two
orthogonal maps with the required off-diagonal difference. They give
identically vanishing performance.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

open Real Modal FirstMode

def radius₁ (s k : ℝ) := √(1+k*s^2)
def radius₂ (s t k y : ℝ) := √((s*y-1)^2+k*s^2-2*s*(s+t+y))
def turn (s t k y : ℝ) := (2-s*y)/(radius₁ s k + radius₂ s t k y)
def height (s t k y : ℝ) := √(1-(turn s t k y)^2)
def pivot (s t k y : ℝ) := 1-radius₁ s k*turn s t k y

structure Circle (s t k y A B σ τ j : ℝ) : Prop where
  pos₁ : 0 < A
  pos₂ : 0 < B
  pos : 0 < τ
  sq₁ : A^2 = 1+k*s^2
  sq₂ : B^2 = (s*y-1)^2+k*s^2-2*s*(s+t+y)
  norm : τ^2+σ^2 = 1
  left : 1-j = A*σ
  right : j+1-s*y = B*σ

variable {s t k y A B σ τ j : ℝ}

theorem circle (hk : 0 < k) (hden : 0 < den s t k) (hy : y = mix s t k)
    (hf : 0 < first s k (balance s t k)) (hh : 0 < second s t k y (balance s t k)) :
    Circle s t k y (radius₁ s k) (radius₂ s t k y) (turn s t k y)
      (height s t k y) (pivot s t k y) := by
  have hr : 0 < (s*y-1)^2+k*s^2-2*s*(s+t+y) := by
    unfold second edge02 at hh
    linarith only [hh,sq_nonneg (balance s t k-(s*y-1))]
  have ha : 0 < radius₁ s k := by unfold radius₁; positivity
  have hb : 0 < radius₂ s t k y := sqrt_pos.mpr hr
  have hc : 0 < 2-s*y := by
    apply pos_of_mul_pos_right _ hden.le
    rw [show den s t k*(2-s*y) = span s k by
      rw [hy,mix]
      field_simp
      unfold den span
      ring]
    unfold span
    positivity
  obtain ⟨hl,hu⟩ := bounds hk hf hh
  have hd : 2-s*y < radius₁ s k + radius₂ s t k y := by
    unfold lower at hl
    unfold upper at hu
    unfold radius₁ radius₂
    linarith only [hl,hu]
  have hσ : 0 < turn s t k y := div_pos hc (add_pos ha hb)
  have hσ' : turn s t k y < 1 := (div_lt_one (add_pos ha hb)).mpr hd
  have hτ : 0 < 1-(turn s t k y)^2 := by
    linarith only [mul_pos hσ (sub_pos.mpr hσ'),hσ']
  refine ⟨ha,hb,sqrt_pos.mpr hτ,sq_sqrt (by positivity),sq_sqrt hr.le,?_,?_,?_⟩
  · rw [height,sq_sqrt hτ.le]
    ring
  · unfold pivot
    ring
  · have h : (radius₁ s k + radius₂ s t k y)*turn s t k y = 2-s*y :=
      mul_div_cancel₀ _ (add_pos ha hb).ne'
    unfold pivot
    linarith only [h]

def residual (s t k y e α β X Y : ℝ) :=
  pair (first s k e-α^2) (α*(s*y-1-e)+β*(1-e)) (second s t k y e-β^2) X Y

theorem Circle.residual_eq (h : Circle s t k y A B σ τ j) (e α β X Y : ℝ) :
    residual s t k y e α β X Y = (A*X)^2 + (B*Y)^2 -
      (α*X+(e+1-s*y)*Y)^2 - ((e-1)*X+β*Y)^2 := by
  unfold residual pair first second edge02
  linear_combination -(X^2)*h.sq₁ - Y^2*h.sq₂

theorem Circle.zero (h : Circle s t k y A B σ τ j) {z : ℝ} (hz : z^2 = τ^2) (X Y : ℝ) :
    residual s t k y j (A*z) (B*z) X Y = 0 := by
  rw [h.residual_eq,h.right,show j-1 = -(A*σ) by linarith only [h.left]]
  linear_combination -((A*X)^2+(B*Y)^2)*(h.norm+hz)

theorem performance (hs : 0 < s) {l : ℝ} (hl : 0 < l) (hk : k = 2/(7*scale s l))
    (hden : 0 < den s t k) (hf : poly s t k = 0) (hd : grad s t k = 0)
    (hy : y = mix s t k) (e α β : ℝ) (x : Fin 4 → ℝ) :
    modePerformance s l (storage s l t k y e α β) x =
      16*(l*s)^2/15*residual s t k y e α β (x 3-y*x 0) (x 2-t*x 1) := by
  have h := form hs hl hk hden hf hd hy e 0 0 0 0 α β (x 0) (x 1) (x 3-y*x 0) (x 2-t*x 1)
  rw [show ![x 0,x 1,t*x 1+(x 2-t*x 1),y*x 0+(x 3-y*x 0)] = x by
    funext i
    fin_cases i <;> simp [Matrix.cons_val]] at h
  rw [storage,h]
  unfold shape residual pair
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
