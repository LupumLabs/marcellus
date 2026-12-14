import Mhd.Kyp.Hall.Locality.ContactAlgebra

/-!
# The two rank-one blocks on the affine line of contact

In normalized coordinates the first block kills `(1,y)`, the second
kills `(1,t)`. In the second block the two equations reduce to the value
and derivative of the monic quartic.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

open FirstMode

variable {s t k u p w e y : ℝ}

def valid (s k u p w e : ℝ) : Prop :=
  NonnegPair (2*s*p-2*u-p^2-5*k*s^2/7)
    (p+s*e-w-p*e) (first s k e) ∧
  NonnegPair (2*u-w^2-5*k*s^2/7)
    (p-s*u-w-e*w) (k*s^2-2*s*p-2*e-e^2)

private theorem pair_of_kernel {a b c y : ℝ} (hc : 0 ≤ c) (hb : b+y*c = 0)
    (ha : a+y*b = 0) : NonnegPair a b c := by
  have h₁ : b = -y*c := by linarith only [hb]
  have h₂ : a = y^2*c := by rw [h₁] at ha; linarith only [ha]
  rw [h₂,h₁]
  exact ⟨mul_nonneg (sq_nonneg y) hc,hc,le_of_eq (by ring)⟩

private theorem left_block (hden : 0 < den s t k)
    (hy : y = mix s t k) (hu : u = edge01 s t k y e)
    (hp : p = edge02 s t y e) (hw : w = edge13 s t y e) (hc : 0 ≤ first s k e) :
    NonnegPair (2*s*p-2*u-p^2-5*k*s^2/7) (p+s*e-w-p*e) (first s k e) := by
  apply pair_of_kernel (y := y) hc
  · rw [hp,hw]
    unfold edge02 edge13 first
    have h : den s t k*y = -(s+2*t) := by
      rw [hy,mix,mul_div_cancel₀ _ hden.ne']
    unfold den at h
    linear_combination h
  · rw [hu,hp,hw]
    unfold edge01 edge02 edge13
    ring

theorem right_offdiag (hden : 0 < den s t k)
    (hf : poly s t k = 0) (hd : grad s t k = 0)
    (hy : y = mix s t k) (hu : u = edge01 s t k y e)
    (hp : p = edge02 s t y e) (hw : w = edge13 s t y e) :
    p-s*u-w-e*w+t*(k*s^2-2*s*p-2*e-e^2) = 0 := by
  rw [hp,hu,hw,hy]
  calc
    _ = s^2*(s*poly s t k+den s t k*grad s t k)/(2*(den s t k)^2) := by
      unfold edge01 edge02 edge13 mix
      field_simp
      unfold poly grad den
      ring
    _ = 0 := by rw [hf,hd]; ring

theorem right_value (hden : 0 < den s t k) (hf : poly s t k = 0)
    (hy : y = mix s t k) (hu : u = edge01 s t k y e)
    (hp : p = edge02 s t y e) (hw : w = edge13 s t y e) :
    2*u-w^2-5*k*s^2/7+2*t*(p-s*u-w-e*w)+t^2*(k*s^2-2*s*p-2*e-e^2) = 0 := by
  rw [hp,hu,hw,hy]
  calc
    _ = s^2*poly s t k/den s t k := by
      unfold edge01 edge02 edge13 mix
      field_simp
      unfold poly den
      ring
    _ = 0 := by rw [hf]; ring

theorem valid_of_diagonals (hden : 0 < den s t k)
    (hf : poly s t k = 0) (hd : grad s t k = 0)
    (hy : y = mix s t k) (hc : 0 ≤ first s k e) (hc' : 0 ≤ second s t k y e) :
    valid s k (edge01 s t k y e) (edge02 s t y e) (edge13 s t y e) e := by
  have hb := right_offdiag (e := e) hden hf hd hy rfl rfl rfl
  have ha := right_value (e := e) hden hf hy rfl rfl rfl
  refine ⟨left_block hden hy rfl rfl rfl hc,pair_of_kernel hc' hb ?_⟩
  linear_combination ha - t*hb

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
