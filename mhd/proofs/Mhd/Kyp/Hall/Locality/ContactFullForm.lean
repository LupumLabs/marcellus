import Mhd.Kyp.Hall.Locality.ContactInterval

/-!
# The full symmetric performance form at harmonic contact

Use coordinates `X,Y,R,Z` with state `(X,Y,tY+Z,yX+R)`. The first two
axes span the two harmonic states. There are six new symmetric entries
besides the four fixed by averaging. Their perturbation of performance
is an explicit quadratic form in these coordinates.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

open Matrix Modal

def offset (s l u p w e a b m n α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := unit s l
  !![6/5+d*a,d*u,d*p,d*m;
     d*u,6/5+d*b,d*n,d*w;
     d*p,d*n,6/5+d*β,d*e;
     d*m,d*w,d*e,6/5+d*α]

def correction (s p w e a b m n α β X Y I J : ℝ) :=
  2*((a*X+m*J)*(Y-s*I) - (b*Y+n*I)*X +
    (m*X+α*J)*(-I-w*Y-e*I) + (n*Y+β*I)*(s*X+J-p*X-e*J)) -
    (m*X+α*J)^2 - (n*Y+β*I)^2

def shape (s t y e a b m n α β X Y R Z : ℝ) :=
  2*((a*X+m*R)*((1-s*t)*Y-s*Z) - (b*Y+n*Z)*X +
    (m*X+α*R)*(s*y-1-e)*Z + (n*Y+β*Z)*(1-e)*R) -
    (m*X+α*R)^2 - (n*Y+β*Z)^2

def family (s l t k y e a b m n α β : ℝ) :=
  offset s l (edge01 s t k y e) (edge02 s t y e) (edge13 s t y e) e
    (a-2*y*m+y^2*α) (b-2*t*n+t^2*β) (m-y*α) (n-t*β) α β

variable {s l t k g y u p w e : ℝ}

set_option maxHeartbeats 800000 in
private theorem raw_form (hs : 0 < s) (hl : 0 < l) (hk : k = 2/(7*scale s l))
    (u p w e a b m n α β X Y I J : ℝ) :
    modePerformance s l (offset s l u p w e a b m n α β) ![X,Y,I,J] =
      16*(l*s)^2/15*(
        pair (2*s*p-2*u-p^2-5*k*s^2/7) (p+s*e-w-p*e) (first s k e) X J +
        pair (2*u-w^2-5*k*s^2/7) (p-s*u-w-e*w) (k*s^2-2*s*p-2*e-e^2) Y I +
        correction s p w e a b m n α β X Y I J) := by
  simp [modePerformance,modeG,offset,unit,mulVec,dotProduct,Fin.sum_univ_four,
    Matrix.cons_val,correction,first,pair,hk,scale]
  field_simp
  ring

private theorem left_form (hden : 0 < den s t k) (hy : y = mix s t k)
    (hu : u = edge01 s t k y e) (hp : p = edge02 s t y e) (hw : w = edge13 s t y e)
    (X R : ℝ) :
    pair (2*s*p-2*u-p^2-5*k*s^2/7) (p+s*e-w-p*e) (first s k e) X (y*X+R) =
      first s k e*R^2 := by
  have hm : den s t k*y = -(s+2*t) := by rw [hy,mix,mul_div_cancel₀ _ hden.ne']
  rw [hu,hp,hw]
  unfold pair edge01 edge02 edge13 first
  unfold den at hm
  linear_combination (y*X^2+2*X*R)*hm

private theorem right_form (hden : 0 < den s t k)
    (hf : poly s t k = 0) (hd : grad s t k = 0) (hy : y = mix s t k)
    (hu : u = edge01 s t k y e) (hp : p = edge02 s t y e) (hw : w = edge13 s t y e)
    (Y Z : ℝ) :
    pair (2*u-w^2-5*k*s^2/7) (p-s*u-w-e*w) (k*s^2-2*s*p-2*e-e^2) Y (t*Y+Z) =
      second s t k y e*Z^2 := by
  have ha := right_value hden hf hy hu hp hw
  have hb := right_offdiag hden hf hd hy hu hp hw
  unfold pair second
  rw [← hp]
  linear_combination Y^2*ha + 2*Y*Z*hb

theorem form (hs : 0 < s) (hl : 0 < l) (hk : k = 2/(7*scale s l))
    (hden : 0 < den s t k) (hf : poly s t k = 0) (hd : grad s t k = 0)
    (hy : y = mix s t k) (e a b m n α β X Y R Z : ℝ) :
    modePerformance s l (family s l t k y e a b m n α β) ![X,Y,t*Y+Z,y*X+R] =
      16*(l*s)^2/15*(first s k e*R^2 + second s t k y e*Z^2 +
        shape s t y e a b m n α β X Y R Z) := by
  rw [family,raw_form hs hl hk,left_form hden hy rfl rfl rfl,
    right_form hden hf hd hy rfl rfl rfl]
  unfold correction shape edge02 edge13
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
