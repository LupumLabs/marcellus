import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleMove

/-! # Rational data for a pair of dominant saddles

The two marks a,b and a positive source c have rational distances to both
observations. The vector w contains the two monopole strengths followed by
the direction of a dipole at b. It solves the four stationarity equations
with unit charge at c. Each S matrix is strictly negative. Each physical
Hessian has a strictly positive direction, ruling out a maximum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleData

open Jet Dipole Cone SmallDipole
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

def x : V := 0
def y : V := (1,0)
def a : V := (899/755,-12/151)
def b : V := (533/513,-80/1539)
def c : V := (899/602,-30/301)
def n : V := (-7985,-44079)

def w : W :=
  ((-333739556351982715487917/235586460859567744110575,
    2799696467275708002719982125/4519532761757540731374293511),
   (30339989932151908159137061250/2318520306781618395195012571143,
    -76136859926066181533205057500/6955560920344855185585037713429))

theorem geometry :
    a ≠ b ∧ dot n (b - a) = 0 ∧ 0 < dot n (x - a) ∧ dot n (y - a) < 0 ∧
      dot n (c - a) < 0 ∧ w.1.1 < 0 ∧ 0 < dot n w.2 := by
  norm_num [a,b,c,n,x,y,w,dot]

theorem away : a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ c ≠ x ∧ c ≠ y := by
  norm_num [a,b,c,x,y]

theorem radii :
    radius (a-x) = 901/755 ∧ radius (a-y) = 156/755 ∧
    radius (b-x) = 1601/1539 ∧ radius (b-y) = 100/1539 ∧
    radius (c-x) = 901/602 ∧ radius (c-y) = 303/602 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp <;>
    rw [Real.sq_sqrt (by positivity)] <;> norm_num [a,b,c,x,y]

private theorem ar : radius (a-x) = 901/755 := radii.1
private theorem as' : radius (a-y) = 156/755 := radii.2.1
private theorem br : radius (b-x) = 1601/1539 := radii.2.2.1
private theorem bs : radius (b-y) = 100/1539 := radii.2.2.2.1
private theorem cr : radius (c-x) = 901/602 := radii.2.2.2.2.1
private theorem cs : radius (c-y) = 303/602 := radii.2.2.2.2.2

theorem balance : grad (linear x y a b w + source x y c) = 0 := by
  ext <;>
    simp only [grad,linear,dipole,tangent,source,atom,ar,as',br,bs,cr,cs,
      LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,smul_eq_mul] <;>
    norm_num [a,b,c,x,y,w,dot]

theorem independent : Function.Injective (fun u => grad (linear x y a b u)) := by
  rintro ⟨⟨p,q⟩,⟨r,s⟩⟩ ⟨⟨p',q'⟩,⟨r',s'⟩⟩ h
  simp only [grad,linear,dipole,tangent,source,atom,ar,as',br,bs,
    LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.mk.injEq] at h
  norm_num [a,b,x,y,dot] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  ext <;> dsimp <;> linarith only [h₁,h₂,h₃,h₄]

/-- Two strict dominance tests, with a positive Hessian direction at each point. -/
def region : Set Two :=
  {J | Neg J.1.2 ∧ Neg J.2.2 ∧
    0 < 2 * J.1.2.2.2 - J.1.2.1 ∧ 0 < 2 * J.2.2.1 - J.2.2.2.2}

theorem open_region : IsOpen region := by
  unfold region
  simp only [Set.setOf_and]
  refine (isOpen_neg.preimage (show Continuous (fun J : Two => J.1.2) by fun_prop)).inter ?_
  refine (isOpen_neg.preimage (show Continuous (fun J : Two => J.2.2) by fun_prop)).inter ?_
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))

theorem mem : linear x y a b w + source x y c ∈ region := by
  simp only [region,Set.mem_setOf_eq,neg_iff,
    linear,dipole,tangent,source,atom,ar,as',br,bs,cr,cs,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  norm_num [a,b,c,x,y,w,dot,cross,outer]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipoleData
