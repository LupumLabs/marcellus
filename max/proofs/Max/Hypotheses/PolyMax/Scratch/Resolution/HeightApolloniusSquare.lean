import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFibers

/-! # Exact square-class criterion on real planes and spheres

For a nontrivial surface, a product of the squared distances is
a rational square precisely when all nonconstant distance profiles
have even multiplicity. In this case the positive-sheet product of
the distances itself agrees with a polynomial on the entire surface.
No algebraic choice of signs at individual points enters this test.
The form is allowed to vanish identically, giving ambient space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSquare

open HeightApolloniusForm HeightApolloniusProfiles HeightApolloniusRestriction
open HeightApolloniusSurface HeightApolloniusFibers
open MvPolynomial Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {s : Finset ι} {A : Form} {x : Space}

def Positive (A : Form) (p : ι → Space) (s : Finset ι) :=
  ∃ P : Pol, ∀ y, value A y = 0 → read y P = ∏ i ∈ s, dist y (p i)

def radial (z : Space) : Pol := ∑ j, (X j - C (z j))^2

theorem radial_eval (z y : Space) : read y (radial z) = dist y z^2 := by
  simp only [HeightApolloniusRestriction.read,radial,map_sum,map_pow,map_sub,
    eval_X,eval_C,dist_eq_norm,
    EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]

private theorem single (pair : Paired A x p s) (f : visible A p s → ℝ)
    (hf : f ∈ s.image fun i => profile (visible A p s) x (p i)) :
    ∃ P : Pol, ∀ y : visible A p s, read y P =
      ∏ i ∈ s with profile (visible A p s) x (p i) = f, profile (visible A p s) x (p i) y := by
  let F (i : ι) := profile (visible A p s) x (p i)
  let t := s.filter fun i => F i = f
  have eq (y : visible A p s) : ∏ i ∈ t, F i y = (f y)^t.card := by
    rw [← prod_const]
    exact prod_congr rfl fun _ h => congrFun (mem_filter.mp h).2 y
  change ∃ P : Pol, ∀ y : visible A p s, read y P = ∏ i ∈ t, F i y
  by_cases c : f = 1
  · exact ⟨1,fun y => by rw [eq,c,Pi.one_apply,one_pow,map_one]⟩
  obtain ⟨k,hk⟩ := pair f c
  obtain ⟨i,_,e⟩ := mem_image.mp hf
  change t.card = k+k at hk
  refine ⟨(radial (p i)*C ((dist x (p i)^2)⁻¹))^k,fun y => ?_⟩
  rw [eq,hk,← e,profile,pow_add,← sq,← pow_mul,mul_comm k, pow_mul,
    map_pow,map_mul,radial_eval,HeightApolloniusRestriction.read,eval_C,div_pow,div_eq_mul_inv]

theorem positive (two : (surface A).Nontrivial) (hx : x ∈ visible A p s)
    (pair : Paired A x p s) : Positive A p s := by
  let F (i : ι) := profile (visible A p s) x (p i)
  let T := s.image F
  choose! Q hQ using single pair
  let P : Pol := C (∏ i ∈ s, dist x (p i)) * ∏ f ∈ T, Q f
  have law (y : visible A p s) : read y P = ∏ i ∈ s, dist y.val (p i) := by
    rw [show P = _ from rfl,map_mul,map_prod (read y)]
    have h : ∏ f ∈ T, read y (Q f) = ∏ i ∈ s, F i y := by
      rw [← prod_fiberwise_of_maps_to (g := F) (t := T) (fun i hi => mem_image_of_mem F hi)
        (fun i => F i y)]
      exact prod_congr rfl fun f hf => hQ f hf y
    rw [h,HeightApolloniusRestriction.read,eval_C,← prod_mul_distrib]
    exact prod_congr rfl fun i hi => mul_div_cancel₀ _ (dist_ne_zero.mpr (hx.2 i hi))
  refine ⟨P,fun y hy => ?_⟩
  have cv : Continuous fun z => read z P - ∏ i ∈ s, dist z (p i) :=
    (HeightApolloniusSurface.continuous P).sub (continuous_finsetProd _ fun _ _ => by fun_prop)
  by_contra ne
  obtain ⟨z,hz,hn⟩ := ((nearby two hy p s).and_eventually
    (cv.continuousAt.eventually_ne (sub_ne_zero.mpr ne))).exists
  exact hn (sub_eq_zero.mpr (law ⟨z,hz⟩))

theorem squareAt (pos : Positive A p s) (x : Space) : SquareAt A x p s := by
  obtain ⟨P,h⟩ := pos
  exact ⟨P,1,by simp,fun y hy => by rw [h y hy,map_one,one_pow,one_mul,product,prod_pow]⟩

theorem resolve (two : (surface A).Nontrivial) (sq : Square A p s) : Positive A p s := by
  obtain ⟨x,hx,law⟩ := pivot two sq
  exact positive two hx (necessary hx law)

theorem criterion (two : (surface A).Nontrivial) (hx : x ∈ visible A p s) :
    Square A p s ↔ Paired A x p s :=
  ⟨fun h => necessary hx (squareAt (resolve two h) x),
    fun h => ⟨x,hx.1,squareAt (positive two hx h) x⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSquare
