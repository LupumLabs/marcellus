import Max.Hypotheses.PolyMax.Scratch.Diagonal.Coordinates

/-! # A two-site sample with one fixed distance

The sites are the origin and e₁. Each radius 0 < r < 2 yields two
reflected observations in the unit circle around e₁. This covers
the entire circle except its two points on the line of the sites.
The observation parameterization is injective.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaCircle

open Finset Coordinates Secant
set_option autoImplicit false
noncomputable section

abbrev Radius := Set.Ioo (0:ℝ) 2
abbrev Branch := Radius × Bool

def p : Fin 2 → Space := ![!₂[0,0,0],!₂[1,0,0]]

def b (r : Radius) : ℝ := Real.sqrt (r.val^2-r.val^4/4)

def rad (a : Branch) := a.1.val

def ordinate (a : Branch) := if a.2 then b a.1 else -b a.1

def point (a : Branch) : Space := !₂[rad a ^ 2 / 2,ordinate a,0]

theorem p_inj : Function.Injective p := by
  intro i j e
  have h := congrArg (fun v : Space => v 0) e
  fin_cases i <;> fin_cases j <;> simp [p] at *

theorem dipole {q : Fin 2 → ℝ} (h : q 1 ≠ 0) : (∑ i, q i • p i) ≠ 0 := by
  intro e
  have g := congrArg (fun v : Space => v 0) e
  simp [p,Fin.sum_univ_two] at g
  exact h g

theorem rad_pos (a : Branch) : 0 < rad a := a.1.property.1

theorem arg_pos (r : Radius) : 0 < r.val^2-r.val^4/4 := by
  have hr := r.property.1
  have h : 0 < 2-r.val := sub_pos.mpr r.property.2
  rw [show r.val^2-r.val^4/4 = (2-r.val)*(2+r.val)*r.val^2/4 by ring]
  positivity

theorem b_pos (r : Radius) : 0 < b r := Real.sqrt_pos.mpr (arg_pos r)

theorem ord_sq (a : Branch) : ordinate a ^ 2 = rad a ^ 2 - rad a ^ 4 / 4 := by
  unfold ordinate
  split <;> simp [rad,b,Real.sq_sqrt (arg_pos a.1).le]

theorem first (a : Branch) : ‖point a-p 0‖ = rad a := by
  apply (sq_eq_sq₀ (norm_nonneg _) (rad_pos a).le).mp
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [point,p,Fin.sum_univ_three]
  linear_combination ord_sq a

theorem second (a : Branch) : ‖point a-p 1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [point,p,Fin.sum_univ_three]
  linear_combination ord_sq a

def sample (a : Branch) : Roots.Domain p := ⟨point a,by
  intro i
  apply sub_ne_zero.mp
  apply norm_ne_zero_iff.mp
  fin_cases i
  · exact (first a).trans_ne (rad_pos a).ne'
  exact (second a).trans_ne one_ne_zero⟩

theorem sample_inj : Function.Injective sample := by
  rintro ⟨r,u⟩ ⟨s,v⟩ e
  have h : point (r,u) = point (s,v) := congrArg Subtype.val e
  have rs : r = s := Subtype.ext (by
    change rad (r,u) = rad (s,v)
    rw [← first,← first (s,v),h])
  subst s
  have uv := congrArg (fun x : Space => x 1) h
  have := b_pos r
  cases u <;> cases v <;> simp [point,ordinate] at * <;> linarith

def x (a c : Branch) := rad a ^ 2 / 2 + rad c ^ 2 / 2
def y (a c : Branch) := ordinate a + ordinate c
def len (z w : ℝ) := z^2 + w^2

/-- The plane block, with the third scalar diagonal contributing m. -/
def det (m A B z w : ℝ) :=
  m^3 - m^2*(A*len z w + B*len (z-2) w) + 4*m*A*B*w^2

def block (m A B z w : ℝ) : Mat :=
  !![m-A*z*z-B*(z-2)*(z-2),-A*z*w-B*(z-2)*w,0;
    -A*z*w-B*(z-2)*w,m-A*w*w-B*w*w,0;
    0,0,m]

theorem block_det (m A B z w : ℝ) : (block m A B z w).det = det m A B z w := by
  simp [Matrix.det_fin_three,block,det,len]
  ring

theorem physical (q : Fin 2 → ℝ) (a c : Branch) :
    Roots.kernel p q (sample a) (sample c) =
      det (q 0 * mean (rad a) (rad c) + q 1) (q 0 * Secant.slope (rad a) (rad c))
        (3 * q 1 / 4) (x a c) (y a c) := by
  rw [Roots.kernel,← true_det,← block_det]
  congr 1
  ext i j
  change assemble p q _ (point a) (point c) i j = _
  simp only [assemble,Matrix.of_apply,Fin.sum_univ_two,entry,first,second,
    show mean 1 1 = 1 by norm_num [mean],
    show Secant.slope 1 1 = 3/4 by norm_num [Secant.slope]]
  fin_cases i <;> fin_cases j <;> simp [block,point,p,x,y] <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaCircle
