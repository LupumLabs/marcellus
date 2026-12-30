import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankMirror
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCanonical

/-! # Comparing a source force in the two marked bases

At an observation outside the marked line, the two marked forces are
a basis. Give every source the two coordinates in that basis. If the
coordinates do not change between the observations, the forces are
related by a single matrix. Opposite sides ensure negative determinant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankFrame

open Jet Exclusion DependRays SmallRankMap ModeCanonical
set_option autoImplicit false
noncomputable section

/-- Unit-charge gradient at z from p. -/
def force (z p : V) : V := (atom (p-z)).1

/-- Coordinates in the basis A,B. -/
def coords (A B : V) : V →ₗ[ℝ] V where
  toFun z := (area z B / area A B,area A z / area A B)
  map_add' z w := by ext <;> simp [area] <;> ring
  map_smul' s z := by ext <;> simp [area] <;> ring

def coeff (x a b p : V) := coords (force x a) (force x b) (force x p)

/-- Changing the observation changes both basis vectors as well as the source. -/
def diff (x y a b p : V) := coeff x a b p - coeff y a b p

def transform (A B C D : V) : Mat :=
  ⟨(C.1*B.2-D.1*A.2) / area A B, (D.1*A.1-C.1*B.1) / area A B,
    (C.2*B.2-D.2*A.2) / area A B, (D.2*A.1-C.2*B.1) / area A B⟩

def act (M : Mat) (z : V) := (M.a*z.1+M.b*z.2,M.c*z.1+M.d*z.2)

variable {x y a b A B C D : V}

theorem area_force (x a b : V) :
    area (force x a) (force x b) =
      (1/radius (a-x)^3) * (1/radius (b-x)^3) * area (b-a) (x-a) := by
  simp [force,atom,area]
  ring

theorem sign (ab : a ≠ b) (opp : Opposite a b x y) :
    area (force x a) (force x b) * area (force y a) (force y b) < 0 := by
  obtain ⟨_,ax,ay,bx,by'⟩ := distinct opp
  have pos {z p : V} (h : p ≠ z) : 0 < 1 / radius (p-z)^3 :=
    one_div_pos.mpr (pow_pos (radius_pos (sub_ne_zero.mpr h)) _)
  rw [area_force,area_force,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (pos ax) (pos bx)) (mul_pos (pos ay) (pos by')))
    ((opposite_iff ab).mp opp)

theorem fst (nz : area A B ≠ 0) : coords A B A = (1,0) := by
  change (area A B / area A B,area A A / area A B) = _
  rw [div_self nz,show area A A = 0 by unfold area; ring,zero_div]

theorem snd (nz : area A B ≠ 0) : coords A B B = (0,1) := by
  change (area B B / area A B,area A B / area A B) = _
  rw [div_self nz,show area B B = 0 by unfold area; ring,zero_div]

theorem recover (nz : area A B ≠ 0) (z : V) :
    (coords A B z).1 • A + (coords A B z).2 • B = z := by
  ext <;> simp [coords] <;> field_simp [nz] <;> unfold area <;> ring

theorem action (A B C D z : V) :
    act (transform A B C D) z = (coords A B z).1 • C + (coords A B z).2 • D := by
  ext <;> simp [act,transform,coords,area] <;> ring

theorem orientation (neg : area A B * area C D < 0) : det (transform A B C D) < 0 := by
  have hn := left_ne_zero_of_mul neg.ne
  have eq : det (transform A B C D) * area A B ^ 2 = area A B * area C D := by
    simp only [det,transform]
    field_simp [hn]
    unfold area
    ring
  exact neg_of_mul_neg_left (eq.trans_lt neg) (sq_nonneg _)

theorem common_map {p : V} (ab : a ≠ b) (opp : Opposite a b x y)
    (same : diff x y a b p = 0) :
    act (transform (force x a) (force x b) (force y a) (force y b)) (force x p) =
      force y p := by
  have h := right_ne_zero_of_mul (sign ab opp).ne
  rw [action]
  unfold diff coeff at same
  rw [sub_eq_zero] at same
  rw [same,recover h]

theorem law {p : V} {M : Mat} (hx : p ≠ 0) (hy : p ≠ e)
    (h : act M (force 0 p) = force e p) :
    Law M p (radius (p-e) / radius p) := by
  have px := radius_pos hx
  have py := radius_pos (sub_ne_zero.mpr hy)
  refine ⟨div_pos py px,by rw [← radius_sq]; positivity,?_,?_,?_⟩
  · rw [div_pow,← radius_sq,div_mul_cancel₀ _ (pow_ne_zero _ px.ne'),radius_sq (p-e)]
    simp [e]
  · have eq := congrArg Prod.fst h
    simp only [act,force,atom,sub_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_sub,show e.1 = 1 from rfl] at eq
    field_simp at eq ⊢
    linear_combination -eq
  have eq := congrArg Prod.snd h
  simp only [act,force,atom,sub_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.snd_sub,show e.2 = 0 from rfl] at eq
  field_simp at eq ⊢
  linear_combination -eq

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankFrame
