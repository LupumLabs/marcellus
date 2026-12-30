import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependLimit

/-! # Rational rays through two centres

A point away from the line through two centres is obtained by intersecting
two Pythagorean rays. When all parameters and centres are rational, the
resulting point and its distances to both centres are rational. The same
construction works for observations with the marks held fixed and for
sources with the observations held fixed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRays

open Jet Exclusion Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {a b x y u v : V}

/-- Signed area on the chart. -/
def area (u v : V) := u.1 * v.2 - u.2 * v.1

/-- Quadratic parametrization of a direction with a polynomial length. -/
def ray (u : V) : V := (u.1 ^ 2 - u.2 ^ 2, 2 * u.1 * u.2)

def size (u : V) := u.1 ^ 2 + u.2 ^ 2

theorem size_pos (h : u ≠ 0) : 0 < size u := by
  rw [show size u = radius u ^ 2 from (radius_sq u).symm]
  exact sq_pos_of_pos (radius_pos h)

theorem length (u : V) : radius (ray u) = size u := by
  have h : 0 ≤ size u := by unfold size; positivity
  unfold radius
  rw [show (ray u).1 ^ 2 + (ray u).2 ^ 2 = size u ^ 2 by unfold ray size; dsimp; ring]
  exact Real.sqrt_sq h

/-- Every real displacement is a ray, including a negative horizontal one. -/
theorem ray_surjective : Function.Surjective ray := by
  rintro ⟨s,t⟩
  let r := radius (s,t)
  have rs : r ^ 2 = s ^ 2 + t ^ 2 := radius_sq _
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have h : 0 ≤ r + s := by nlinarith [sq_nonneg t]
  rcases h.eq_or_lt with zero | pos
  · have tt : t = 0 := by nlinarith
    refine ⟨(0, √r), ?_⟩
    ext <;> simp [ray, Real.sq_sqrt rn] <;> linarith
  let w := √((r + s) / 2)
  have wp : 0 < w := Real.sqrt_pos.2 (half_pos pos)
  have ws : w ^ 2 = (r + s) / 2 := Real.sq_sqrt (half_pos pos).le
  refine ⟨(w, t / (2 * w)), ?_⟩
  apply Prod.ext
  · change w ^ 2 - (t / (2 * w)) ^ 2 = s
    field_simp
    linear_combination (4*w^2 + 2*r - 2*s) * ws + rs
  change 2 * w * (t / (2 * w)) = t
  field_simp

theorem opposite_iff (ab : a ≠ b) :
    Opposite a b x y ↔ area (b - a) (x - a) * area (b - a) (y - a) < 0 := by
  constructor
  · rintro ⟨e, perp, up, dn⟩
    have ne : e ≠ 0 := by intro eq; simp [eq, dot] at up
    have d := sub_ne_zero.mpr ab.symm
    have nz : area (b - a) e ≠ 0 := by
      have h : area (b - a) e ^ 2 + dot e (b - a) ^ 2 = size (b - a) * size e := by
        unfold area dot size
        ring
      rw [perp, zero_pow (by decide : 2 ≠ 0), add_zero] at h
      exact fun z => (mul_pos (size_pos d) (size_pos ne)).ne' (by rw [← h,z]; norm_num)
    have eq (w : V) : size e * area (b - a) w = area (b - a) e * dot e w := by
      have h := congrArg (fun r => r * area e w) perp
      simp only [zero_mul] at h
      unfold size area dot at *
      linear_combination h
    apply neg_of_mul_neg_right _ (sq_nonneg (size e))
    rw [sq, mul_mul_mul_comm, eq, eq, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr nz) (mul_neg_of_pos_of_neg up dn)
  let d := b - a
  have det (w : V) : dot (-d.2, d.1) w = area d w := by unfold dot area; dsimp; ring
  have ort : area d d = 0 := by unfold area; ring
  intro h
  rcases mul_neg_iff.mp h with ⟨p,n⟩ | ⟨n,p⟩
  · exact ⟨(-d.2,d.1), (det d).trans ort, p.trans_eq (det _).symm, (det _).trans_lt n⟩
  have neg (w : V) : dot (d.2, -d.1) w = -area d w := by unfold dot area; dsimp; ring
  refine ⟨(d.2,-d.1), by rw [neg,ort,neg_zero], ?_, ?_⟩
  · rw [neg]; exact neg_pos.mpr n
  rw [neg]; exact neg_neg_of_pos p

theorem off_line (opp : Opposite a b x y) (ab : a ≠ b) :
    area (x - a) (x - b) ≠ 0 ∧ area (y - a) (y - b) ≠ 0 := by
  have h := (opposite_iff ab).mp opp
  have eq (z : V) : area (z - a) (z - b) = area (b - a) (z - a) := by
    simp [area]
    ring
  rw [eq, eq]
  exact (mul_ne_zero_iff.mp h.ne)

def denom (u v : V) := area (ray u) (ray v)

def fstScale (a b u v : V) := area (b - a) (ray v) / denom u v

def sndScale (a b u v : V) := area (b - a) (ray u) / denom u v

/-- Intersection of the two lines through a and b with directions ray u and ray v. -/
def meet (a b u v : V) := a + fstScale a b u v • ray u

theorem other (h : denom u v ≠ 0) :
    meet a b u v = b + sndScale a b u v • ray v := by
  ext <;> simp only [meet, fstScale, sndScale, denom, area, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    <;> unfold denom area at h <;> apply (mul_right_cancel₀ h)
    <;> rw [add_mul, add_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ h,
      mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ h] <;> ring

/-- Nondegenerate parameters automatically have both scales equal to one. -/
theorem choose (off : area (x - a) (x - b) ≠ 0) :
    ∃ u v, denom u v ≠ 0 ∧ fstScale a b u v = 1 ∧ sndScale a b u v = 1 ∧ meet a b u v = x := by
  obtain ⟨u, hu⟩ := ray_surjective (x - a)
  obtain ⟨v, hv⟩ := ray_surjective (x - b)
  have h : denom u v ≠ 0 := by rwa [denom, hu, hv]
  have f : fstScale a b u v = 1 := by
    rw [fstScale, div_eq_one_iff_eq h, denom, hu, hv]
    simp [area]
    ring
  have g : sndScale a b u v = 1 := by
    rw [sndScale, div_eq_one_iff_eq h, denom, hu, hv]
    simp [area]
    ring
  exact ⟨u,v,h,f,g,by rw [meet, f, hu, one_smul, add_sub_cancel]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRays
