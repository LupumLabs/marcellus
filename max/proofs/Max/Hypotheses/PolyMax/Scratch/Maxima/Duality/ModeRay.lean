import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeCanonical

/-! # Bipolar coordinates for the four free positions

Fix the observations at zero and e = (1,0). For a physical source z use the
ratio t of its two distances and the cosine and signed sine of the angle
between the two displacements. Each pair of displacements becomes two
polynomial vectors times positive scalars. The case on the line, including
inside the observation segment, is retained. Only the chart point at
infinity and the two observations are excluded.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRay

open Jet DependRays DependGrid ModeCanonical Exclusion

set_option autoImplicit false
noncomputable section

/-- The ratio t, cosine c and signed sine s. -/
structure Ray where
  t : ℝ
  c : ℝ
  s : ℝ

namespace Ray

def left (u : Ray) : V := (u.t - u.c, u.s)
def right (u : Ray) : V := (u.t * u.c - 1, u.t * u.s)
def D (u : Ray) : ℝ := 1 + u.t ^ 2 - 2 * u.t * u.c

structure Valid (u : Ray) : Prop where
  pos : 0 < u.t
  circle : u.c ^ 2 + u.s ^ 2 = 1
  finite : 0 < u.D

def Rat (u : Ray) : Prop := u.t ∈ K ∧ u.c ∈ K ∧ u.s ∈ K

def point (u : Ray) : V := (u.t / u.D) • u.left

variable {u : Ray}

theorem Valid.right_eq (h : u.Valid) : u.point - e = (1 / u.D) • u.right := by
  have pos := h.finite
  ext <;> simp [point,e,left,right] <;> field_simp
  unfold D
  ring

theorem Valid.left_sq (h : u.Valid) : radius u.left ^ 2 = u.D := by
  rw [radius_sq]
  unfold left D
  dsimp
  linear_combination h.circle

theorem Valid.right_sq (h : u.Valid) : radius u.right ^ 2 = u.D := by
  rw [radius_sq]
  unfold right D
  dsimp
  linear_combination u.t ^ 2 * h.circle

theorem Valid.radii (h : u.Valid) :
    radius u.point = u.t / √u.D ∧ radius (u.point - e) = 1 / √u.D := by
  have pos := h.finite
  have hp := h.pos
  have a : radius u.left = √u.D := by
    rw [← h.left_sq]
    exact (Real.sqrt_sq (show 0 ≤ radius u.left from Real.sqrt_nonneg _)).symm
  have b : radius u.right = √u.D := by
    rw [← h.right_sq]
    exact (Real.sqrt_sq (show 0 ≤ radius u.right from Real.sqrt_nonneg _)).symm
  constructor
  · rw [point, radius_smul (by positivity),a]
    field_simp
    rw [Real.sq_sqrt pos.le]
  rw [h.right_eq, radius_smul (by positivity),b]
  field_simp
  rw [Real.sq_sqrt pos.le]

theorem Valid.away (h : u.Valid) : u.point ≠ 0 ∧ u.point ≠ e := by
  have hp := h.pos
  have hd := h.finite
  obtain ⟨a,b⟩ := h.radii
  constructor
  · have pos : 0 < radius u.point := by rw [a]; positivity
    intro eq
    simp [eq,radius] at pos
  have pos : 0 < radius (u.point - e) := by rw [b]; positivity
  intro eq
  simp [eq,radius] at pos

end Ray

/-- Polynomial orientation test at the two marks. -/
def Straddles (u v : Ray) : Prop := area u.left v.left * area u.right v.right < 0

theorem side {u v : Ray} (hu : u.Valid) (hv : v.Valid) :
    Straddles u v ↔ u.point ≠ v.point ∧ Opposite u.point v.point 0 e := by
  have eq (a b x : V) : area (b-a) (x-a) = area (a-x) (b-x) := by simp [area]; ring
  have scale (a b : V) (c d : ℝ) : area (c • a) (d • b) = c * d * area a b := by
    simp [area]
    ring
  have sign : area (v.point - u.point) (0 - u.point) *
      area (v.point - u.point) (e - u.point) < 0 ↔ Straddles u v := by
    rw [eq u.point v.point 0,eq u.point v.point e,sub_zero,sub_zero,hu.right_eq,hv.right_eq,
      Ray.point,Ray.point,scale,scale,mul_mul_mul_comm]
    have p := hu.pos
    have q := hv.pos
    have r := hu.finite
    have s := hv.finite
    constructor
    · intro h
      exact neg_of_mul_neg_right h (by positivity)
    exact fun h => mul_neg_of_pos_of_neg (by positivity) h
  constructor
  · intro h
    have le := sign.mpr h
    have ne : u.point ≠ v.point := by
      intro e'
      rw [e',sub_self] at le
      simp [area] at le
    exact ⟨ne,(opposite_iff ne).mpr le⟩
  rintro ⟨ne,opp⟩
  exact sign.mp ((opposite_iff ne).mp opp)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRay
