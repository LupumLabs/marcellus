import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvin

/-! # A level-independent exterior restriction for the one-near problem

Give each inverted site the squared distance deficit
from the boundary circle times its transformed strength. These coefficients
vanish at the three negative labels and at every axial positive label. They
are independent of the varying charge −C. Their inverse-cube sum at every
possible exterior maximum strictly exceeds the original pole strength.

Along each ray from the circle centre this test decreases in the exterior.
It bounds the radius of all feasible points at once. Taking a separate upper
bound for each term gives a strength threshold above which the whole side is
empty, with arbitrary negative strengths and arbitrary far source positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinCap

open Challenge Electrostatics Lone Finset Ridge RidgeFar RidgeKelvinMap RidgeKelvinDisk RidgeKelvin
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v e X Y O : Space} {b C R : ℝ} {w : ℝ × Space}

/-- Coefficients on a disk with pole at its boundary. -/
def atom (p : Fin n → Space) (q : Fin n → ℝ) (i k : Fin n) (e : Space) (j : Fin n) :=
  (radius (p k) (p i) e ^ 2 - dist (sites p k j) (center (p k) (p i) e) ^ 2) *
    load p q k 0 j

/-- A necessary lower bound on this function selects feasible exterior points. -/
def cap (p : Fin n → Space) (q : Fin n → ℝ) (i k : Fin n) (e Y : Space) :=
  ∑ j, atom p q i k e j / dist Y (sites p k j) ^ 3

/-- A uniform upper bound, using the distance of each source from the boundary.
Boundary labels have numerator zero and contribute zero. -/
def threshold (p : Fin n → Space) (q : Fin n → ℝ) (i k : Fin n) (e : Space) :=
  ∑ j, atom p q i k e j /
    (radius (p k) (p i) e - dist (sites p k j) (center (p k) (p i) e)) ^ 3

theorem support (s : Single p q i l k v e b) (j : Fin n) :
    dist (sites p k j) (center (p k) (p i) e) ≤ radius (p k) (p i) e ∧
      0 ≤ atom p q i k e j := by
  obtain ⟨_, _, _, mark, far⟩ := configuration s zero_lt_one
  by_cases hj : j = i ∨ j = l ∨ j = k
  · have eq := (mark j hj).2
    exact ⟨eq.le, by rw [atom, eq, sub_self, zero_mul]⟩
  simp only [not_or] at hj
  obtain ⟨pos, le⟩ := far j hj.1 hj.2.1 hj.2.2
  rw [load, if_neg hj.2.2] at pos
  rw [atom, load, if_neg hj.2.2]
  exact ⟨le, mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg le 2)) pos.le⟩

private theorem mass_eq (p : Fin n → Space) (q : Fin n → ℝ) (i k : Fin n)
    (e Y : Space) (C : ℝ) :
    cap p q i k e Y =
      ∑ j, (radius (p k) (p i) e ^ 2 - dist (sites p k j) (center (p k) (p i) e) ^ 2) *
        weight (sites p k) (load p q k C) Y j := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · rw [hj, atom, sites_pole, radius, sub_self, zero_mul, zero_div, zero_mul]
  rw [atom, weight, load, load, if_neg hj, if_neg hj, mul_div_assoc]

/-- The disk moment is a strict necessary inequality, uniform in C. -/
theorem necessary (s : Single p q i l k v e b) (hw : w ∈ graph p q i k v e b) :
    q k < cap p q i k e w.2 := by
  obtain ⟨hc, out, h, eq⟩ := hw
  obtain ⟨hr, _, level, _, _⟩ := configuration s hc
  have he := mem_iff.mp h.1
  have mass := ((Offplane.crest_iff s.unit level h.2.1 he.1).mp h.2.2).1
  have moment := Dual.moment he (center (p k) (p i) e)
  change Kelvin.potential _ _ _ = _ at eq
  have slack := mul_pos_of_neg_of_neg mass
    (sub_neg.mpr (pow_lt_pow_left₀ out hr.le (by decide : 2 ≠ 0)))
  rw [mass_eq p q i k e w.2 w.1]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, moment, eq]
  linarith only [slack]

private theorem distance (s : Single p q i l k v e b)
    (out : radius (p k) (p i) e < dist Y (center (p k) (p i) e)) (j : Fin n) :
    dist Y (center (p k) (p i) e) - radius (p k) (p i) e ≤ dist Y (sites p k j) ∧
      radius (p k) (p i) e - dist (sites p k j) (center (p k) (p i) e) < dist Y (sites p k j) := by
  have tri := dist_triangle Y (sites p k j) (center (p k) (p i) e)
  have le := (support s j).1
  constructor <;> linarith

/-- A cubic radial cap common to every transformed strength. -/
theorem radial (s : Single p q i l k v e b) (hw : w ∈ graph p q i k v e b) :
    q k * (dist w.2 (center (p k) (p i) e) - radius (p k) (p i) e) ^ 3 <
      ∑ j, atom p q i k e j := by
  have out := hw.2.1
  have pos := pow_pos (sub_pos.mpr out) 3
  rw [← lt_div_iff₀ pos, sum_div]
  refine (necessary s hw).trans_le (sum_le_sum fun j _ => ?_)
  exact div_le_div_of_nonneg_left (support s j).2 pos
    (pow_le_pow_left₀ (sub_pos.mpr out).le (distance s out j).1 3)

private theorem farther (x y z : Space) (t : ℝ)
    (ht : 1 ≤ t) (hz : dist z x < dist y x) :
    dist y z ≤ dist (x + t • (y - x)) z := by
  have hsq := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hz
  have inc := mul_le_mul_of_nonneg_right ht (sq_nonneg (dist y x))
  have nonneg : 0 ≤ (t - 1) * (t * dist y x ^ 2 - dist z x ^ 2 + dist y z ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ht) (by linarith [sq_nonneg (dist y z)])
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right y z x,
    show x + t • (y - x) - z = t • (y - x) - (z - x) by abel, norm_sub_sq_real,
    norm_sub_sq_real (t • (y - x)), real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right y z x,
    norm_sub_sq_real (y - x)] at nonneg
  linarith only [nonneg]

/-- The cap decreases along each exterior ray. -/
theorem ray (s : Single p q i l k v e b) (out : radius (p k) (p i) e <
    dist Y (center (p k) (p i) e)) {t : ℝ} (ht : 1 ≤ t) :
    let O := center (p k) (p i) e
    cap p q i k e (O + t • (Y - O)) ≤ cap p q i k e Y := by
  refine sum_le_sum fun j _ => ?_
  have inc := farther _ _ _ t ht ((support s j).1.trans_lt out)
  have pos := (sub_pos.mpr out).trans_le (distance s out j).1
  exact div_le_div_of_nonneg_left (support s j).2 (pow_pos pos 3) (pow_le_pow_left₀ pos.le inc 3)

/-- An explicit threshold depending only on the geometry and the far charges. -/
theorem upper (s : Single p q i l k v e b) (out : radius (p k) (p i) e <
    dist Y (center (p k) (p i) e)) : cap p q i k e Y ≤ threshold p q i k e := by
  refine sum_le_sum fun j _ => ?_
  rcases (support s j).1.eq_or_lt with eq | lt
  · simp only [atom, eq, sub_self, zero_mul, zero_div, le_refl]
  exact div_le_div_of_nonneg_left (support s j).2 (pow_pos (sub_pos.mpr lt) 3)
    (pow_le_pow_left₀ (sub_pos.mpr lt).le (distance s out j).2.le 3)

/-- The one-near region is empty for pole strengths at or above the threshold. -/
theorem empty (s : Single p q i l k v e b) (big : threshold p q i k e ≤ q k) :
    {X ∈ side p i e | Maximum p q v b X} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro X hx
  have hw : entry p q k X ∈ graph p q i k v e b := by
    rw [← graph_image s]
    exact Set.mem_image_of_mem _ hx
  exact (necessary s hw).not_ge ((upper s hw.2.1).trans big)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinCap
