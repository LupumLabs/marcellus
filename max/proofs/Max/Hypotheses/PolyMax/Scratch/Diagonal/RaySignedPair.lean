import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedError

/-! # Exact distance weights for one transported pair

The two endpoint distances are compared after moving the observation.
The force and linear response use precisely one distance denominator.
The exterior test gains one more inverse distance on the response.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPair

open Conditioned.WeakSite RayEuler RayCrossover
set_option autoImplicit false
noncomputable section

variable {x c a b v : Space} {r d e : ℝ}

def radius (x a b : Space) := min (dist x a) (dist x b)
def size (s : ℝ) (a b : Space) (r : ℝ) := |s| * dist a b / r^3
def change (s : ℝ) (x a b : Space) := force s x a - force s x b
def response (s : ℝ) (x a b : Space) := jac s x a - jac s x b

theorem nonneg (s : ℝ) (a b : Space) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ size s a b r := by
  unfold size
  positivity

theorem mono (s : ℝ) (a b : Space) (rp : 0 < r) (h : r ≤ d) : size s a b d ≤ size s a b r :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ rp.le h 3)

theorem pair (s : ℝ) (rp : 0 < r) (h : r ≤ radius x a b) :
    ‖change s x a b‖ ≤ 8 * size s a b r ∧
      ‖response s x a b‖ * r ≤ 24 * size s a b r := by
  have ha := dist_pos.mp (rp.trans_le (h.trans (min_le_left ..)))
  have hb := dist_pos.mp (rp.trans_le (h.trans (min_le_right ..)))
  have low := mono s a b rp h
  refine ⟨(RaySignedError.pair
    (v := 0) ha hb s (by rw [norm_zero]; exact rp.le.trans h)).1.trans
    (mul_le_mul_of_nonneg_left low (by norm_num)),RaySignedMenu.norm_bound rp ?_⟩
  intro v hv
  exact (RaySignedError.pair ha hb s (hv.trans h)).2.trans
    (mul_le_mul_of_nonneg_left low (by norm_num))

theorem action (s : ℝ) (rp : 0 < r) (h : r ≤ radius x a b) (v : Space) :
    ‖response s x a b v‖ ≤ 24 * (‖v‖/r) * size s a b r := by
  apply ((response s x a b).le_opNorm v).trans
  apply (mul_le_mul_of_nonneg_right ((le_div_iff₀ rp).mpr (pair s rp h).2)
    (norm_nonneg v)).trans_eq
  ring

theorem both_far (s : ℝ) (rp : 0 < dist x c) (far : 4 * dist x c < radius c a b)
    (cost : tail (dist x c) (radius c a b) ≤ e) :
    let w := size s a b (radius c a b)
    ‖change s x a b‖ ≤ 64 * w ∧
    ∀ v, ‖v‖ ≤ dist x c → ‖response s x a b v‖ ≤ 384 * e * w := by
  have dp : 0 < radius c a b := by linarith
  have hp : 0 < radius c a b / 2 := by positivity
  have ha : radius c a b / 2 ≤ radius x a b := by
    apply le_min
    · linarith only [rp,far,dist_triangle c x a,dist_comm c x,
        show radius c a b ≤ dist c a from min_le_left ..]
    linarith only [rp,far,dist_triangle c x b,dist_comm c x,
      show radius c a b ≤ dist c b from min_le_right ..]
  have eq : size s a b (radius c a b / 2) = 8 * size s a b (radius c a b) := by
    rw [size,size,div_pow]
    ring
  have lo := (pair s hp ha).1
  rw [eq] at lo
  refine ⟨by linarith only [lo],fun v small => ?_⟩
  rw [← RayCrossover.flip,RayCrossover.small dp rp.le (by linarith)] at cost
  have bnd : ‖v‖ / (radius c a b / 2) ≤ 2 * e := by
    rw [div_div_eq_mul_div]
    linarith only [cost,div_le_div_of_nonneg_right small dp.le,
      show ‖v‖ * 2 / radius c a b = 2 * (‖v‖ / radius c a b) by ring]
  apply (action s hp ha v).trans
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right bnd (nonneg s a b _ dp.le)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPair
