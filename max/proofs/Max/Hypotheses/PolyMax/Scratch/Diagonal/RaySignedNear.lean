import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPair

/-! # A translated pair at the inner scale

Expand the force difference only once, around one of the endpoints.
The two first-order errors cost the endpoint separation multiplied
by the larger displacement from the anchor. This remains valid for
equal endpoint distances and actual coincident sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedNear

open RaySignedPair RayCrossover RayEuler
set_option autoImplicit false
noncomputable section

variable {x c a b : Space} {r d e : ℝ}

def err (s : ℝ) (x c a b : Space) :=
  response s x a b (x-c) - (-3:ℝ) • change s x a b

theorem reverse (s : ℝ) (x c a b : Space) : ‖err s x c a b‖ = ‖err s x c b a‖ := by
  rw [← norm_neg (err s x c b a)]
  congr 1
  simp only [err,response,sub_apply,change,smul_sub]
  abel

theorem local_rate (rp : 0 < r) (dp : 0 ≤ d) (h : d ≤ 8*r)
    (ok : tail r d ≤ e) : d ≤ 64 * e * r := by
  rcases le_total d r with hi|hi
  · rw [small rp dp hi,div_le_iff₀ rp] at ok
    linarith only [dp,ok]
  have pos := rp.trans_le hi
  have ep := (RayCrossover.nonneg rp.le dp).trans ok
  rw [← RayCrossover.flip,small pos rp.le hi,div_le_iff₀ pos] at ok
  linarith only [ok,h,mul_le_mul_of_nonneg_left h ep]

theorem expand (s : ℝ) (x c a b : Space) :
    err s x c a b = RayDipoleTerm.error s (x-a) (x-b) + response s x a b (b-c) := by
  have eq (p : Space) : jac s x p (x-c) =
      (-2:ℝ) • force s x p + jac s x p (p-c) := by
    rw [force,jac,← RayLog.euler,← map_add,sub_add_sub_cancel]
  simp only [err,response,sub_apply,eq,change]
  rw [RayDipoleTerm.error,show x-b-(x-a) = (a-c)-(b-c) by abel,
    map_sub (Conditioned.WeakSite.derivative s (x-a)) (a-c) (b-c)]
  unfold force jac
  module

theorem ordered (s : ℝ) (rp : 0 < dist x c) (le : dist x c ≤ dist x b)
    (e0 : 0 ≤ e) (ord : dist x b ≤ dist x a)
    (ua : dist c a ≤ 64 * e * dist x c) (ub : dist c b ≤ 64 * e * dist x c) :
    ‖err s x c a b‖ ≤ 131072 * e * size s a b (dist x c) := by
  have near : dist x c ≤ radius x a b := le_min (le.trans ord) le
  have low : dist a b / dist x b ≤ 128 * e := by
    rw [div_le_iff₀ (rp.trans_le le)]
    linarith only [ua,ub,dist_triangle a c b,dist_comm a c,mul_le_mul_of_nonneg_left le e0]
  have delta : ‖b-c‖ / dist x c ≤ 64 * e := by
    rwa [← dist_eq_norm,dist_comm,div_le_iff₀ rp]
  have small := RayDipoleTerm.small s (w := x-b) (z := x-a)
    (by rw [← dist_eq_norm]; exact rp.trans_le le) (by rwa [← dist_eq_norm,← dist_eq_norm])
  rw [show x-a-(x-b) = b-a by abel,← dist_eq_norm,dist_comm b a,← dist_eq_norm] at small
  have pos := RaySignedPair.nonneg s a b _ rp.le
  have step := (action s rp near (b-c)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left delta (by norm_num)) pos)
  have rem := small.trans (mul_le_mul (mul_le_mul_of_nonneg_left low (by norm_num))
    (mono s a b rp le) (by positivity) (by positivity))
  rw [expand]
  apply (norm_add_le ..).trans
  linarith only [rem,step,mul_nonneg e0 pos]

theorem crude (s : ℝ) (rp : 0 < dist x c) (near : dist x c ≤ dist x a) :
    ‖jac s x a (x-c) - (-3:ℝ) • force s x a‖ ≤ 7 * (|s| / dist x c ^ 2) := by
  have p := rp.trans_le near
  have z := sub_ne_zero.mpr (dist_pos.mp p)
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,force,Conditioned.WeakSite.norm_source s z,← dist_eq_norm]
  have ja := RayEuler.norm_le (dist_pos.mp p) s (x-c)
  rw [mass,← dist_eq_norm] at ja
  have bd : |s| / dist x a ^ 3 * dist x c ≤ |s| / dist x c ^ 2 := by
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg s)
      (by positivity) (pow_le_pow_left₀ rp.le near 3)) rp.le).trans_eq
    field_simp
  rw [show |(-3:ℝ)| = 3 by norm_num]
  linarith only [ja,bd,div_le_div_of_nonneg_left (abs_nonneg s) (pow_pos rp 2)
    (pow_le_pow_left₀ rp.le near 2)]

theorem major (s : ℝ) (rp : 0 < dist x c) (near : dist x c ≤ radius x a b)
    (e0 : 0 ≤ e) (big : dist x c ≤ 2 * e * dist a b) :
    ‖err s x c a b‖ ≤ 131072 * e * size s a b (dist x c) := by
  have cut : |s| / dist x c ^ 2 ≤ 2 * e * size s a b (dist x c) := by
    rw [size]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left big (abs_nonneg s)]
  rw [err,response,sub_apply,change,smul_sub,sub_sub_sub_comm]
  apply (norm_sub_le ..).trans
  linarith only [crude s rp (near.trans (min_le_left ..)),
    crude s rp (near.trans (min_le_right ..)),cut,mul_nonneg e0 (nonneg s a b _ rp.le)]

theorem charges (rp : 0 < r) (da : dist c a ≤ 4 * r)
    (db : 8 * r < dist c b) (hb : tail r (dist c b) ≤ e) :
    r ≤ 2 * e * dist a b := by
  have p : 0 < dist c b := by linarith only [db,rp]
  have ep := (RayCrossover.nonneg rp.le p.le).trans hb
  rw [← RayCrossover.flip,RayCrossover.small p rp.le (by linarith),div_le_iff₀ p] at hb
  have big : dist c b ≤ 2 * dist a b := by
    linarith only [dist_triangle c a b,db,da]
  linarith only [hb,mul_le_mul_of_nonneg_left big ep]

theorem inner (s : ℝ) (rp : 0 < dist x c) (near : dist x c ≤ radius x a b)
    (one : radius c a b ≤ 4 * dist x c) (ha : tail (dist x c) (dist c a) ≤ e)
    (hb : tail (dist x c) (dist c b) ≤ e) :
    ‖err s x c a b‖ ≤ 131072 * e * size s a b (dist x c) := by
  have e0 := (RayCrossover.nonneg rp.le dist_nonneg).trans ha
  rcases le_or_gt (dist c a) (8 * dist x c) with da | da
  · rcases le_or_gt (dist c b) (8 * dist x c) with db | db
    · have ua := local_rate rp dist_nonneg da ha
      have ub := local_rate rp dist_nonneg db hb
      rcases le_total (dist x b) (dist x a) with ord | ord
      · exact ordered s rp (near.trans (min_le_right ..)) e0 ord ua ub
      rw [reverse,size,dist_comm a b]
      exact ordered s rp (near.trans (min_le_left ..)) e0 ord ub ua
    have lo := (min_le_iff.mp one).resolve_right (by linarith only [db,rp])
    exact major s rp near e0 (charges rp lo db hb)
  have lo := (min_le_iff.mp one).resolve_left (by linarith only [da,rp])
  exact major s rp near e0 (by rw [dist_comm a b]; exact charges rp lo da ha)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedNear
