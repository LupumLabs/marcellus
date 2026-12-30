import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentInner

/-! # Exterior responses throughout a comparison ball

An exterior derivative of order k+1 pays the fixed exterior slope
times a universal coefficient and the k-th power of the ratio
gap / distance to the centre. The same estimate applies on the
entire half-gap ball and to a pair with widely separated endpoints.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentOuter

open RayMomentBase RaySignedPlan RaySignedPair RaySignedCloud RayCrossover RaySplit
open RayMomentInner Finset

set_option autoImplicit false
noncomputable section

variable {n l k j : ℕ} {p : Fin n → Space} {x y c : Space} {s : Finset (Fin n)}
  {r d t ε C : ℝ} {i : Fin n}

def Far (p : Fin n → Space) (x c : Space) (s : Finset (Fin n)) (ε : ℝ) :=
  ∀ i ∈ sᶜ, dist x c ≤ ε * dist c (p i)

theorem ratio (h : Quiet p x c s ε) : Far p x c s ε := by
  intro i hi
  have f := h.1.far i hi
  have dp : 0 < dist c (p i) := by linarith only [f,h.1.pos]
  have ok := h.2.2.2 i
  rwa [← RayCrossover.flip,small dp h.1.pos.le (by linarith only [h.1.pos,f]),
    div_le_iff₀ dp] at ok

theorem coarse (h : Layout p x c s) : Far p x c s 1 := by
  intro i hi
  linarith only [h.far i hi,h.pos]

theorem away (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2) (hi : i ∈ sᶜ) :
    dist c (p i) / 2 ≤ ‖y-p i‖ := by
  rw [← dist_eq_norm]
  linarith only [h.far i hi,hy,h.pos,dist_triangle c x y,dist_comm c x,dist_triangle c y (p i)]

theorem resize (k : ℕ) (hj : j ≤ 4) (rp : 0 < r) (dp : 0 < d)
    (cp : 0 < C) (tp : 0 ≤ t) (hf : r ≤ ε*d) :
    r^k * (C*t/(d/2)^(k+j)) ≤ 2^(k+4)*C*ε^k * (t/d^j) := by
  have h := pow_le_pow_left₀ rp.le hf k
  have ep : 0 ≤ ε := nonneg_of_mul_nonneg_left (rp.le.trans hf) dp
  calc
    _ ≤ (ε*d)^k * (C*t/(d/2)^(k+j)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2^(k+j)*C*ε^k * (t/d^j) := by
      rw [div_pow,mul_pow,pow_add d k]
      field_simp
    _ ≤ _ := by gcongr; norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Space → E}

theorem single (b : Bounds K (k+3) C) (h : Layout p x c s)
    (hy : dist x y ≤ dist x c / 2) (far : Far p x c s ε) (hi : i ∈ sᶜ) :
    dist x c^k * ‖K (y-p i)‖ ≤ 2^(k+4)*C*ε^k * (1/dist c (p i)^3) := by
  have dp : 0 < dist c (p i) := by linarith only [h.pos,h.far i hi]
  refine le_trans ?_ (resize k (by decide) h.pos dp (zero_lt_one.trans_le b.one)
    (by norm_num) (far i hi))
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (b.value (half_pos dp) _ (away h hy hi)) (by positivity)

theorem transfer (b : Bounds K (k+3) C) (h : Layout p x c s)
    (hy : dist x y ≤ dist x c / 2) (far : Far p x c s ε)
    (a : Plan n l) {i : Fin l} (hi : i ∈ (inner a s)ᶜ) :
    dist x c^k * ‖K (y-p (a.left i))-K (y-p (a.right i))‖ ≤
    2^(k+4)*C*ε^k * (dist (p (a.left i)) (p (a.right i)) /
      radius c (p (a.left i)) (p (a.right i)) ^ 4) := by
  have no : a.left i ∈ sᶜ ∧ a.right i ∈ sᶜ := by
    simpa only [RaySignedCloud.inner,mem_compl,mem_filter,mem_univ,true_and,not_or] using hi
  let d := radius c (p (a.left i)) (p (a.right i))
  have left : d ≤ dist c (p (a.left i)) := min_le_left ..
  have right : d ≤ dist c (p (a.right i)) := min_le_right ..
  have dp : 0 < d := lt_trans (mul_pos (by norm_num) h.pos)
    (lt_min (h.far _ no.1) (h.far _ no.2))
  have f : dist x c ≤ ε*d := by
    rcases le_total (dist c (p (a.left i))) (dist c (p (a.right i))) with u|u
    · rw [show d = _ from min_eq_left u]
      exact far _ no.1
    rw [show d = _ from min_eq_right u]
    exact far _ no.2
  have le := b.difference (half_pos dp) _ _
    ((div_le_div_of_nonneg_right left (by norm_num)).trans (away h hy no.1))
    ((div_le_div_of_nonneg_right right (by norm_num)).trans (away h hy no.2))
  rw [show y-p (a.left i)-(y-p (a.right i)) = p (a.right i)-p (a.left i) by abel,
    ← dist_eq_norm (p (a.right i)),dist_comm (p (a.right i))] at le
  exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ dist x c^k)).trans
    (resize k (le_refl 4) h.pos dp (zero_lt_one.trans_le b.one) dist_nonneg f)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentOuter
