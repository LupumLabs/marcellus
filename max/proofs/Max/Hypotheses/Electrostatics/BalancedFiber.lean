import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A Rolle chain for the balanced pair curve

Write u³ = s/(1-s). The slope dy/dx is -u⁵. Two successive divisions
remove the arbitrary linear terms, leaving a monotone polynomial quotient.
-/

namespace Max.Hypotheses.Electrostatics.Balanced.Fiber

set_option autoImplicit false
noncomputable section

/-- Symmetric pair block in the product chart. -/
structure Block where
  a : ℝ
  b : ℝ
  c : ℝ

def Block.Positive (M : Block) : Prop := 0 < M.a ∧ 0 < M.c ∧ M.b ^ 2 < M.a * M.c

variable (M : Block) (d e k : ℝ) {u : ℝ}

def value (s : ℝ) : ℝ :=
  let x := s ^ (-(2/3 : ℝ))
  let y := (1-s) ^ (-(2/3 : ℝ))
  M.a*x^2 + 2*M.b*x*y + M.c*y^2 + 2*d*x + 2*e*y + k

private def y (u : ℝ) := (1 + u^3) ^ (2/3 : ℝ)
private def x (u : ℝ) := y u / u^2
private def dx (u : ℝ) := -2*x u / (u*(1+u^3))

private theorem coords (h : 0 < u) :
    HasDerivAt x (dx u) u ∧ HasDerivAt y (-u^5 * dx u) u := by
  have hp : 0 < 1+u^3 := by positivity
  have hy : HasDerivAt y (-u^5 * dx u) u := by
    have h₁ := ((hasDerivAt_id' u).pow 3).const_add (1 : ℝ)
    convert! h₁.rpow_const (p := (2/3 : ℝ)) (Or.inl hp.ne') using 1
    simp only [Pi.pow_apply, dx, x, y, Real.rpow_sub_one hp.ne']
    field_simp
    ring
  refine ⟨?_, hy⟩
  convert! hy.div ((hasDerivAt_id' u).pow 2) (pow_ne_zero _ h.ne') using 1
  simp only [Pi.pow_apply, dx, x]
  field_simp
  ring

private def level (u : ℝ) :=
  M.a*x u^2 + 2*M.b*x u*y u + M.c*y u^2 + 2*d*x u + 2*e*y u + k

private def slope (u : ℝ) :=
  M.a*x u + M.b*y u + d - u^5*(M.b*x u + M.c*y u + e)

private def bend (u : ℝ) :=
  dx u * (M.a - 2*M.b*u^5 + M.c*u^10) / (5*u^4) - (M.b*x u + M.c*y u + e)

private def turn (u : ℝ) :=
  (-M.a*(7+8*u^3) + M.b*u^5*(u^3-1) + M.c*u^10*(8+7*u^3)) / u^6

private theorem level_deriv (h : 0 < u) :
    HasDerivAt (level M d e k) (2 * dx u * slope M d e u) u := by
  obtain ⟨hx, hy⟩ := coords h
  convert! ((((((hx.pow 2).const_mul M.a).add ((hx.const_mul (2*M.b)).mul hy)).add
    ((hy.pow 2).const_mul M.c)).add (hx.const_mul (2*d))).add (hy.const_mul (2*e))).add_const k
    using 1
  unfold slope
  ring

private theorem slope_deriv (h : 0 < u) :
    HasDerivAt (slope M d e) (5*u^4 * bend M e u) u := by
  obtain ⟨hx, hy⟩ := coords h
  convert! (((hx.const_mul M.a).add (hy.const_mul M.b)).add_const d).sub
    (((hasDerivAt_id' u).pow 5).mul (((hx.const_mul M.b).add (hy.const_mul M.c)).add_const e))
    using 1
  simp only [Pi.pow_apply, Pi.add_apply, bend]
  field_simp
  ring

private theorem bend_deriv (h : 0 < u) :
    HasDerivAt (bend M e) (-2*x u / (5*(1+u^3)^2) * turn M u) u := by
  obtain ⟨hx, hy⟩ := coords h
  have t := hasDerivAt_id' u
  have hd := (hx.const_mul (-2)).div (t.mul ((t.pow 3).const_add 1))
    (show u * (1 + u^3) ≠ 0 by positivity)
  have hq := (((t.pow 5).const_mul (2*M.b)).const_sub M.a).add ((t.pow 10).const_mul M.c)
  convert! (((hd.mul hq).div ((t.pow 4).const_mul 5) (show 5*u^4 ≠ 0 by positivity))).sub
    (((hx.const_mul M.b).add (hy.const_mul M.c)).add_const e) using 1
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, dx, turn]
  field_simp
  ring

private theorem turn_deriv (h : 0 < u) : HasDerivAt (turn M)
    ((42*M.a+32*M.c*u^10+M.b*u^5 + u^3*(24*M.a+49*M.c*u^10+2*M.b*u^5))/u^7) u := by
  have t := hasDerivAt_id' u
  have p := ((((t.pow 3).const_mul 8).const_add 7).const_mul (-M.a)).add
    (((t.pow 5).const_mul M.b).mul ((t.pow 3).sub_const 1))
  convert! (p.add (((t.pow 10).const_mul M.c).mul (((t.pow 3).const_mul 7).const_add 8))).div
    (t.pow 6) (pow_ne_zero _ h.ne') using 1
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

open Set

private theorem between {f g a : ℝ → ℝ} (h : ∀ t, 0 < t → HasDerivAt f (a t * g t) t)
    (ha : ∀ t, 0 < t → a t ≠ 0) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (he : f p = f q) :
    ∃ t ∈ Ioo p q, g t = 0 := by
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero (f' := fun t => a t * g t) hpq
    (fun t ht => (h t (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
    he (fun t ht => h t (hp.trans ht.1))
  exact ⟨t, ht, (mul_eq_zero.mp hz).resolve_left (ha t (hp.trans ht.1))⟩

private theorem x_pos (h : 0 < u) : 0 < x u := by unfold x y; positivity

private theorem turn_inj (pos : M.Positive) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    turn M p ≠ turn M q := by
  intro eq
  obtain ⟨t, ht, hz⟩ := exists_deriv_eq_zero hpq
    (fun t ht => (turn_deriv M (hp.trans_le ht.1)).continuousAt.continuousWithinAt) eq
  have h := hp.trans ht.1
  rw [(turn_deriv M h).deriv] at hz
  obtain ⟨ha, hc, det⟩ := pos
  have cross : 0 < M.a + 2*M.b*t^5 + M.c*t^10 := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [sq_nonneg (M.a + M.b*t^5), mul_pos (sub_pos.mpr det) (pow_pos h 10)]
  have hct : 0 < M.c*t^10 := by positivity
  have h₁ : 0 < 42*M.a + 32*M.c*t^10 + M.b*t^5 := by linarith
  have h₂ : 0 < 24*M.a + 49*M.c*t^10 + 2*M.b*t^5 := by linarith
  exact (div_pos (add_pos h₁ (mul_pos (pow_pos h 3) h₂)) (pow_pos h 7)).ne' hz

private theorem no_five (pos : M.Positive) {p q r s t : ℝ}
    (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (h₁ : level M d e k p = level M d e k q) (h₂ : level M d e k q = level M d e k r)
    (h₃ : level M d e k r = level M d e k s) (h₄ : level M d e k s = level M d e k t) : False := by
  have one := @between (level M d e k) (slope M d e) (fun u => 2 * dx u)
    (fun _ => level_deriv M d e k) (fun u h => by have := x_pos h; unfold dx; positivity)
  have two := @between (slope M d e) (bend M e) (fun u => 5*u^4)
    (fun _ => slope_deriv M d e) (fun _ _ => by positivity)
  have three := @between (bend M e) (turn M) (fun u => -2*x u / (5*(1+u^3)^2))
    (fun _ => bend_deriv M e) (fun u h => by have := x_pos h; positivity)
  obtain ⟨a, ha, za⟩ := one hp hpq h₁
  obtain ⟨b, hb, zb⟩ := one (hp.trans hpq) hqr h₂
  obtain ⟨c, hc, zc⟩ := one (by linarith) hrs h₃
  obtain ⟨f, hf, zf⟩ := one (by linarith) hst h₄
  obtain ⟨g, hg, zg⟩ := two (hp.trans ha.1) (ha.2.trans hb.1) (za.trans zb.symm)
  obtain ⟨i, hi, zi⟩ := two (by linarith [hb.1]) (hb.2.trans hc.1) (zb.trans zc.symm)
  obtain ⟨j, hj, zj⟩ := two (by linarith [hc.1]) (hc.2.trans hf.1) (zc.trans zf.symm)
  obtain ⟨l, hl, zl⟩ := three (by linarith [ha.1,hg.1]) (hg.2.trans hi.1) (zg.trans zi.symm)
  obtain ⟨n, hn, zn⟩ := three (by linarith [hb.1,hi.1]) (hi.2.trans hj.1) (zi.trans zj.symm)
  exact turn_inj M pos (by linarith [ha.1,hg.1,hl.1]) (hl.2.trans hn.1) (zl.trans zn.symm)

private def param (s : ℝ) := (s/(1-s)) ^ (1/3 : ℝ)

private theorem param_pos {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) : 0 < param s :=
  Real.rpow_pos_of_pos (div_pos h.1 (sub_pos.mpr h.2)) _

private theorem param_lt {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : s < t) : param s < param t := by
  apply Real.rpow_lt_rpow (div_pos hs.1 (sub_pos.mpr hs.2)).le _ (by norm_num)
  rw [div_lt_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)]
  linarith

private theorem chart {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) :
    level M d e k (param s) = value M d e k s := by
  have hs := h.1
  have hh := sub_pos.mpr h.2
  have hp := (div_pos hs hh).le
  have hc : 1 + param s^3 = 1 / (1-s) := by
    rw [param, ← Real.rpow_mul_natCast hp]
    norm_num
    field_simp
    ring
  have hy : y (param s) = (1-s) ^ (-(2/3 : ℝ)) := by
    rw [y, hc, Real.div_rpow zero_le_one hh.le, Real.one_rpow, one_div, Real.rpow_neg hh.le]
  have hx : x (param s) = s ^ (-(2/3 : ℝ)) := by
    rw [x, hy, param, ← Real.rpow_mul_natCast hp, show (1/3:ℝ)*↑(2:ℕ) = 2/3 by norm_num,
      Real.div_rpow hs.le hh.le, Real.rpow_neg hh.le, Real.rpow_neg hs.le]
    field_simp
  simp only [level, hx, hy, value]

/-- Five ordered points in the open chart cannot have the same height. -/
theorem four_roots (pos : M.Positive) {p q r s t z : ℝ}
    (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (ht : t < 1)
    (h₁ : value M d e k p = z) (h₂ : value M d e k q = z) (h₃ : value M d e k r = z)
    (h₄ : value M d e k s = z) (h₅ : value M d e k t = z) : False := by
  have P : p ∈ Ioo (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have Q : q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have R : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have S : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have T : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ht⟩
  apply no_five M d e k pos (param_pos P) (param_lt P Q hpq) (param_lt Q R hqr)
    (param_lt R S hrs) (param_lt S T hst)
  all_goals simp only [chart M d e k P, chart M d e k Q, chart M d e k R,
    chart M d e k S, chart M d e k T, h₁, h₂, h₃, h₄, h₅]

open Filter Topology

/-- Clearing u⁴ at the left endpoint avoids a separate limit at infinity. -/
private theorem left_high (pos : M.Positive) {p : ℝ} (hp : 0 < p) (z : ℝ) :
    ∃ a ∈ Ioo 0 p, z < level M d e k a := by
  let g (u : ℝ) := M.a*y u^2 + 2*M.b*y u^2*u^2 + M.c*y u^2*u^4 +
    2*d*y u*u^2 + 2*e*y u*u^4 + (k-z)*u^4
  have hy : ContinuousAt y 0 := by
    unfold y
    fun_prop (disch := norm_num)
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have hg0 : 0 < g 0 := by simpa [g, y] using pos.1
  have hl : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < g a :=
    (hg.eventually (lt_mem_nhds hg0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hga⟩ := ((eventually_iff.mpr (Ioo_mem_nhdsGT hp)).and hl).exists
  have h := ha.1
  have eq : g a = (level M d e k a - z) * a^4 := by
    unfold g level x
    field_simp
    ring
  rw [eq] at hga
  exact ⟨a, ha, sub_pos.mp (pos_of_mul_pos_left hga (by positivity))⟩

/-- Three sublevel samples cannot be separated by two strict gaps.
The intermediate level also handles isolated points of contact. -/
theorem two_intervals (pos : M.Positive) {p q r s t z : ℝ}
    (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (ht : t < 1)
    (h₁ : value M d e k p ≤ z) (h₂ : z < value M d e k q) (h₃ : value M d e k r ≤ z)
    (h₄ : z < value M d e k s) (h₅ : value M d e k t ≤ z) : False := by
  have P : p ∈ Ioo (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have Q : q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have R : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have S : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have T : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ht⟩
  obtain ⟨l, hz, hl⟩ := exists_between (lt_min h₂ h₄)
  obtain ⟨a, ha, high⟩ := left_high M d e k pos (param_pos P) l
  have cont {i j : ℝ} (hi : 0 < i) : ContinuousOn (level M d e k) (Icc i j) :=
    fun _ hy => (level_deriv M d e k (hi.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨b, hb, zb⟩ := intermediate_value_Ioo' ha.2.le (cont ha.1)
    (show l ∈ _ from ⟨by rw [chart M d e k P]; exact h₁.trans_lt hz, high⟩)
  obtain ⟨c, hc, zc⟩ := intermediate_value_Ioo (param_lt P Q hpq).le (cont (param_pos P))
    (show l ∈ _ from ⟨by rw [chart M d e k P]; exact h₁.trans_lt hz,
      by rw [chart M d e k Q]; exact (lt_min_iff.mp hl).1⟩)
  obtain ⟨f, hf, zf⟩ := intermediate_value_Ioo' (param_lt Q R hqr).le (cont (param_pos Q))
    (show l ∈ _ from ⟨by rw [chart M d e k R]; exact h₃.trans_lt hz,
      by rw [chart M d e k Q]; exact (lt_min_iff.mp hl).1⟩)
  obtain ⟨g, hg, zg⟩ := intermediate_value_Ioo (param_lt R S hrs).le (cont (param_pos R))
    (show l ∈ _ from ⟨by rw [chart M d e k R]; exact h₃.trans_lt hz,
      by rw [chart M d e k S]; exact (lt_min_iff.mp hl).2⟩)
  obtain ⟨i, hi, zi⟩ := intermediate_value_Ioo' (param_lt S T hst).le (cont (param_pos S))
    (show l ∈ _ from ⟨by rw [chart M d e k T]; exact h₅.trans_lt hz,
      by rw [chart M d e k S]; exact (lt_min_iff.mp hl).2⟩)
  exact no_five M d e k pos (ha.1.trans hb.1) (hb.2.trans hc.1) (hc.2.trans hf.1)
    (hf.2.trans hg.1) (hg.2.trans hi.1) (zb.trans zc.symm) (zc.trans zf.symm)
    (zf.trans zg.symm) (zg.trans zi.symm)

end
end Max.Hypotheses.Electrostatics.Balanced.Fiber
