import Max.Hypotheses.PolyMax.Annulus.Dominant
import Max.Hypotheses.PolyMax.Annulus.Duo.Lower
import Max.Hypotheses.PolyMax.Annulus.Duo.Peer
import Max.Hypotheses.PolyMax.Annulus.Duo.Transfer

/-! # Weak sites in the field of two strong sources

A weak ball stays away from the zero for the relative sign, so the field
of the two strong sources is bounded below there at the scale of the
stronger one. Each weak ball is then a background ball at the squared
scale, and the one-site analysis applies. The margin of the wide class
suffices for this, so the second charge may be as strong as the first
when the signs agree.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Electrostatics Finset Metric Conditioned.WeakSite Sheet

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b i : Fin n} {M : ℝ} {x : Space}

private theorem off_of_far {y : Space} {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (far : R ≤ c * dist x y) : 0 < dist x y :=
  (mul_pos_iff_of_pos_left hc).mp (hR.trans_le far)

namespace Wide

variable (h : Wide p q a b M)

include h

/-- Unsigned inverse powers over weak labels, with all distances compared to one scale. -/
theorem weak_sum {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (far : ∀ j ∈ T, R ≤ c * dist x (p j)) (k : ℕ) :
    ∑ j ∈ T, |q j| / dist x (p j)^k ≤ |q a| / M^47 * (c / R)^k := by
  have hm := h.pos
  have card : (T.card : ℝ) ≤ M :=
    le_trans (by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin n)) h.size
  have each (j) (hj : j ∈ T) : |q j| / dist x (p j)^k ≤ |q a| / M^48 * (c / R)^k := by
    have d := off_of_far hR hc (far j hj)
    have w : |q j| ≤ |q a| / M^48 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h.weak j (sub j hj).1 (sub j hj).2]
    have inv : 1 / dist x (p j)^k ≤ (c / R)^k := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ hR.le (far j hj) k
    calc
      _ = |q j| * (1 / dist x (p j)^k) := by ring
      _ ≤ _ := mul_le_mul w inv (by positivity) (by positivity)
  apply (sum_le_sum each).trans
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ M * (|q a| / M^48 * (c / R)^k) := by gcongr
    _ = _ := by field_simp

theorem weak_field {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (far : ∀ j ∈ T, R ≤ c * dist x (p j)) :
    ‖∑ j ∈ T, source (q j) (x - p j)‖ ≤ |q a| / M^47 * (c / R)^2 := by
  apply (norm_sum_le _ _).trans
  refine le_trans (sum_le_sum fun j hj => le_of_eq ?_) (h.weak_sum sub hR hc far 2)
  rw [norm_source _ (sub_ne_zero.mpr (dist_pos.mp (off_of_far hR hc (far j hj)))), dist_eq_norm]

theorem weak_slope {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (far : ∀ j ∈ T, R ≤ c * dist x (p j)) (w : Space) :
    ‖∑ j ∈ T, derivative (q j) (x - p j) w‖ ≤ 4 * (|q a| / M^47 * (c / R)^3 * ‖w‖) := by
  apply (norm_sum_le _ _).trans
  have each (j) (hj : j ∈ T) :
      ‖derivative (q j) (x - p j) w‖ ≤ |q j| / dist x (p j)^3 * (4 * ‖w‖) := by
    have d := derivative_upper (q j)
      (sub_ne_zero.mpr (dist_pos.mp (off_of_far hR hc (far j hj)))) w
    rw [← dist_eq_norm] at d
    linarith only [d]
  apply (sum_le_sum each).trans
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (h.weak_sum sub hR hc far 3) (by positivity)).trans_eq
    (by ring)

/-- The other sites keep their distance from a weak ball. -/
theorem ball_off (hx : x ∈ closedBall (p i) (1/(2*M))) (j : Fin n) (hj : j ≠ i) :
    3/M ≤ dist x (p j) := by
  have hm := h.pos
  have t := mul_le_mul_of_nonneg_left (dist_triangle (p i) x (p j)) hm.le
  have c := mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) hm.le
  rw [show M * (1/(2*M)) = 1/2 by field_simp] at c
  rw [dist_comm (p i) x] at t
  rw [div_le_iff₀ hm]
  linarith only [t, c, h.sep i j hj.symm]

/-- A weak ball stays within reach of every site. -/
theorem ball_reach (hx : x ∈ closedBall (p i) (1/(2*M))) (j : Fin n) :
    dist x (p j) ≤ 5/4 * M := by
  have hm := h.pos
  have half : 1/(2*M) ≤ 1/4 * M := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h.large]
  linarith only [dist_triangle x (p i) (p j), mem_closedBall.mp hx, half, h.diam i j]

/-- In a weak ball a lower bound on the field of the two strong sources
survives the weak sources, at the fourth power of the bound. -/
theorem target_of_pair (hi : i ≠ a) (hib : i ≠ b) (hx : x ∈ closedBall (p i) (1/(2*M)))
    (pair : 1/(27*M^3) * (|q a| / ‖x - p a‖^2) ≤
      ‖source (q a) (x - p a) + source (q b) (x - p b)‖) :
    |q a| / (M^2)^4 ≤ ‖target p q i x‖ := by
  have hm := h.pos
  have qa := abs_pos.mpr h.leading
  let T := ((univ.erase i).erase a).erase b
  have ma : a ∈ univ.erase i := mem_erase.mpr ⟨hi.symm, mem_univ a⟩
  have mb : b ∈ (univ.erase i).erase a :=
    mem_erase.mpr ⟨h.distinct.symm, mem_erase.mpr ⟨hib.symm, mem_univ b⟩⟩
  have eq : target p q i x = -((source (q a) (x - p a) + source (q b) (x - p b)) +
      ∑ j ∈ T, source (q j) (x - p j)) := by
    rw [target, ← add_sum_erase _ _ ma, ← add_sum_erase _ _ mb, add_assoc]
  have sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b := fun j hj =>
    ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩
  have far : ∀ j ∈ T, (1:ℝ) ≤ M * dist x (p j) := fun j hj => by
    have ne : j ≠ i := (mem_erase.mp (mem_erase.mp (mem_erase.mp hj).2).2).1
    have f := h.ball_off hx j ne
    rw [div_le_iff₀ hm] at f
    linarith only [f]
  have w := h.weak_field sub one_pos hm far
  have off (j) (hj : j ≠ i) : x ≠ p j :=
    dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_off hx j hj))
  have pu : 0 < ‖x - p a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (off a hi.symm))
  have ua : ‖x - p a‖ ≤ 5/4 * M := by
    rw [← dist_eq_norm]
    exact h.ball_reach hx a
  have tri := norm_sub_norm_le (source (q a) (x - p a) + source (q b) (x - p b))
    (-(∑ j ∈ T, source (q j) (x - p j)))
  rw [sub_neg_eq_add, norm_neg] at tri
  have s₁ : |q a| / (M^2)^4 ≤ 1/64 * (|q a| / M^5) := by
    have g := h.pow_gain (j := 5) (k := 3) (m := 8) rfl (c := 64) (by norm_num)
    have e : |q a| / (M^2)^4 = |q a| / 64 * (64 / M^8) := by
      field_simp
    rw [e]
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by ring)
  have s₂ : |q a| / M^47 * (M / 1)^2 ≤ 1/256 * (|q a| / M^5) := by
    have g := h.pow_gain (j := 5) (k := 40) (m := 45) rfl (c := 256) (by norm_num)
    have e : |q a| / M^47 * (M / 1)^2 = |q a| / 256 * (256 / M^45) := by
      field_simp
    rw [e]
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by ring)
  have s₃ : 5/256 * (|q a| / M^5) ≤ 1/(27*M^3) * (|q a| / ‖x - p a‖^2) := by
    rw [show 5/256 * (|q a| / M^5) = |q a| / (256/5 * M^5) by field_simp,
      show 1/(27*M^3) * (|q a| / ‖x - p a‖^2) = |q a| / (27 * M^3 * ‖x - p a‖^2) by
        field_simp]
    apply div_le_div_of_nonneg_left qa.le (by positivity)
    have sq : ‖x - p a‖^2 ≤ (5/4 * M)^2 := pow_le_pow_left₀ pu.le ua 2
    nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0:ℝ) ≤ 27 * M^3), pow_pos hm 5]
  rw [eq, norm_neg]
  linarith only [tri, w, pair, s₁, s₂, s₃]

/-- A weak ball of half the separation scale is a background ball once the
target is bounded below on it. -/
theorem background_of (hi : i ≠ a) (hib : i ≠ b)
    (lower : ∀ x ∈ closedBall (p i) (1/(2*M)), |q a| / (M^2)^4 ≤ ‖target p q i x‖) :
    Dominant.Background p q a i (M^2) (1/(2*M)) where
  large := by nlinarith [h.large]
  size := h.size.trans (by nlinarith [h.large])
  active := h.leading
  leading := h.top
  weak := by
    rw [← pow_mul]
    exact h.weak i hi hib
  reach := by
    have hm := h.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h.large]
  separated := fun {x} hx j hj => by
    have hm := h.pos
    refine lt_of_lt_of_le ?_ (h.ball_off hx j hj)
    rw [div_lt_div_iff₀ (by positivity) hm]
    nlinarith [h.large]
  target_lower := fun {x} hx => lower x hx

end Wide

namespace Peer

variable (h : Peer p q a b M (like (q a) (q b)))

include h

/-- The scale of the stronger source survives up to the fourth power of the bound. -/
theorem target_lower (hi : i ≠ a) (hib : i ≠ b) (hx : x ∈ closedBall (p i) (1/(2*M))) :
    |q a| / (M^2)^4 ≤ ‖target p q i x‖ := by
  have hm := h.pos
  have square : 16 ≤ M^2 := by nlinarith [h.large]
  have cube : 64 ≤ M^3 := by nlinarith [h.large]
  have off (j) (hj : j ≠ i) : x ≠ p j :=
    dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_off hx j hj))
  refine h.target_of_pair hi hib hx (le_of_lt ?_)
  by_contra neg
  have small : 1/(27*M^3) ≤ (1/100 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [cube]
  have fine : 40 * (1/(27*M^3)) ≤ 1/(3*M) := by
    rw [show 40 * (1/(27*M^3)) = 40/(27*M^3) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left square hm.le]
  have bal : Poised (q a) (q b) (x - p a) (x - p b) (1/(27*M^3)) :=
    ⟨h.leading, h.active, sub_ne_zero.mpr (off a hi.symm), sub_ne_zero.mpr (off b hib.symm),
      by positivity, small, not_lt.mp neg⟩
  have near := bal.near_zero h.upper (by positivity) fine h.margin
  have scale : 7/2 * (1/(27*M^3) / (1/(3*M))) * (5/4 * M) = 35/72 * (1/M) := by
    field_simp
    norm_num
  have ua := h.ball_reach hx a
  have up : 7/2 * (1/(27*M^3) / (1/(3*M))) * dist x (p a) ≤ 35/72 * (1/M) := by
    rw [← scale]
    gcongr
  have t := dist_triangle (p i) x (zero p q a b (like (q a) (q b)))
  have r := mem_closedBall.mp hx
  rw [dist_comm, show 1/(2*M) = 1/2 * (1/M) by field_simp] at r
  have pm : 0 < 1/M := by positivity
  linarith only [near, up, t, r, pm, h.clear i hi hib]

/-- Each weak ball of half the separation scale is a background ball. -/
theorem background (hi : i ≠ a) (hib : i ≠ b) :
    Dominant.Background p q a i (M^2) (1/(2*M)) :=
  h.background_of hi hib fun _ hx => h.target_lower hi hib hx

end Peer

variable (h : Duo p q a b M)

include h

/-- Unsigned inverse powers over weak labels, with all distances compared to one scale. -/
theorem weak_sum {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (far : ∀ j ∈ T, R ≤ c * dist x (p j)) (k : ℕ) :
    ∑ j ∈ T, |q j| / dist x (p j)^k ≤ |q a| / M^47 * (c / R)^k :=
  h.wide.weak_sum sub hR hc far k

theorem weak_field {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (far : ∀ j ∈ T, R ≤ c * dist x (p j)) :
    ‖∑ j ∈ T, source (q j) (x - p j)‖ ≤ |q a| / M^47 * (c / R)^2 :=
  h.wide.weak_field sub hR hc far

theorem weak_slope {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b) {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (far : ∀ j ∈ T, R ≤ c * dist x (p j)) (w : Space) :
    ‖∑ j ∈ T, derivative (q j) (x - p j) w‖ ≤ 4 * (|q a| / M^47 * (c / R)^3 * ‖w‖) :=
  h.wide.weak_slope sub hR hc far w

/-- The other sites keep their distance from a weak ball. -/
theorem ball_off (hx : x ∈ closedBall (p i) (1/(2*M))) (j : Fin n) (hj : j ≠ i) :
    3/M ≤ dist x (p j) :=
  h.wide.ball_off hx j hj

/-- The scale of the stronger source survives up to the fourth power of the bound. -/
theorem target_lower (hi : i ≠ a) (hib : i ≠ b) (hx : x ∈ closedBall (p i) (1/(2*M))) :
    |q a| / (M^2)^4 ≤ ‖target p q i x‖ :=
  (h.peer _).target_lower hi hib hx

/-- Each weak ball of half the separation scale is a background ball. -/
theorem background (hi : i ≠ a) (hib : i ≠ b) :
    Dominant.Background p q a i (M^2) (1/(2*M)) :=
  (h.peer _).background hi hib

end
end Max.Hypotheses.PolyMax.Annulus.Duo
