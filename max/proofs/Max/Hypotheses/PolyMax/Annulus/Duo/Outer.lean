import Max.Hypotheses.PolyMax.Annulus.Duo.Weak

/-! # Equilibria outside the weak balls

Outside the weak balls the weak sites are negligible at the scale of the
stronger source, uniformly up to infinity. An equilibrium there is nearly
balanced for the two strong sources, hence close to the zero selected by
their signs. In the wide class the zero may lie far outside the sites,
which costs two powers of the bound.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Electrostatics Finset Metric Conditioned.WeakSite Sheet

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- No weak site within half the separation scale. -/
def Outer (p : Fin n → Space) (a b : Fin n) (M : ℝ) (x : Space) : Prop :=
  ∀ j, j ≠ a → j ≠ b → 1/(2*M) ≤ dist x (p j)

/-- The zero selected by the signs of the two strong charges. -/
def saddle (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) : Space :=
  zero p q a b (like (q a) (q b))

variable {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ} {x : Space}

namespace Wide

variable (h : Wide p q a b M)

include h

/-- A weak site is never much closer than the stronger source. -/
theorem outer_far (out : Outer p a b M x) (j : Fin n) (ja : j ≠ a) (jb : j ≠ b) :
    dist x (p a) ≤ 3 * M^2 * dist x (p j) := by
  have hm := h.pos
  have o := out j ja jb
  rw [div_le_iff₀ (by positivity)] at o
  have m : M ≤ M * (dist x (p j) * (2*M)) := le_mul_of_one_le_right hm.le o
  have one : dist x (p j) ≤ M^2 * dist x (p j) :=
    le_mul_of_one_le_left dist_nonneg (by nlinarith [h.large])
  linarith only [dist_triangle x (p j) (p a), h.diam j a, m, one]

/-- The weak field relative to the field of the stronger source. -/
theorem outer_field {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b)
    (out : Outer p a b M x) (xa : x ≠ p a) :
    ‖∑ j ∈ T, source (q j) (x - p j)‖ ≤ 1/M^41 * (|q a| / ‖x - p a‖^2) := by
  have hm := h.pos
  have pa := dist_pos.mpr xa
  have w := h.weak_field sub pa (by positivity : 0 < 3 * M^2)
    (fun j hj => h.outer_far out j (sub j hj).1 (sub j hj).2)
  rw [← dist_eq_norm]
  apply w.trans
  rw [show |q a| / M^47 * (3 * M^2 / dist x (p a))^2 =
    9 / M^43 * (|q a| / dist x (p a)^2) by field_simp; ring]
  exact mul_le_mul_of_nonneg_right (h.pow_gain (k := 2) rfl (by norm_num)) (by positivity)

/-- The weak derivative relative to the cubic weight of the stronger source. -/
theorem outer_slope {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b)
    (out : Outer p a b M x) (xa : x ≠ p a) (w : Space) :
    ‖∑ j ∈ T, derivative (q j) (x - p j) w‖ ≤
      4 * (1/M^38 * (|q a| / ‖x - p a‖^3) * ‖w‖) := by
  have hm := h.pos
  have pa := dist_pos.mpr xa
  have s := h.weak_slope sub pa (by positivity : 0 < 3 * M^2)
    (fun j hj => h.outer_far out j (sub j hj).1 (sub j hj).2) w
  rw [← dist_eq_norm]
  apply s.trans
  rw [show |q a| / M^47 * (3 * M^2 / dist x (p a))^3 =
    27 / M^41 * (|q a| / dist x (p a)^3) by field_simp; ring]
  gcongr 4 * (?_ * _ * _)
  exact h.pow_gain (k := 3) rfl (by norm_num)

/-- An equilibrium outside the weak balls is nearly balanced for the two
strong sources. -/
theorem outer_poised (root : Equilibrium p q x) (out : Outer p a b M x) :
    Poised (q a) (q b) (x - p a) (x - p b) (1/M^41) := by
  have hm := h.pos
  let T := (univ.erase a).erase b
  have mb : b ∈ univ.erase a := mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩
  have sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b := fun j hj =>
    ⟨(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩
  have z : ∑ j, source (q j) (x - p j) = 0 := by
    simpa only [field, weight, source, dist_eq_norm] using root.2
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb, ← add_assoc] at z
  refine ⟨h.leading, h.active, sub_ne_zero.mpr (root.1 a), sub_ne_zero.mpr (root.1 b),
    by positivity, h.inv_pow_le (by norm_num) (by norm_num), ?_⟩
  rw [eq_neg_of_add_eq_zero_left z, norm_neg]
  exact h.outer_field sub out (root.1 a)

/-- The relative size of the weak field is far below the margin of the wide class. -/
theorem fine : 40 * (1/M^41) ≤ 1/(3*M) := by
  have hm := h.pos
  have g := h.pow_gain (j := 1) (k := 40) (m := 41) rfl (c := 120) (by norm_num)
  rw [pow_one, show (120:ℝ) / M^41 = 3 * (40 * (1/M^41)) by ring] at g
  rw [show 1/(3*M) = 1/3 * (1/M) by field_simp]
  linarith only [g]

end Wide

namespace Peer

variable (h : Peer p q a b M (like (q a) (q b)))

include h

/-- An equilibrium outside the weak balls is close to the selected zero. -/
theorem outer_near (root : Equilibrium p q x) (out : Outer p a b M x) :
    dist x (saddle p q a b) ≤ 1/M^35 := by
  have hm := h.pos
  have bal := h.outer_poised root out
  have near : dist x (saddle p q a b) ≤ 7/2 * (1/M^41 / (1/(3*M))) * dist x (p a) :=
    bal.near_zero h.upper (by positivity) h.fine h.margin
  rw [show 7/2 * (1/M^41 / (1/(3*M))) = 21/2 * (1/M^40) by field_simp; ring] at near
  have small : 21/2 * (1/M^40) ≤ 1/100 := by
    have g := h.inv_pow_le (k := 40) (c := 1050) (by norm_num) (by norm_num)
    linarith only [g]
  have reach : dist (saddle p q a b) (p a) ≤ 13/4 * M^2 := h.zero_reach
  have tri := dist_triangle x (saddle p q a b) (p a)
  have self := mul_le_mul_of_nonneg_right small (dist_nonneg (x := x) (y := saddle p q a b))
  have step : 21/2 * (1/M^40) * dist x (p a) ≤
      21/2 * (1/M^40) * dist x (saddle p q a b) + 273/8 * (1/M^38) := by
    rw [show 273/8 * (1/M^38) = 21/2 * (1/M^40) * (13/4 * M^2) by field_simp; ring, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [tri, reach]) (by positivity)
  have g := h.pow_gain (j := 35) (k := 3) (m := 38) rfl (c := 64) (by norm_num)
  rw [show (64:ℝ) / M^38 = 64 * (1/M^38) by ring] at g
  have pos : 0 < 1/M^38 := by positivity
  linarith only [near, step, self, g, pos]

end Peer

variable (h : Duo p q a b M)

include h

/-- A weak site is never much closer than the stronger source. -/
theorem outer_far (out : Outer p a b M x) (j : Fin n) (ja : j ≠ a) (jb : j ≠ b) :
    dist x (p a) ≤ 3 * M^2 * dist x (p j) :=
  h.wide.outer_far out j ja jb

/-- The weak field relative to the field of the stronger source. -/
theorem outer_field {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b)
    (out : Outer p a b M x) (xa : x ≠ p a) :
    ‖∑ j ∈ T, source (q j) (x - p j)‖ ≤ 1/M^41 * (|q a| / ‖x - p a‖^2) :=
  h.wide.outer_field sub out xa

/-- The weak derivative relative to the cubic weight of the stronger source. -/
theorem outer_slope {T : Finset (Fin n)} (sub : ∀ j ∈ T, j ≠ a ∧ j ≠ b)
    (out : Outer p a b M x) (xa : x ≠ p a) (w : Space) :
    ‖∑ j ∈ T, derivative (q j) (x - p j) w‖ ≤
      4 * (1/M^38 * (|q a| / ‖x - p a‖^3) * ‖w‖) :=
  h.wide.outer_slope sub out xa w

/-- An equilibrium outside the weak balls is close to the selected zero. -/
theorem outer_near (root : Equilibrium p q x) (out : Outer p a b M x) :
    dist x (saddle p q a b) ≤ 1/M^37 := by
  have hm := h.pos
  have near := h.wide.outer_poised root out
  have bal : Balanced (q a) (q b) (x - p a) (x - p b) (1/M^41) :=
    ⟨h.upper, near.active, near.left, near.right, near.nonneg, near.small, near.cancel⟩
  apply (near_zero bal).trans
  calc
    _ ≤ 32 * (1/M^41) * M := by
      gcongr
      exact h.diam a b
    _ = 32 / M^40 := by field_simp
    _ ≤ _ := h.pow_gain (k := 3) rfl (by norm_num)

end
end Max.Hypotheses.PolyMax.Annulus.Duo
