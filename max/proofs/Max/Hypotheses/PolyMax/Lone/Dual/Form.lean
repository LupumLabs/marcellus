import Max.Hypotheses.PolyMax.Lone.Dual

/-! # Inversion at a site scales the second-order form

`Dual.form` is the formula of the second derivative of the potential on a
pair of directions a, b at a point x:
3 Σ qᵢ ⟨x − pᵢ, a⟩ ⟨x − pᵢ, b⟩ / |x − pᵢ|⁵ − W ⟨a, b⟩, with W the sum of
the weights at x. `Dual.turn` sends a direction a to r² a − 2 ⟨x − c, a⟩ (x − c),
with c the centre and r the distance of x from c: r² times the mirror
image of a in the hyperplane orthogonal to x − c.

Let x be an equilibrium and C the potential at x, and take the inverted
charges of `Dual.dual`. Their form at the image of x on the turned
directions is r⁹ times the form of the original charges at x
(`Dual.dual_form`). Turning twice multiplies a direction by r⁴. So the
form of the inverted charges is negative on the nonzero directions of a
subspace that holds x − c exactly when the original form is
(`Dual.dual_crest`), and it is nondegenerate exactly when the original
form is (`Dual.dual_regular`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics Electrostatics.Kelvin EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {p : Option ι → V} {q : Option ι → ℝ} {x : V} {C : ℝ}

/-- The formula of the second derivative of the potential at x on the directions a and b. -/
def form {κ : Type*} [Fintype κ] (s : κ → V) (t : κ → ℝ) (x a b : V) : ℝ :=
  3 * ∑ i, t i / dist x (s i) ^ 5 * (inner ℝ (x - s i) a * inner ℝ (x - s i) b) -
    (∑ i, weight s t x i) * inner ℝ a b

/-- The squared distance of x from c times the mirror image of a in the hyperplane orthogonal
to x − c. -/
def turn (c x a : V) : V :=
  dist x c ^ 2 • a - (2 * inner ℝ (x - c) a) • (x - c)

section Form

variable {κ : Type*} [Fintype κ] {s : κ → V} {t : κ → ℝ} {a b : V}

theorem form_smul_left (k : ℝ) : form s t x (k • a) b = k * form s t x a b := by
  have h (i : κ) : t i / dist x (s i) ^ 5 * (inner ℝ (x - s i) (k • a) * inner ℝ (x - s i) b) =
      k * (t i / dist x (s i) ^ 5 * (inner ℝ (x - s i) a * inner ℝ (x - s i) b)) := by
    rw [real_inner_smul_right]
    ring
  unfold form
  rw [Finset.sum_congr rfl fun i _ => h i,← Finset.mul_sum,real_inner_smul_left]
  ring

theorem form_smul_right (k : ℝ) : form s t x a (k • b) = k * form s t x a b := by
  have h (i : κ) : t i / dist x (s i) ^ 5 * (inner ℝ (x - s i) a * inner ℝ (x - s i) (k • b)) =
      k * (t i / dist x (s i) ^ 5 * (inner ℝ (x - s i) a * inner ℝ (x - s i) b)) := by
    rw [real_inner_smul_right]
    ring
  unfold form
  rw [Finset.sum_congr rfl fun i _ => h i,← Finset.mul_sum,real_inner_smul_right]
  ring

end Form

section Turn

variable {c a b : V}

theorem inner_turn (c x a : V) :
    inner ℝ (x - c) (turn c x a) = -(dist x c ^ 2 * inner ℝ (x - c) a) := by
  rw [turn,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← dist_eq_norm]
  ring

/-- Turning keeps inner products up to the fourth power of the distance. -/
theorem turn_inner (c x a b : V) :
    inner ℝ (turn c x a) (turn c x b) = dist x c ^ 4 * inner ℝ a b := by
  have h : inner ℝ a (x - c) = inner ℝ (x - c) a := real_inner_comm _ _
  rw [turn,inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_turn,turn,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,h]
  ring

/-- Turning twice multiplies by the fourth power of the distance. -/
theorem turn_turn (c x a : V) : turn c x (turn c x a) = dist x c ^ 4 • a := by
  rw [turn,inner_turn,turn]
  module

theorem turn_ne (hx : x ≠ c) (ha : a ≠ 0) : turn c x a ≠ 0 := by
  intro h
  have t := turn_turn c x a
  rw [h] at t
  have z : turn c x (0 : V) = 0 := by rw [turn,inner_zero_right,smul_zero,mul_zero,zero_smul,
    sub_zero]
  rw [z] at t
  exact (smul_ne_zero (pow_ne_zero 4 (dist_ne_zero.mpr hx)) ha) t.symm

theorem turn_mem {S : Submodule ℝ V} (hS : x - c ∈ S) (ha : a ∈ S) : turn c x a ∈ S :=
  S.sub_mem (S.smul_mem _ ha) (S.smul_mem _ hS)

end Turn

/-- Let x be an equilibrium at distance r from the centre and C the potential at x. The form
of the inverted charges with the charge −C at the centre, at the image of x and on the turned
directions, is r⁹ times the form of the original charges at x. -/
theorem dual_form (hp : Function.Injective p) (hx : Equilibrium p q x)
    (hU : potential p q x = C) (a b : V) :
    form (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x)
        (turn (p none) x a) (turn (p none) x b) =
      dist x (p none) ^ 9 * form p q x a b := by
  have r := dist_ne_zero.mpr (hx.1 none)
  have balance (a : V) : ∑ i : ι, weight p q x (some i) * inner ℝ (x - p (some i)) a =
      -(q none / dist x (p none) ^ 3 * inner ℝ (x - p none) a) := by
    have h : inner ℝ (field p q x) a = 0 := by rw [hx.2,inner_zero_left]
    rw [field,sum_inner,Fintype.sum_option] at h
    simp only [real_inner_smul_left] at h
    rw [weight] at h
    linarith
  have level : ∑ i : ι, q (some i) / dist x (p (some i)) = C - q none / dist x (p none) := by
    have h := hU
    rw [potential,Fintype.sum_option] at h
    linarith
  have ix := inversion_vsub_center (p none) 1 x
  rw [vsub_eq_sub,vsub_eq_sub] at ix
  have key (i : ι) (a : V) :
      inner ℝ (inversion (p none) 1 x - inversion (p none) 1 (p (some i)))
          (turn (p none) x a) =
        (dist x (p none) ^ 2 * inner ℝ (x - p (some i)) a -
          dist x (p (some i)) ^ 2 * inner ℝ (x - p none) a) /
            dist (p (some i)) (p none) ^ 2 := by
    have d := dist_ne_zero.mpr (hp.ne (Option.some_ne_none i))
    have ip := inversion_vsub_center (p none) 1 (p (some i))
    rw [vsub_eq_sub,vsub_eq_sub] at ip
    have split : inversion (p none) 1 x - inversion (p none) 1 (p (some i)) =
        (1 / dist x (p none)) ^ 2 • (x - p none) -
          (1 / dist (p (some i)) (p none)) ^ 2 • (p (some i) - p none) := by
      rw [← ix,← ip,sub_sub_sub_cancel_right]
    have cross : inner ℝ (p (some i) - p none) (x - p none) =
        (dist x (p none) ^ 2 + dist (p (some i)) (p none) ^ 2 -
          dist x (p (some i)) ^ 2) / 2 := by
      have h := norm_sub_sq_real (x - p none) (p (some i) - p none)
      rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
        real_inner_comm (p (some i) - p none) (x - p none)] at h
      linarith
    have side : inner ℝ (p (some i) - p none) a =
        inner ℝ (x - p none) a - inner ℝ (x - p (some i)) a := by
      rw [← inner_sub_left,sub_sub_sub_cancel_left]
    rw [split,inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_turn,turn,
      inner_sub_right,real_inner_smul_right,real_inner_smul_right,cross,side]
    field_simp
    ring
  have term (i : ι) :
      correctedCharges p q C (some i) /
          dist (inversion (p none) 1 x) (correctedSites p (some i)) ^ 5 *
        (inner ℝ (inversion (p none) 1 x - correctedSites p (some i)) (turn (p none) x a) *
          inner ℝ (inversion (p none) 1 x - correctedSites p (some i)) (turn (p none) x b)) =
      dist x (p none) ^ 9 * (q (some i) / dist x (p (some i)) ^ 5 *
          (inner ℝ (x - p (some i)) a * inner ℝ (x - p (some i)) b)) -
        dist x (p none) ^ 7 * inner ℝ (x - p none) b *
          (weight p q x (some i) * inner ℝ (x - p (some i)) a) -
        dist x (p none) ^ 7 * inner ℝ (x - p none) a *
          (weight p q x (some i) * inner ℝ (x - p (some i)) b) +
        dist x (p none) ^ 5 * (inner ℝ (x - p none) a * inner ℝ (x - p none) b) *
          (q (some i) / dist x (p (some i))) := by
    have hi := hp.ne (Option.some_ne_none i)
    have d := dist_ne_zero.mpr hi
    have ρ := dist_ne_zero.mpr (hx.1 (some i))
    change q (some i) / dist (p (some i)) (p none) /
        dist (inversion (p none) 1 x) (inversion (p none) 1 (p (some i))) ^ 5 *
      (inner ℝ (inversion (p none) 1 x - inversion (p none) 1 (p (some i)))
          (turn (p none) x a) *
        inner ℝ (inversion (p none) 1 x - inversion (p none) 1 (p (some i)))
          (turn (p none) x b)) = _
    rw [key,key,dist_inversion_inversion (hx.1 none) hi,weight]
    field_simp
    ring
  have centre :
      correctedCharges p q C none /
          dist (inversion (p none) 1 x) (correctedSites p none) ^ 5 *
        (inner ℝ (inversion (p none) 1 x - correctedSites p none) (turn (p none) x a) *
          inner ℝ (inversion (p none) 1 x - correctedSites p none) (turn (p none) x b)) =
      -(C * dist x (p none) ^ 5 * (inner ℝ (x - p none) a * inner ℝ (x - p none) b)) := by
    change -C / dist (inversion (p none) 1 x) (inversion (p none) 1 (p none)) ^ 5 *
      (inner ℝ (inversion (p none) 1 x - inversion (p none) 1 (p none)) (turn (p none) x a) *
        inner ℝ (inversion (p none) 1 x - inversion (p none) 1 (p none))
          (turn (p none) x b)) = _
    rw [inversion_self,dist_inversion_center,ix,real_inner_smul_left,real_inner_smul_left,
      inner_turn,inner_turn]
    field_simp
  have mass := (dual hp hx hU).2.2
  unfold form
  rw [mass,turn_inner]
  generalize ∑ i, weight p q x i = W
  rw [Fintype.sum_option,Fintype.sum_option,centre]
  simp only [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,balance,balance,level]
  field_simp
  ring

/-- Let x be an equilibrium and C the potential at x, and let S be a subspace that holds the
displacement of x from the centre. The form of the inverted charges at the image of x is
negative on every nonzero direction of S exactly when the form of the original charges at x
is. -/
theorem dual_crest (hp : Function.Injective p) (hx : Equilibrium p q x)
    (hU : potential p q x = C) {S : Submodule ℝ V} (hS : x - p none ∈ S) :
    (∀ b ∈ S, b ≠ 0 → form (correctedSites p) (correctedCharges p q C)
        (inversion (p none) 1 x) b b < 0) ↔
      ∀ a ∈ S, a ≠ 0 → form p q x a a < 0 := by
  have r : 0 < dist x (p none) := dist_pos.mpr (hx.1 none)
  constructor
  · intro h a ha nz
    have e := dual_form hp hx hU a a
    have n := h _ (turn_mem hS ha) (turn_ne (hx.1 none) nz)
    rw [e] at n
    exact neg_of_mul_neg_right n (pow_pos r 9).le
  · intro h b hb nz
    have e := dual_form hp hx hU (turn (p none) x b) (turn (p none) x b)
    rw [turn_turn,form_smul_left,form_smul_right] at e
    have n := h _ (turn_mem hS hb) (turn_ne (hx.1 none) nz)
    have m : dist x (p none) ^ 4 * (dist x (p none) ^ 4 *
        form (correctedSites p) (correctedCharges p q C) (inversion (p none) 1 x) b b) < 0 := by
      rw [e]
      exact mul_neg_of_pos_of_neg (pow_pos r 9) n
    exact neg_of_mul_neg_right (neg_of_mul_neg_right m (pow_pos r 4).le) (pow_pos r 4).le

/-- Let x be an equilibrium and C the potential at x. The form of the inverted charges at the
image of x is nondegenerate exactly when the form of the original charges at x is. -/
theorem dual_regular (hp : Function.Injective p) (hx : Equilibrium p q x)
    (hU : potential p q x = C) :
    (∀ a : V, a ≠ 0 → ∃ b : V, form (correctedSites p) (correctedCharges p q C)
        (inversion (p none) 1 x) a b ≠ 0) ↔
      ∀ a : V, a ≠ 0 → ∃ b : V, form p q x a b ≠ 0 := by
  have r := dist_ne_zero.mpr (hx.1 none)
  constructor
  · intro h a nz
    obtain ⟨b, hb⟩ := h _ (turn_ne (hx.1 none) nz)
    refine ⟨turn (p none) x b,fun z => hb ?_⟩
    have e := dual_form hp hx hU a (turn (p none) x b)
    rw [turn_turn,form_smul_right,z,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 4 r)
  · intro h a nz
    obtain ⟨b, hb⟩ := h _ (turn_ne (hx.1 none) nz)
    refine ⟨turn (p none) x b,fun z => hb ?_⟩
    have e := dual_form hp hx hU (turn (p none) x a) b
    rw [turn_turn,form_smul_left,z,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 9 r)

end
end Max.Hypotheses.PolyMax.Lone.Dual
