import Navier.CyclicTail.ExteriorFloor
import Navier.CyclicTail.UniformFloor

/-! §5. A retained test operator and a two-by-two comparison in the strong norm. -/

namespace Navier.CyclicTail.Lattice.StrongTest

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {S H : Lattice →L[ℝ] Lattice} {l e f α M : ℝ}

/-- Only the compression of the proposed finite test to the cube matters. -/
def core (n : ℕ) (S : Lattice →L[ℝ] Lattice) : Lattice →L[ℝ] Lattice :=
  (inside n).comp (S.comp (inside n))

def test (n : ℕ) (S : Lattice →L[ℝ] Lattice) : Lattice →L[ℝ] Lattice :=
  core n S + exterior n

/-- Half the sum of the tested incoming block and the adjoint of the outgoing block. -/
def boundary (n : ℕ) (S H : Lattice →L[ℝ] Lattice) : Lattice →L[ℝ] Lattice :=
  (1 / 2 : ℝ) • ((core n S).comp (H.comp (exterior n)) +
    adjoint ((exterior n).comp (H.comp (inside n))))

theorem support (n : ℕ) (x : Lattice) : exterior n (inside n x) = 0 := by
  simp [inside, exterior_idem]

theorem core_support (n : ℕ) (S : Lattice →L[ℝ] Lattice) (x : Lattice) :
    exterior n (core n S x) = 0 := support n _

theorem core_inside (n : ℕ) (S : Lattice →L[ℝ] Lattice) (x : Lattice) :
    core n S (inside n x) = core n S x := by
  change inside n (S (inside n x - exterior n (inside n x))) = _
  rw [support, sub_zero]
  rfl

theorem split_mass (n : ℕ) (x : Lattice) :
    ‖x‖ ^ 2 = ‖inside n x‖ ^ 2 + ‖exterior n x‖ ^ 2 := by
  have h := norm_add_sq_real (exterior n x) (inside n x)
  rw [supported_inner (exterior_idem n x) (support n x), mul_zero, add_zero, add_comm,
    show inside n x + exterior n x = x from sub_add_cancel _ _, add_comm] at h
  exact h

theorem norm_test (hS : ‖core n S‖ ≤ M) : ‖test n S‖ ≤ max M 1 := by
  have hm : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right _ _)
  refine opNorm_le_bound _ hm fun x => ?_
  have hp : ‖core n S x‖ ≤ max M 1 * ‖inside n x‖ := by
    rw [← core_inside n S x]
    exact ((core n S).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hS.trans (le_max_left _ _)) (norm_nonneg _))
  have hq : ‖exterior n x‖ ≤ max M 1 * ‖exterior n x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  apply le_of_sq_le_sq _ (by positivity)
  change ‖core n S x + exterior n x‖ ^ 2 ≤ _
  rw [add_comm, norm_add_sq_real, supported_inner (exterior_idem n x) (core_support n S x),
    mul_zero, add_zero, mul_pow, split_mass n x, mul_add, add_comm]
  simpa only [mul_pow] using add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp 2)
    (pow_le_pow_left₀ (norm_nonneg _) hq 2)

private theorem pairing {A : Lattice →L[ℝ] Lattice} (h : ‖A‖ ≤ M) (x y : Lattice) :
    |⟪A x, y⟫_ℝ| ≤ M * ‖x‖ * ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))

theorem boundary_pairing (h : ‖boundary n S H‖ ≤ f) {p q : Lattice}
    (hp : exterior n p = 0) (hq : exterior n q = q) :
    -(2 * f * ‖p‖ * ‖q‖) ≤ ⟪core n S (H q), p⟫_ℝ + ⟪H p, q⟫_ℝ := by
  have b := (abs_le.mp (pairing h q p)).1
  simp only [boundary, smul_apply, add_apply, comp_apply, real_inner_smul_left,
    inner_add_left, adjoint_inner_left, hq, inside, sub_apply, id_apply, hp, sub_zero] at b
  rw [real_inner_comm _ q, exterior_inner, hq] at b
  linarith only [b]

/-- The cross estimate keeps both directions together, including their signs. -/
structure Bounds (n : ℕ) (S H : Lattice →L[ℝ] Lattice) (l e f : ℝ) : Prop where
  retained : ∀ p, exterior n p = 0 → l * ‖p‖ ^ 2 ≤ ⟪core n S (H p), p⟫_ℝ
  outside : ∀ q, exterior n q = q → e * ‖q‖ ^ 2 ≤ ⟪H q, q⟫_ℝ
  cross : ∀ p q, exterior n p = 0 → exterior n q = q →
    -(2 * f * ‖p‖ * ‖q‖) ≤ ⟪core n S (H q), p⟫_ℝ + ⟪H p, q⟫_ℝ

/-- The principal minors of the shifted scalar comparison. -/
structure Comparison (l e f α : ℝ) : Prop where
  left : α ≤ l
  right : α ≤ e
  det : f ^ 2 ≤ (l - α) * (e - α)

theorem Comparison.lower (h : Comparison l e f α) (u v : ℝ) :
    α * (u ^ 2 + v ^ 2) ≤ l * u ^ 2 + e * v ^ 2 - 2 * f * u * v := by
  rcases h.left.eq_or_lt with he | hl
  · have hf : f = 0 := by
      have d := h.det
      rw [he, sub_self, zero_mul] at d
      exact sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _))
    rw [hf, he]
    linarith only [mul_le_mul_of_nonneg_right (he ▸ h.right : l ≤ e) (sq_nonneg v)]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    linarith only [sq_nonneg ((l - α) * u - f * v),
      mul_le_mul_of_nonneg_right h.det (sq_nonneg v)]

theorem Bounds.form (h : Bounds n S H l e f) (x : Lattice) :
    l * ‖inside n x‖ ^ 2 + e * ‖exterior n x‖ ^ 2 -
      2 * f * ‖inside n x‖ * ‖exterior n x‖ ≤ ⟪test n S (H x), x⟫_ℝ := by
  let p := inside n x
  let q := exterior n x
  have hp : exterior n p = 0 := support n x
  have hq : exterior n q = q := exterior_idem n x
  have hx : p + q = x := sub_add_cancel _ _
  have eq : ⟪test n S (H x), x⟫_ℝ = ⟪core n S (H p), p⟫_ℝ + ⟪core n S (H q), p⟫_ℝ +
      (⟪H p, q⟫_ℝ + ⟪H q, q⟫_ℝ) := by
    rw [test, add_apply, inner_add_left, exterior_inner, ← hx, inner_add_right,
      real_inner_comm q, supported_inner hq (core_support _ _ _), add_zero, map_add,
      map_add, inner_add_left, hx, inner_add_left]
  rw [eq]
  change l * ‖p‖ ^ 2 + e * ‖q‖ ^ 2 - 2 * f * ‖p‖ * ‖q‖ ≤ _
  linarith only [h.retained p hp, h.outside q hq, h.cross p q hp hq]

theorem Bounds.floor (h : Bounds n S H l e f) (c : Comparison l e f α) (x : Lattice) :
    α * ‖x‖ ^ 2 ≤ ⟪test n S (H x), x⟫_ℝ := by
  rw [split_mass n x]
  exact (c.lower _ _).trans (h.form x)

theorem lower_of_floor {R : Lattice →L[ℝ] Lattice} (hR : ‖R‖ ≤ M) (hm : 0 < M)
    (x : Lattice) (h : α * ‖x‖ ^ 2 ≤ ⟪R (H x), x⟫_ℝ) :
    α / M * ‖x‖ ≤ ‖H x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [div_mul_eq_mul_div, div_le_iff₀ hm, mul_comm _ M]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [mul_assoc, ← pow_two]
  exact h.trans ((le_abs_self _).trans (pairing hR _ _))

/-- The minimum modulus in the original norm, with the test norm charged. -/
theorem Bounds.lower (h : Bounds n S H l e f) (c : Comparison l e f α)
    (hS : ‖core n S‖ ≤ M) (x : Lattice) :
    α / max M 1 * ‖x‖ ≤ ‖H x‖ :=
  lower_of_floor (norm_test hS) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) x (h.floor c x)

/-- The three finite estimates required at twenty. All maps act in the original
lattice metric. No inverse or estimate at another amplitude is assumed. -/
structure Record (S : Lattice →L[ℝ] Lattice) : Prop where
  norm : ‖core 5 S‖ ≤ 7 / 4
  defect : ‖(core 5 S).comp ((atAmplitude 20).comp (inside 5)) - inside 5‖ ≤ 1 / 10000
  cross : ‖boundary 5 S (atAmplitude 20)‖ ≤ 21 / 50

variable {a : ℝ}

theorem affine (a : ℝ) (x : Lattice) :
    atAmplitude a x = (a / 20) • atAmplitude 20 x + (1 - a / 20) • x := by
  simp only [atAmplitude, add_apply, id_apply, smul_apply]
  module

theorem Record.bounds (h : Record S) (ha : a ∈ Set.Icc 0 20) :
    Bounds 5 S (atAmplitude a) (a / 20 * (9999 / 10000) - (1 - a / 20) * (7 / 4))
      (1 - a * (16 / 750)) (a / 20 * (21 / 50)) := by
  have ht : 0 ≤ a / 20 := div_nonneg ha.1 (by norm_num)
  refine ⟨?_, exterior_floor ha.1, ?_⟩
  · intro p hp
    have d := (abs_le.mp (pairing h.defect p p)).1
    have hi : inside 5 p = p := by simp [inside, hp]
    rw [sub_apply, comp_apply, comp_apply, hi, inner_sub_left, real_inner_self_eq_norm_sq] at d
    rw [affine, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left d ht,
      mul_le_mul_of_nonneg_left (abs_le.mp (pairing h.norm p p)).1
        (show 0 ≤ 1 - a / 20 by linarith only [ha.2])]
  · intro p q hp hq
    have z : core 5 S q = 0 := by simp [core, inside, hq]
    have o : ⟪p, q⟫_ℝ = 0 := (real_inner_comm _ _).trans (supported_inner hq hp)
    rw [affine a q, affine a p, map_add, map_smul, map_smul, z, smul_zero, add_zero,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, o]
    linarith only [mul_le_mul_of_nonneg_left (boundary_pairing h.cross hp hq) ht]

theorem Record.high_bounds (h : Record S) (ha : a ∈ Set.Icc (69 / 4) 20) :
    Bounds 5 S (atAmplitude a) (6217 / 10000) (43 / 75) (21 / 50) := by
  have b := h.bounds (a := a) ⟨by linarith only [ha.1], ha.2⟩
  refine ⟨fun p hp => le_trans ?_ (b.retained p hp), fun q hq => le_trans ?_ (b.outside q hq),
    fun p q hp hq => le_trans ?_ (b.cross p q hp hq)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [ha.1]) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith only [ha.2]) (sq_nonneg _)
  · apply neg_le_neg
    gcongr
    linarith only [ha.2]

theorem Record.endpoint_floor (h : Record S) (x : Lattice) :
    63 / 200 * ‖x‖ ^ 2 ≤ ⟪test 5 S (atAmplitude 20 x), x⟫_ℝ := by
  apply (h.bounds (a := 20) (by constructor <;> norm_num)).floor
  constructor <;> norm_num

theorem Record.high_floor (h : Record S) (ha : a ∈ Set.Icc (69 / 4) 20) (x : Lattice) :
    7 / 40 * ‖x‖ ^ 2 ≤ ⟪test 5 S (atAmplitude a x), x⟫_ℝ := by
  apply (h.high_bounds ha).floor
  constructor <;> norm_num

theorem Record.norm_test (h : Record S) : ‖test 5 S‖ ≤ 7 / 4 :=
  (StrongTest.norm_test h.norm).trans (by norm_num)

theorem Record.endpoint (h : Record S) (x : Lattice) :
    9 / 50 * ‖x‖ ≤ ‖atAmplitude 20 x‖ := by
  rw [show (9 / 50 : ℝ) = 63 / 200 / (7 / 4) by norm_num]
  exact lower_of_floor h.norm_test (by norm_num) x (h.endpoint_floor x)

theorem Record.high (h : Record S) (ha : a ∈ Set.Icc (69 / 4) 20) (x : Lattice) :
    1 / 10 * ‖x‖ ≤ ‖atAmplitude a x‖ := by
  rw [show (1 / 10 : ℝ) = 7 / 40 / (7 / 4) by norm_num]
  exact lower_of_floor h.norm_test (by norm_num) x (h.high_floor ha x)

theorem low_floor (ha : a ∈ Set.Icc 0 (69 / 4)) (x : Lattice) :
    1 / 10 * ‖x‖ ^ 2 ≤ ⟪atAmplitude a x, x⟫_ℝ := by
  have b := five_perturbed_floor 1 a 0 x
  rw [norm_zero, sub_zero, abs_of_nonneg ha.1, perturbed, one_smul, add_zero] at b
  exact (mul_le_mul_of_nonneg_right (by linarith only [ha.2]) (sq_nonneg _)).trans b

theorem Record.uniform (h : Record S) (ha : a ∈ Set.Icc 0 20) (x : Lattice) :
    1 / 10 * ‖x‖ ≤ ‖atAmplitude a x‖ := by
  rcases le_total a (69 / 4) with hl | hh
  · simpa only [div_one] using lower_of_floor (H := atAmplitude a)
      (R := ContinuousLinearMap.id ℝ Lattice) (α := 1 / 10) norm_id_le
      zero_lt_one x (low_floor ⟨ha.1, hl⟩ x)
  · exact h.high ⟨hh, ha.2⟩ x

end

end Navier.CyclicTail.Lattice.StrongTest

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Bounds.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Bounds.lower

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Record.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Record.endpoint

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Record.uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Record.uniform
