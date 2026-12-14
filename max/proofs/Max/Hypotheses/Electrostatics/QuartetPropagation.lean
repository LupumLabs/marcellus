import Max.Hypotheses.Electrostatics.QuartetMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Coupled constraints at a quartet contact

Use relative coordinates. The two maps here send v to M(v₀ v)/b and
u to L(u₀ u)/r. Thus the base inputs are both 1, and the two weighted
sums use α = b u₀ and β = r v₀. Duality is restricted to their kernels.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
  {α x z : ι → K} {β : κ → K} {i₀ : ι} {j₀ : κ}

def total (α u : ι → K) : K := ∑ i, α i * u i

/-- The mixed and constant equations force agreement on each pair. -/
theorem Doubletons.eq_smul (h : Doubletons α x) (hα : ∀ i, α i ≠ 0)
    (hx : x i₀ = 0) (hz : z i₀ = 0) (mass : total α z = 0)
    (mixed : total α (x * z) = 0) : ∃ c : K, z = c • x := by
  obtain ⟨j, hj, values⟩ := h.values
  have size : (univ.image x).card ≤ 2 := by
    have sub : univ.image x ⊆ {0, x j} := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      simpa using values i
    exact (card_le_card sub).trans (card_pair hj.symm).le
  have mom (m : ℕ) (hm : m < 2) : ∑ i, (α i * z i) * x i ^ m = 0 := by
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simpa [total] using mass
    · simpa [total, mul_assoc, mul_comm, mul_left_comm] using mixed
  have same (i k) (eq : x i = x k) : z i = z k := by
    obtain ⟨two, balance⟩ := h.pair i
    have weighted := fiber_sum_zero size mom (mem_image_of_mem _ (mem_univ i))
    obtain ⟨p, q, ne, pair⟩ := card_eq_two.mp two
    rw [pair, sum_pair ne] at balance weighted
    rw [eq_neg_of_add_eq_zero_left balance, neg_mul, neg_add_eq_zero] at weighted
    have he := mul_left_cancel₀ (hα q) weighted
    have hi : i ∈ ({p, q} : Finset ι) := pair ▸ (show i ∈ fiber x (x i) by simp [fiber])
    have hk : k ∈ ({p, q} : Finset ι) := pair ▸ (show k ∈ fiber x (x i) by simp [fiber, eq])
    simp only [mem_insert, mem_singleton] at hi hk
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> first | rfl | exact he | exact he.symm
  refine ⟨z j / x j, ?_⟩
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  rcases values i with hi | hi
  · rw [same i i₀ (hi.trans hx.symm), hz, hi, mul_zero]
  · rw [same i j hi, hi, div_mul_cancel₀ _ hj]

variable {X : (κ → K) →ₗ[K] (ι → K)} {Y : (ι → K) →ₗ[K] (κ → K)}

/-- Any scalar function on a two-valued profile agrees with an affine function. -/
theorem Doubletons.comp (h : Doubletons α x) (f : K → K) :
    ∃ b : K, f ∘ x = f 0 • (1 : ι → K) + b • x := by
  obtain ⟨j, hj, values⟩ := h.values
  refine ⟨(f (x j) - f 0) / x j, ?_⟩
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rcases values i with hi | hi
  · rw [hi, mul_zero, add_zero]
  · rw [hi, div_mul_cancel₀ _ hj, add_sub_cancel]

def seventh (α : ι → K)
    (X : (κ → K) →ₗ[K] (ι → K)) (Y : (ι → K) →ₗ[K] (κ → K)) : K :=
  (-3/2 : K) ^ 2 * (-2/3) * total α (X (Y (X 1))) +
    2 * (15/8) * (-2/3) * total α (X 1 * X (Y 1))

/-- Pure moments through order six and the coupled ninth-order equation.
The order-seven equation is a separate hypothesis for preservation. -/
structure Ledger (α : ι → K) (β : κ → K)
    (X : (κ → K) →ₗ[K] (ι → K)) (Y : (ι → K) →ₗ[K] (κ → K)) : Prop where
  dual : ∀ u v, total α u = 0 → total β v = 0 →
    total α (u * X v) = -total β (v * Y u)
  left : ∀ m : ℕ, m < 4 → total α (X 1 ^ m) = 0
  right : ∀ m : ℕ, m < 3 → total β (Y 1 ^ m) = 0
  v₉ : (-2/3 : K) * (-35/16) * total β (Y (X 1 ^ 3)) +
    (-40/81) * total β (Y 1 ^ 3) = 0

namespace Ledger

variable (h : Ledger α β X Y)
include h

theorem left_moments (m : ℕ) (hm : m < 4) : ∑ i, α i * (X 1 i) ^ m = 0 := by
  simpa only [total, Pi.pow_apply] using h.left m hm

/-- Duality turns the coupled contribution at order nine into the fourth left moment. -/
theorem order_nine (card : Fintype.card ι = 4) : total β (Y (X 1 ^ 3)) = 0 := by
  have fourth : total α (X 1 ^ 4) = 0 := by
    simpa only [total, Pi.pow_apply] using sum_comp_zero card h.left_moments (fun a => a ^ 4)
  have d := h.dual (X 1 ^ 3) 1 (h.left 3 (by decide)) (by simpa using h.right 0 (by decide))
  rw [← pow_succ, one_mul, fourth, eq_neg_iff_add_eq_zero, zero_add] at d
  exact d

theorem image_totals : total α (X (Y 1)) = 0 ∧ total β (Y (X 1)) = 0 := by
  have l := h.dual 1 (Y 1) (by simpa using h.left 0 (by decide))
    (by simpa using h.right 1 (by decide))
  have r := h.dual (X 1) 1 (by simpa using h.left 1 (by decide))
    (by simpa using h.right 0 (by decide))
  rw [one_mul, ← sq, h.right 2 (by decide), neg_zero] at l
  rw [one_mul, ← sq, h.left 2 (by decide), eq_neg_iff_add_eq_zero, zero_add] at r
  exact ⟨l, r⟩

theorem mixed_dual : total α (X 1 * X (Y 1)) = -total β (Y 1 * Y (X 1)) :=
  h.dual (X 1) (Y 1) (by simpa using h.left 1 (by decide))
    (by simpa using h.right 1 (by decide))

variable [CharZero K]

theorem order_seven : seventh α X Y = -4 * total α (X 1 * X (Y 1)) := by
  have d := h.dual 1 (Y (X 1)) (by simpa using h.left 0 (by decide)) h.image_totals.2
  rw [one_mul, mul_comm (Y (X 1)), ← h.mixed_dual] at d
  rw [seventh, d]
  ring

theorem mixed_zero (u₇ : seventh α X Y = 0) :
    total α (X 1 * X (Y 1)) = 0 ∧ total β (Y 1 * Y (X 1)) = 0 := by
  rw [h.order_seven] at u₇
  have left := (mul_eq_zero.mp u₇).resolve_left (by norm_num)
  exact ⟨left, neg_eq_zero.mp (h.mixed_dual.symm.trans left)⟩

theorem right_moments (card : Fintype.card ι = 4) (m : ℕ) (hm : m < 4) :
    ∑ j, β j * (Y 1 j) ^ m = 0 := by
  by_cases small : m < 3
  · simpa only [total, Pi.pow_apply] using h.right m small
  have v := h.v₉
  rw [h.order_nine card, mul_zero, zero_add] at v
  have eq := (mul_eq_zero.mp v).resolve_left (by norm_num)
  have : m = 3 := by omega
  simpa only [this, total, Pi.pow_apply] using eq

theorem profiles (card : Fintype.card ι = 4) (card' : Fintype.card κ = 4)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) (hx : X 1 i₀ = 0) (hy : Y 1 j₀ = 0) :
    (X 1 = 0 ∨ Doubletons α (X 1)) ∧ (Y 1 = 0 ∨ Doubletons β (Y 1)) :=
  ⟨classify card hα hx h.left_moments, classify card' hβ hy (h.right_moments card)⟩

/-- On nonzero profiles both maps preserve the grouped coordinates, even
after an arbitrary scalar function is applied on the input side. -/
theorem preserve (card : Fintype.card ι = 4) (card' : Fintype.card κ = 4)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (ax : ∀ v, total β v = 0 → X v i₀ = 0)
    (ay : ∀ u, total α u = 0 → Y u j₀ = 0)
    (hx : X 1 ≠ 0) (hy : Y 1 ≠ 0) (u₇ : seventh α X Y = 0) :
    (∀ f : K → K, ∃ c : K, X (f ∘ Y 1) = c • X 1) ∧
      (∀ f : K → K, ∃ c : K, Y (f ∘ X 1) = c • Y 1) := by
  have ax₁ := ax 1 (by simpa using h.right 0 (by decide))
  have ay₁ := ay 1 (by simpa using h.left 0 (by decide))
  obtain ⟨l, r⟩ := h.profiles card card' hα hβ ax₁ ay₁
  have px := l.resolve_left hx
  have py := r.resolve_left hy
  obtain ⟨c, hc⟩ := px.eq_smul hα ax₁ (ax (Y 1) (by simpa using h.right 1 (by decide)))
    h.image_totals.1 (h.mixed_zero u₇).1
  obtain ⟨d, hd⟩ := py.eq_smul hβ ay₁ (ay (X 1) (by simpa using h.left 1 (by decide)))
    h.image_totals.2 (h.mixed_zero u₇).2
  constructor
  · intro f
    obtain ⟨_, ef⟩ := py.comp f
    rw [ef, map_add, map_smul, map_smul, hc, smul_smul, ← add_smul]
    exact ⟨_, rfl⟩
  · intro f
    obtain ⟨_, ef⟩ := px.comp f
    rw [ef, map_add, map_smul, map_smul, hd, smul_smul, ← add_smul]
    exact ⟨_, rfl⟩

end Ledger

namespace Example

def signs : Fin 4 → ℚ := ![1, -1, 1, -1]

def shear (t : ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![0, v 2 - v 3 + t * (v 2 - v 1), v 1 + t * (v 2 - v 1), v 1]
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp <;> ring

theorem ledger (t : ℚ) : Ledger signs signs (shear t) (shear (-t)) := by
  constructor
  · intro u v _ _
    simp [total, signs, shear, Fin.sum_univ_succ]
    ring
  · intro m _
    simp [total, signs, shear, Fin.sum_univ_succ]
  · intro m _
    simp [total, signs, shear, Fin.sum_univ_succ]
  · norm_num [total, signs, shear, Fin.sum_univ_succ]
    exact sub_self ((1 : ℚ) ^ 3)

/-- Both base profiles are (0,0,1,1) for every t. The remaining equation
is necessary even for rational data and everywhere valid duality. -/
theorem sharp (t : ℚ) :
    seventh signs (shear t) (shear (-t)) = -4 * t ∧
      ((∀ f : ℚ → ℚ, ∃ c : ℚ, shear t (f ∘ shear (-t) 1) = c • shear t 1) ↔ t = 0) := by
  have eq : seventh signs (shear t) (shear (-t)) = -4 * t := by
    rw [(ledger t).order_seven]
    simp [total, signs, shear, Fin.sum_univ_succ]
  refine ⟨eq, ?_, ?_⟩
  · intro h
    obtain ⟨c, hc⟩ := h id
    simpa [shear] using congrFun hc 1
  · intro ht
    have ne : ∀ i, signs i ≠ 0 := by decide
    have base (r : ℚ) : shear r 1 ≠ 0 := by
      intro he
      simpa [shear] using congrFun he 3
    exact ((ledger t).preserve (i₀ := 0) (j₀ := 0) rfl rfl ne ne
      (fun _ _ => rfl) (fun _ _ => rfl) (base _) (base _) (by rw [eq, ht, mul_zero])).1

end Example
end
end Max.Hypotheses.Electrostatics.Quartet
