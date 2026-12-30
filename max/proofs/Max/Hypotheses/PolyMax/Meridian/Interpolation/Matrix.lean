import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Independent sample columns and interpolation

The hypothesis is a lower bound on the length of any nontrivial
relation of sample columns. Square interpolation and a unique relation
up to scale on one additional sample follow by finite-dimensional duality.
The row type may be empty.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

def Independent (D : Set ℝ) (R : ι → ℝ → ℝ) : Prop :=
  ∀ {m : ℕ} (t q : Fin m → ℝ), Function.Injective t → (∀ j, t j ∈ D) →
    (∃ j, q j ≠ 0) → (∀ r, ∑ j, q j * R r (t j) = 0) → Fintype.card ι < m

private def linear {α β : Type*} [Fintype α] (M : α → β → ℝ) :
    (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun c j := ∑ i, c i * M i j
  map_add' c d := by ext j; simp [add_mul, sum_add_distrib]
  map_smul' s c := by ext j; simp [mul_assoc, mul_sum]

variable {D : Set ℝ} {R : ι → ℝ → ℝ} {m : ℕ} {t q : Fin m → ℝ}

theorem pairing (R : ι → ℝ → ℝ) (t q : Fin m → ℝ) (c : ι → ℝ) :
    ∑ j, q j * ∑ r, c r * R r (t j) = ∑ r, c r * ∑ j, q j * R r (t j) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem Independent.column_injective (h : Independent D R) (size : m ≤ Fintype.card ι)
    (inj : Function.Injective t) (inside : ∀ j, t j ∈ D) :
    Function.Injective (linear fun j r => R r (t j)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  funext j
  by_contra nz
  exact size.not_gt (h t p inj inside ⟨j,nz⟩ fun r => congrFun hp r)

theorem Independent.square (h : Independent D R) (size : m = Fintype.card ι)
    (inj : Function.Injective t) (inside : ∀ j, t j ∈ D) :
    Function.Bijective (fun c : ι → ℝ => fun j => ∑ r, c r * R r (t j)) := by
  classical
  have dims : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (ι → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, size]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp
    (h.column_injective size.le inj inside)
  let A := linear fun r j => R r (t j)
  have one : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext r
    obtain ⟨p,hp⟩ := onto (Pi.single r 1)
    have e := pairing R t p c
    have vanish (j) : ∑ s, c s * R s (t j) = 0 := congrFun hc j
    have delta (s) : ∑ j, p j * R s (t j) = (Pi.single r 1 : ι → ℝ) s := congrFun hp s
    simpa [vanish,delta,Pi.single_apply] using e.symm
  exact ⟨one,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims.symm).mp one⟩

/-- Distinct zeros of any nontrivial linear combination of the rows. -/
theorem Independent.zero_bound (h : Independent D R) (c : ι → ℝ) (nz : ∃ r, c r ≠ 0)
    (T : Finset ℝ) (inside : ∀ x ∈ T, x ∈ D) (zeros : ∀ x ∈ T, ∑ r, c r * R r x = 0) :
    T.card < Fintype.card ι := by
  by_contra! ge
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (Fintype.card ι)) ≤ Fintype.card T by simpa)
  let u := fun j => (e j).val
  have inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have eq : c = 0 := (h.square rfl inj fun j => inside _ (e j).property).1
    (by funext j; simpa [u] using zeros _ (e j).property)
  obtain ⟨r,hr⟩ := nz
  exact hr (congrFun eq r)

/-- A nonzero relation of minimum possible length uses every sample. -/
theorem Independent.full_support (h : Independent D R) (size : m = Fintype.card ι + 1)
    (inj : Function.Injective t) (inside : ∀ j, t j ∈ D) (nz : ∃ j, q j ≠ 0)
    (null : ∀ r, ∑ j, q j * R r (t j) = 0) : ∀ j, q j ≠ 0 := by
  subst m
  intro j hj
  obtain ⟨i,hi⟩ := nz
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (show i ≠ j from fun e => hi (e.symm ▸ hj))
  apply lt_irrefl (Fintype.card ι)
  refine h (t ∘ j.succAbove) (q ∘ j.succAbove) (inj.comp Fin.succAbove_right_injective)
    (fun _ => inside _) ⟨l,by simpa [hl] using hi⟩ fun r => ?_
  simpa [Fin.sum_univ_succAbove _ j, hj] using null r

/-- On one additional sample there is a full-support annihilating
vector. All relations, including zero, are its scalar multiples. -/
theorem Independent.annihilator (h : Independent D R) (size : m = Fintype.card ι + 1)
    (inj : Function.Injective t) (inside : ∀ j, t j ∈ D) :
    ∃ q : Fin m → ℝ, (∀ j, q j ≠ 0) ∧ (∀ r, ∑ j, q j * R r (t j) = 0) ∧
      ∀ p : Fin m → ℝ, (∀ r, ∑ j, p j * R r (t j) = 0) → ∃ c : ℝ, p = c • q := by
  let A := linear fun j r => R r (t j)
  have noninj : ¬ Function.Injective A := by
    intro one
    have le := LinearMap.finrank_le_finrank_of_injective one
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, size] at le
    exact Nat.not_succ_le_self _ le
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at noninj
  push Not at noninj
  obtain ⟨q,hq,nq⟩ := noninj
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nq
  have null (r) : ∑ j, q j * R r (t j) = 0 := congrFun hq r
  refine ⟨q,h.full_support size inj inside ⟨i,hi⟩ null,null,fun p hp => ?_⟩
  let c := p i / q i
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra bad
  have nz := Function.ne_iff.mp bad
  apply h.full_support size inj inside nz _ i
  · change p i - c * q i = 0
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm
  · intro r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib,
      mul_assoc, ← mul_sum, hp, null, mul_zero, sub_zero]

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation
