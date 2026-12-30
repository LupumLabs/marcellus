import Max.Hypotheses.PolyMax.Balance.PowerKernel.Rolle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Interpolation by translated real powers

Every square minor with distinct slopes and abscissas in the positive
domain has full rank. In a fixed finite-dimensional space, more sampled
rows than the dimension therefore force the entire space of functions
of the slope, including repeated slopes and nonzero column scalings.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset Module

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {β : ℝ}

def row (β : ℝ) (d u : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => d i * value β t (u i)

omit [Fintype ι] in
/-- The rows are independent up to the number of distinct arguments.
It suffices to exhibit a finite subset of the attained arguments. -/
theorem independent {κ : Type*} [Fintype κ] {t : κ → ℝ} {d u : ι → ℝ}
    (hb : 0 < β) (inj : Function.Injective t) (hd : ∀ i, d i ≠ 0)
    (pos : ∀ j i, 0 < 1 + t j * u i) (s : Finset ℝ)
    (attained : (s : Set ℝ) ⊆ Set.range u) (size : Fintype.card κ ≤ s.card) :
    LinearIndependent ℝ (fun j => row β d u (t j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq j
  by_contra ne
  refine (not_lt_of_ge size) ?_
  change s.card < (univ : Finset κ).card
  apply count (c := c) inj hb _ _ ⟨j, mem_univ _, ne⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := attained hx
    exact fun k _ => pos k i
  intro x hx
  obtain ⟨i, rfl⟩ := attained hx
  have h := congrFun eq i
  simp only [Finset.sum_apply, Pi.smul_apply, row, smul_eq_mul, Pi.zero_apply] at h
  apply mul_left_cancel₀ (hd i)
  rw [Finset.mul_sum, mul_zero]
  simpa only [mul_left_comm (d i)] using h

/-- Square interpolation with arbitrary data at distinct arguments. -/
theorem interpolate {s t : Finset ℝ} (hb : 0 < β)
    (pos : ∀ y ∈ t, ∀ x ∈ s, 0 < 1 + y * x) (size : t.card = s.card)
    (f : ℝ → ℝ) : ∃ c : ↥t → ℝ, ∀ x ∈ s, ∑ j : ↥t, c j * value β j x = f x := by
  let rows (j : ↥t) : ↥s → ℝ := row β (fun _ => 1) Subtype.val j
  have independentRows : LinearIndependent ℝ rows := by
    refine independent (t := (Subtype.val : ↥t → ℝ)) hb Subtype.val_injective
      (fun _ => one_ne_zero) (fun j i => pos j j.property i i.property)
      s (fun y hy => ⟨⟨y, hy⟩, rfl⟩) ?_
    rw [Fintype.card_coe, size]
  have top : Submodule.span ℝ (Set.range rows) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card independentRows, finrank_pi, Fintype.card_coe,
      Fintype.card_coe, size]
  have mem : (fun i : ↥s => f i) ∈ Submodule.span ℝ (Set.range rows) := by rw [top]; trivial
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  refine ⟨c, fun x hx => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rows, row, one_mul]
    using congrFun eq ⟨x, hx⟩

/-- More rows than dimensions force every function of the argument
into the same space after applying the original column scalings. -/
theorem mem_of_many {d u : ι → ℝ} {T : Finset ℝ} {W : Submodule ℝ (ι → ℝ)}
    (hb : 0 < β) (hd : ∀ i, d i ≠ 0) (pos : ∀ t ∈ T, ∀ i, 0 < 1 + t * u i)
    (rows : ∀ t ∈ T, row β d u t ∈ W) (many : finrank ℝ W < T.card) (f : ℝ → ℝ) :
    (fun i => d i * f (u i)) ∈ W := by
  classical
  let S := Finset.univ.image u
  have attained : (S : Set ℝ) ⊆ Set.range u := by simp [S]
  have card : S.card ≤ T.card := by
    by_contra! lt
    have ind := independent (t := (Subtype.val : ↥T → ℝ)) hb Subtype.val_injective hd
      (fun j i => pos j j.property i) S attained (by rw [Fintype.card_coe]; exact lt.le)
    have sub : Submodule.span ℝ (Set.range (fun j : ↥T => row β d u j)) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact rows j j.property
    have bound := Submodule.finrank_mono sub
    rw [finrank_span_eq_card ind, Fintype.card_coe] at bound
    exact many.not_ge bound
  obtain ⟨s, sub, hs⟩ := Finset.exists_subset_card_eq card
  obtain ⟨c, hc⟩ := interpolate (s := S) (t := s) hb
    (fun y hy x hx => by
      obtain ⟨i, rfl⟩ := attained hx
      exact pos y (sub hy) i) hs f
  have eq : (fun i => d i * f (u i)) = ∑ j : ↥s, c j • row β d u j := by
    funext i
    rw [← hc (u i) (Finset.mem_image_of_mem u (mem_univ i)), Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [eq]
  exact W.sum_mem fun j _ => W.smul_mem _ (rows j (sub j.property))

end
end Max.Hypotheses.PolyMax.PowerKernel
