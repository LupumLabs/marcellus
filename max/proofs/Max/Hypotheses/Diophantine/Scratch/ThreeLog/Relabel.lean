import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Ordinary

/-! # Choosing a unit coordinate

Primitivity supplies a unit at each prime separately. Simultaneously permute the
bases and exponents, apply the determinant alternative, and pull the orthogonal
relation back to the original order. This leaves every coordinate available
for a subsequent height argument.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Relabel

open Pullback Character Schedule Envelope Ordinary
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

abbrev Perm := Equiv.Perm (Fin 3)

variable {p s n B L : ℕ} {γ c a : Triple}

theorem primitive_iff (c : Triple) : IsPrimitive3 c ↔
    ∀ d : ℕ, (∀ i, (d : ℤ) ∣ c i) → d = 1 := by
  let g := Nat.gcd (c 0).natAbs (Nat.gcd (c 1).natAbs (c 2).natAbs)
  have iff' (d : ℕ) : d ∣ g ↔ ∀ i, (d : ℤ) ∣ c i := by
    simp only [g, Nat.dvd_gcd_iff, Int.natCast_dvd]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩ i
      fin_cases i
      exacts [h₀, h₁, h₂]
    exact fun h => ⟨h 0, h 1, h 2⟩
  change g = 1 ↔ _
  refine ⟨fun h d hd => Nat.dvd_one.mp ((iff' d).mpr hd |>.trans (dvd_of_eq h)), ?_⟩
  exact fun h => h g ((iff' g).mp (dvd_refl _))

theorem pivot (h : IsPrimitive3 c) (hp : p.Prime) : ∃ i, ¬(p : ℤ) ∣ c i := by
  by_contra! bad
  exact hp.ne_one ((primitive_iff c).mp h p bad)

theorem primitive (h : IsPrimitive3 c) (e : Perm) : IsPrimitive3 (c ∘ e) := by
  rw [primitive_iff] at h ⊢
  intro d hd
  exact h d (fun i => by simpa only [Function.comp_apply, e.apply_symm_apply] using hd (e.symm i))

theorem le_norm {d : Triple} {B : ℕ} (h : ∀ i, (d i).natAbs ≤ B) : vecInfNorm d ≤ B :=
  max_le (h 0) (max_le (h 1) (h 2))

theorem norm (c : Triple) (e : Perm) : vecInfNorm (c ∘ e) = vecInfNorm c := by
  apply Nat.le_antisymm
  · exact le_norm fun i => size le_rfl (e i)
  apply le_norm
  intro i
  simpa only [Function.comp_apply, e.apply_symm_apply] using
    size (le_refl (vecInfNorm (c ∘ e))) (e.symm i)

theorem prod (γ : Triple) (e : Perm) : product (γ ∘ e) = product γ := by
  simpa only [product, Function.comp_apply, Fin.prod_univ_three] using
    Equiv.prod_comp e (fun j => (γ j).natAbs)

theorem monomial (γ c : Triple) (e : Perm) :
    Cleared.weight (γ ∘ e) (positive (c ∘ e)) = Cleared.weight γ (positive c) := by
  simpa only [Cleared.weight, positive, Function.comp_apply, Fin.prod_univ_three] using
    Equiv.prod_comp e (fun j => γ j ^ (c j).toNat)

theorem diff (γ c : Triple) (e : Perm) :
    difference (γ ∘ e) (c ∘ e) = difference γ c := by
  rw [difference, monomial, show -(c ∘ e) = (-c) ∘ e by rfl, monomial]
  rfl

theorem orthogonal (h : Orthogonal a c) (e : Perm) : Orthogonal (a ∘ e) (c ∘ e) := by
  have q := Equiv.sum_comp e (fun j => a j * c j)
  simp only [Fin.sum_univ_three] at q
  exact q.trans h

theorem relation (e : Perm) (h : Relation (c ∘ e) L) : Relation c L := by
  obtain ⟨a, ha, horth, hs⟩ := h
  refine ⟨a ∘ e.symm, primitive ha e.symm, ?_, by rwa [norm]⟩
  have q := orthogonal horth e.symm
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at q

variable {S : RealLogSpec}

theorem data (h : Data S p s n B γ c) (e : Perm) : Data S p s n B (γ ∘ e) (c ∘ e) :=
  ⟨h.depth, h.even, h.large, h.pos, h.ceil, fun i => h.bases (e i), by rw [prod]; exact h.prod,
    fun i => h.principal (e i), by rw [norm]; exact h.height, primitive h.primitive e,
    by rw [diff]; exact h.nonzero⟩

/-- No prescribed pivot and no final permutation of the relation. -/
theorem alternative [hp : Fact p.Prime] (h : Data S p s n B γ c) (hg : ∀ i, 1 < γ i) :
    padicValInt p (difference γ c) < cutoff s n ∨ Relation c (100 * n) := by
  obtain ⟨i, hi⟩ := pivot h.primitive hp.out
  let e : Perm := Equiv.swap i 2
  have he : ¬(p : ℤ) ∣ (c ∘ e) 2 := by simpa [e] using hi
  have a := Ordinary.alternative (data h e) (hg (e 0)) he
  rw [diff] at a
  exact a.imp_right (relation e)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Relabel
