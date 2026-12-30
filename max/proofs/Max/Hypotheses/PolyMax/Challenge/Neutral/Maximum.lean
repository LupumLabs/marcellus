import Max.Hypotheses.PolyMax.Challenge.Fixed.Gluing

/-! # Comparing the neutral and unrestricted records

Adding one compensating charge preserves the old record as a lower
bound. In the reverse direction the two records have opposite parity.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Neutral

open Electrostatics Set Fixed

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private def totals (n : ℕ) : Set ℕ :=
  {k | ∃ q : Fin n → ℝ, (∀ i, q i ≠ 0) ∧ ∑ i, q i = 0 ∧ record q = k}

/-- Maximum isolated count among neutral signed arrays. -/
def maximum (n : ℕ) : ℕ := sSup (totals n)

@[simp] theorem maximum_one : maximum 1 = 0 := by
  have empty : totals 1 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨q,hq,net,_⟩
    exact hq 0 (by simpa using net)
  simp [maximum,empty]

private theorem bounded (n : ℕ) : BddAbove (totals n) := by
  refine ⟨maxCount n,?_⟩
  rintro _ ⟨q,hq,_,rfl⟩
  exact record_le hq

theorem le_maximum (hq : ∀ i, q i ≠ 0) (net : ∑ i, q i = 0) :
    record q ≤ maximum n :=
  le_csSup (bounded n) ⟨q,hq,net,rfl⟩

theorem isolated_le_maximum (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : ∑ i, q i = 0) : (isolatedLocus p q).encard ≤ maximum n :=
  (isolated_le hp q).trans (ENat.coe_le_coe.mpr (le_maximum hq net))

private theorem extend (hn : 0 < n) :
    ∃ k ∈ totals (n+1), maxCount n ≤ k := by
  obtain ⟨C,_,gp,_,net,size⟩ := maxCount_certified 0 hn
  have le : maxCount n ≤ record (charges C) :=
    ENat.coe_le_coe.mp (size.ge.trans (regular_le gp.injective gp.nondegenerate))
  obtain ⟨u,active,zero,h⟩ := neutral_extension gp.active net
  exact ⟨_,⟨u,active,zero,rfl⟩,le.trans h⟩

theorem lower (hn : 0 < n) : maxCount n ≤ maximum (n+1) := by
  obtain ⟨k,hk,h⟩ := extend hn
  exact h.trans (le_csSup (bounded _) hk)

theorem maximizing (hn : 2 ≤ n) :
    ∃ q : Fin n → ℝ, (∀ i, q i ≠ 0) ∧ (∑ i, q i) = 0 ∧ record q = maximum n := by
  apply Nat.sSup_mem _ (bounded n)
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,hk,_⟩ := extend (n := n) (by omega)
    exact ⟨k,hk⟩

theorem parity (hn : 2 ≤ n) : maximum n % 2 = n % 2 := by
  obtain ⟨q,live,zero,eq⟩ := maximizing hn
  obtain ⟨_,h,_⟩ := Fixed.maximum (by omega) live
  have par := h.parity
  rw [eq,baseline,if_pos zero] at par
  omega

theorem upper (hn : 2 ≤ n) : maximum n < maxCount n := by
  obtain ⟨q,live,_,eq⟩ := maximizing hn
  have le := record_le live
  have even := parity hn
  have odd := maxCount_parity (n := n) (by omega)
  omega

end
end Max.Hypotheses.PolyMax.Challenge.Neutral
