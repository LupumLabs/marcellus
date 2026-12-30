import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixLift

/-! # Primitive exponents and a unit pivot in arbitrary dimension

The common factor is chosen before the permutation. At most n valuation
digits are lost when all the exponents have absolute value at most 2ⁿ.
Trivial bases are allowed, as are zero and negative exponents.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPrimitive

open SixMatrix OneUnit

set_option autoImplicit false
noncomputable section

variable {d p s n H g : ℕ} {γ : Roots d} {b c : Keys d}

def Primitive (c : Keys d) : Prop := ∀ a : ℕ, (∀ i, (a : ℤ) ∣ c i) → a = 1

theorem extract (ne : c ≠ 0) (key : ∀ i, (c i).natAbs ≤ 2 ^ n) :
    ∃ (g : ℕ) (b : Keys d), 0 < g ∧ g ≤ 2 ^ n ∧ Primitive b ∧
      (∀ i, (b i).natAbs ≤ 2 ^ n) ∧ ∀ i, c i = (g : ℤ) * b i := by
  let g := Finset.univ.gcd fun i => (c i).natAbs
  have dvd (i) : g ∣ (c i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
  have pos : 0 < g := by
    by_contra! bad
    apply ne
    funext i
    have h := dvd i
    simpa [Nat.eq_zero_of_le_zero bad] using h
  have le : g ≤ 2 ^ n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (dvd i)).trans (key i)
  choose b rel using fun i => Int.natCast_dvd.mpr (dvd i)
  have magn (i) : (c i).natAbs = g * (b i).natAbs := by
    rw [rel, Int.natAbs_mul, Int.natAbs_natCast]
  refine ⟨g, b, pos, le, ?_, ?_, rel⟩
  · intro a div
    have h : g * a ∣ g := by
      apply Finset.dvd_gcd
      intro i _
      rw [magn]
      exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd.mp (div i))
    apply Nat.dvd_one.mp
    apply Nat.dvd_of_mul_dvd_mul_left pos
    rwa [mul_one]
  intro i
  exact (Nat.le_mul_of_pos_left _ pos).trans ((magn i).ge.trans (key i))

theorem factor (γ : Roots d) (rel : ∀ i, c i = (g : ℤ) * b i) :
    form γ c = form γ b ^ g := by
  rw [form, form, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [rel i, mul_comm, zpow_mul, zpow_natCast]

theorem permute (h : Primitive c) (e : Equiv.Perm (Fin (d + 1))) :
    Primitive (c ∘ e) := by
  intro a ha
  apply h a
  intro i
  simpa using ha (e.symm i)

theorem relabel (γ : Roots d) (c : Keys d) (e : Equiv.Perm (Fin (d + 1))) :
    form (γ ∘ e) (c ∘ e) = form γ c := Equiv.prod_comp e fun i => γ i ^ c i

theorem pair {c : Keys 1} (h : Primitive c) : IsCoprime (c 0) (c 1) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  apply h
  intro i
  rw [Int.natCast_dvd]
  fin_cases i
  · exact Nat.gcd_dvd_left ..
  exact Nat.gcd_dvd_right ..

variable [hp : Fact p.Prime]

structure Data (p : ℕ) [Fact p.Prime] (s n H : ℕ) (γ : Roots d) (c : Keys d) : Prop where
  pos : ∀ i, 0 < γ i
  units : ∀ i, Principal p s (γ i)
  height : ∀ i, OneClear.height (γ i) ≤ 2 ^ H
  key : ∀ i, (c i).natAbs ≤ 2 ^ n
  nontrivial : form γ c ≠ 1

theorem pivot (h : Primitive c) : ∃ i, ¬(p : ℤ) ∣ c i := by
  by_contra! hg
  exact hp.out.ne_one (h p hg)

theorem normalize (hs : 0 < s) (even : p = 2 → 2 ≤ s) (h : Data p s n H γ c) :
    ∃ (β : Roots d) (b : Keys d), Data p s n H β b ∧ Primitive b ∧
      ¬(p : ℤ) ∣ b (Fin.last d) ∧
      padicValRat p (form γ c - 1) ≤ padicValRat p (form β b - 1) + n := by
  have ne : c ≠ 0 := by
    intro z
    exact h.nontrivial (by simp [form, z])
  obtain ⟨g, b, pg, le, prim, key, rel⟩ := extract ne h.key
  obtain ⟨i, hi⟩ := pivot (p := p) prim
  let e := Equiv.swap (Fin.last d) i
  have nz : form γ b ^ g ≠ 1 := (factor γ rel).symm ▸ h.nontrivial
  have nz' : form γ b ≠ 1 := fun bad => nz (by rw [bad, one_pow])
  refine ⟨γ ∘ e, b ∘ e, ⟨fun j => h.pos _, fun j => h.units _, fun j => h.height _,
    fun j => key _, ?_⟩, permute prim e, ?_, ?_⟩
  · rwa [relabel]
  · simpa [e] using hi
  rw [relabel, factor γ rel, SixLift.exact_loss hs even pg (SixRational.positive h.pos b)
    (SixLift.principal hs h.units b) nz]
  exact add_le_add_right (Nat.cast_le.mpr (SixLift.bounded pg le)) _

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPrimitive
