import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFactors

/-! # Choosing two coprime equations

An irreducible factor of the first equation can be avoided separately
by a polynomial in the bounded space of equations on the remaining sums.
Over the rationals the finite union of the bad linear subspaces cannot
exhaust that space. This gives one second equation simultaneously.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAvoid

open MvPolynomial SixDegree SixShift SixFactors

set_option autoImplicit false
noncomputable section

variable {p : Poly} {A B C₀ : Finset Point}

theorem tests (p : Poly) (hp : p ≠ 0) :
    ∃ s : Finset Poly, (∀ f ∈ s, Irreducible f) ∧
      ∀ g, (∀ f ∈ s, ¬f ∣ g) → IsRelPrime p g := by
  classical
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ p u => exact ⟨∅, by simp, fun _ _ => u.isRelPrime_left⟩
  | h₃ p f nz hf ih =>
    obtain ⟨s, hs, use⟩ := ih nz
    refine ⟨insert f s, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h
      exacts [hf.irreducible, hs a h]
    intro g h
    exact (hf.irreducible.isRelPrime_iff_not_dvd.mpr (h f (Finset.mem_insert_self ..))).mul_left
      (use g fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem choose (hp : p ≠ 0) (V : Submodule ℚ Poly) (own : p ∈ V)
    (each : ∀ f : Poly, Irreducible f → ∃ g ∈ V, ¬ f ∣ g) :
    ∃ g ∈ V, g ≠ 0 ∧ IsRelPrime p g := by
  obtain ⟨s, irr, use⟩ := tests p hp
  let bad (f : s) : Submodule ℚ V :=
    ((Ideal.span {f.val} : Ideal Poly).restrictScalars ℚ).comap V.subtype
  have avoid (f : s) : bad f ≠ ⊤ := by
    obtain ⟨g, mem, ne⟩ := each f (irr _ f.2)
    intro eq
    have m : (⟨g, mem⟩ : V) ∈ bad f := by rw [eq]; exact Submodule.mem_top
    exact ne (Ideal.mem_span_singleton.mp m)
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad avoid
  have h := use g fun f hf dvd => hg ⟨f, hf⟩ (Ideal.mem_span_singleton.mpr dvd)
  by_cases z : g.val = 0
  · rw [z, isRelPrime_zero_right] at h
    exact ⟨p, own, hp, h.isRelPrime_left⟩
  exact ⟨g, g.2, z, h⟩

def space (B C₀ : Finset Point) (d : ℕ) : Submodule ℚ Poly where
  carrier := {f | f.totalDegree ≤ d ∧ ∀ b ∈ B, ∀ c ∈ C₀, eval (c + b) f = 0}
  zero_mem' := by simp
  add_mem' {f g} h k := ⟨(totalDegree_add _ _).trans (max_le h.1 k.1),
    fun b hb c hc => by rw [map_add, h.2 b hb c hc, k.2 b hb c hc, add_zero]⟩
  smul_mem' r f h := ⟨(totalDegree_smul_le _ _).trans h.1,
    fun b hb c hc => by rw [smul_eq_C_mul, map_mul, h.2 b hb c hc, mul_zero]⟩

theorem pair (hp : p ≠ 0) (wide : Wide A p.totalDegree) (zero : 0 ∈ A)
    (hz : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₀, eval (c + b + a) p = 0) :
    ∃ g : Poly, g ≠ 0 ∧ IsRelPrime p g ∧ g.totalDegree ≤ p.totalDegree ∧
      ∀ b ∈ B, ∀ c ∈ C₀, eval (c + b) g = 0 := by
  have mem (a) (ha : a ∈ A) : shift a p ∈ space B C₀ p.totalDegree :=
    ⟨(SixTop.translation a p).le, fun b hb c hc => by rw [eval_shift, hz _ ha _ hb _ hc]⟩
  have own := mem 0 zero
  rw [shift_zero] at own
  obtain ⟨g, h, ne, cop⟩ := choose hp _ own (fun f hf => by
    obtain ⟨a, ha, nd⟩ := escape hp wide hf
    exact ⟨shift a p, mem a ha, nd⟩)
  exact ⟨g, ne, cop, h⟩

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixAvoid
