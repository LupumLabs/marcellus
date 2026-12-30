import Max.Hypotheses.PolyMax.Sheet.Soft.Pole
import Max.Hypotheses.PolyMax.Sheet.Soft.Outer

/-! # Extra simple zeros of the softened field

The same small positive parameter works for any finite collection of
original simple equilibria. There is one more simple zero at each former
pole, and a further escaping zero when the total charge is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Soft

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {α : Type*} [Fintype α] {x : α → Space}

/-- The original branches and the pole branches have distinct finite
limits. No assumption on the total charge is needed in this part. -/
theorem bounded (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (j : Fin n)
    (inj : Function.Injective x) (reg : ∀ a, Nondegenerate p q (x a)) :
    ∃ g : α ⊕ Fin n → ℝ → Space, (∀ a, g a 0 = Sum.elim x p a) ∧
      (∀ a, ContinuousAt (g a) 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun a => g a t) ∧
        ∀ a, Simple (soft p q j t) (g a t) := by
  choose u base cont good using fun a => original j (reg a)
  choose v pole smooth extra using fun i => Pole.branch hp j i (hq i)
  let g := Sum.elim u v
  have limit (a) : g a 0 = Sum.elim x p a := by
    cases a with
    | inl a => exact base a
    | inr i => exact pole i
  have c (a) : ContinuousAt (g a) 0 := by
    cases a with
    | inl a => exact cont a
    | inr i => exact smooth i
  have distinct : Function.Injective (fun a => g a 0) := by
    simp only [limit]
    exact inj.sumElim hp fun a i => (reg a).1.1 i
  refine ⟨g,limit,c,((eventually_injective_family c distinct).filter_mono nhdsWithin_le_nhds).and
    (eventually_all.mpr fun a => ?_)⟩
  cases a with
  | inl a => exact good a
  | inr i => exact extra i

/-- Each original simple equilibrium retains a label on the left.
On the right, some i labels the new zero near site i and none labels
the additional zero escaping to infinity. -/
theorem augment (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i ≠ 0) (j : Fin n)
    (inj : Function.Injective x) (reg : ∀ a, Nondegenerate p q (x a)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : α ⊕ Option (Fin n) → Space, Function.Injective y ∧
      ∀ a, soft p q j t (y a) = 0 ∧ Function.Bijective (fderiv ℝ (soft p q j t) (y a)) := by
  obtain ⟨g,_,cont,roots⟩ := bounded hp hq j inj reg
  obtain ⟨v,base,cv,outer⟩ := Outer.branch p mass j
  have sep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, t • g a t ≠ v t := by
    refine eventually_all.mpr fun a => ?_
    exact ((continuousAt_id.smul (cont a)).ne_iff_eventually_ne cv).mp
      (by simpa [base] using (Outer.center_ne mass).symm)
  filter_upwards [roots,outer,sep.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t ⟨distinct,old⟩ far different (ht : 0 < t)
  have ne (a) : g a t ≠ t⁻¹ • v t := by
    intro eq
    apply different a
    rw [eq,smul_inv_smul₀ ht.ne']
  let y : α ⊕ Option (Fin n) → Space := Sum.elim (fun a => g (.inl a) t)
    (fun i => i.elim (t⁻¹ • v t) (fun k => g (.inr k) t))
  refine ⟨y,?_,?_⟩
  · refine Function.Injective.sumElim (fun a b eq => Sum.inl.inj (distinct
      (a₁ := .inl a) (a₂ := .inl b) eq)) ?_ ?_
    · rintro (_ | a) (_ | b) eq
      · rfl
      · exact (ne (.inr b) eq.symm).elim
      · exact (ne (.inr a) eq).elim
      · exact congrArg some (Sum.inr.inj (distinct (a₁ := .inr a) (a₂ := .inr b) eq))
    · rintro a (_ | b) eq
      · exact ne (.inl a) eq
      · exact Sum.inl_ne_inr (distinct (a₁ := .inl a) (a₂ := .inr b) eq)
  · rintro (a | (_ | i))
    · exact old (.inl a)
    · exact far
    · exact old (.inr i)

end
end Max.Hypotheses.PolyMax.Sheet.Soft
