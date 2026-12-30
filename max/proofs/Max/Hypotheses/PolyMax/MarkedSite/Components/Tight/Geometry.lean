import Max.Hypotheses.PolyMax.MarkedSite.Components
import Max.Hypotheses.PolyMax.MarkedSite.Components.Tight.Product

/-! # Incidence separation outside whole lines and circles

Three equal incidence columns would freeze two squared-distance
ratios. Each infinite fiber would supply a whole equilibrium curve.
The extra label `none` represents infinity with distance form one.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p : ι → Space} {q : ι → ℝ} {S : Set Space}

/-- A necessary condition for infinitely many equilibria outside the
counted lines and circles. For each marked label, the tight sections
containing it have at most one other label in common. -/
structure Obstruction (P : Finset κ → Prop) : Prop where
  cover : FractionalCover (Tight P)
  separate : ∀ i j k : κ, i ≠ j → i ≠ k → j ≠ k →
    ∃ A, Tight P A ∧ i ∈ A ∧ ¬(j ∈ A ∧ k ∈ A)

/-- Each label must belong to at least two distinct tight sections. -/
theorem Obstruction.two {P : Finset κ → Prop} (h : Obstruction P)
    (large : ∀ A, P A → 3 ≤ A.card) (i : κ) :
    ∃ A B, Tight P A ∧ Tight P B ∧ i ∈ A ∧ i ∈ B ∧ A ≠ B := by
  classical
  obtain ⟨A,hA,hi,_⟩ := h.cover.split i
  obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp
    (show 1 < (A.erase i).card by
      rw [Finset.card_erase_of_mem hi]
      have := large A hA.1
      omega)
  obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨ki,hk⟩ := Finset.mem_erase.mp hk
  obtain ⟨B,hB,hit,missing⟩ := h.separate i j k ji.symm ki.symm jk
  exact ⟨A,B,hA,hB,hi,hit,fun eq => missing (eq ▸ And.intro hj hk)⟩

namespace Tight

/-- Projective squared distance in the original chart. -/
def form (p : ι → Space) (a : Option ι) (x : Space) :=
  a.elim 1 (fun i => dist x (p i)^2)

private theorem avoid (inf : S.Infinite) (sub : S ⊆ remainder p q)
    {T : Set Space} (shape : IsLine T ∨ IsCircle T) (incl : S ⊆ T) : False := by
  have mem : T ∈ curves p q := ⟨shape,inf.mono fun x hx => ⟨incl hx,(sub hx).1⟩⟩
  obtain ⟨x,hx⟩ := inf.nonempty
  exact (sub hx).2 (mem_sUnion.mpr ⟨T,mem,incl hx⟩)

private theorem fixed (hp : Function.Injective p) (inf : S.Infinite) (sub : S ⊆ remainder p q)
    {i j : ι} (ij : i ≠ j) {a b : ℝ}
    (left : ∀ x ∈ S, dist x (p i)^2 = a) (right : ∀ x ∈ S, dist x (p j)^2 = b) :
    False := by
  obtain ⟨_,incl,shape⟩ := Resonance.two_centers (hp.ne ij) inf fun x hx y hy =>
    ⟨(left _ hx).trans (left _ hy).symm,(right _ hx).trans (right _ hy).symm⟩
  exact avoid inf sub (.inr shape) incl

private theorem impossible (hp : Function.Injective p) (inf : S.Infinite)
    (sub : S ⊆ remainder p q) {i j k : Option ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {u v : ℝ} (left : ∀ x ∈ S, form p j x = u * form p i x)
    (right : ∀ x ∈ S, form p k x = v * form p i x) : False := by
  have one {a : ℝ} {l : ι} (h : ∀ x ∈ S, (1:ℝ) = a * dist x (p l)^2) :
      ∀ x ∈ S, dist x (p l)^2 = 1 / a := by
    intro x hx
    have ne := left_ne_zero_of_mul (show a * dist x (p l)^2 ≠ 0 by rw [← h _ hx]; exact one_ne_zero)
    exact (eq_div_iff ne).mpr ((mul_comm ..).trans (h x hx).symm)
  cases i <;> cases j <;> cases k <;>
    simp only [form,Option.elim_none,Option.elim_some,mul_one,ne_eq,Option.some.injEq] at *
  all_goals try contradiction
  · exact fixed hp inf sub jk left right
  · exact fixed hp inf sub ik (one left) (fun x hx => by rw [right _ hx,one left x hx])
  · exact fixed hp inf sub ij (one right) (fun x hx => by rw [left _ hx,one right x hx])
  obtain ⟨_,incl,shape⟩ := triple_locus (V := Space) (by simp [Space])
    (hp.ne ij) (hp.ne ik) (hp.ne jk) inf left right
  exact avoid inf sub shape incl

/-- Two finite ratios with a common denominator force a whole curve.
The third label can be infinity. -/
theorem no_triple (hp : Function.Injective p) (inf : S.Infinite)
    (sub : S ⊆ remainder p q) {i j k : Option ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (left : ((fun x => form p j x / form p i x) '' S).Finite)
    (right : ((fun x => form p k x / form p i x) '' S).Finite) : False := by
  let g (x) := (form p j x / form p i x, form p k x / form p i x)
  have small : (g '' S).Finite := (left.prod right).subset <| by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  have nz (x) (hx : x ∈ S) : form p i x ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some l => exact pow_ne_zero _ (dist_ne_zero.mpr ((sub hx).1.1 l))
  apply inf
  apply Set.Finite.of_finite_fibers g small
  intro y _
  by_contra many
  exact impossible hp many (fun _ h => sub h.1) ij ik jk
    (u := y.1) (v := y.2)
    (fun x hx => (div_eq_iff (nz _ hx.1)).mp (congrArg Prod.fst (show g x = y from hx.2)))
    (fun x hx => (div_eq_iff (nz _ hx.1)).mp (congrArg Prod.snd (show g x = y from hx.2)))

/-- A common argument for the original and augmented sets of labels. -/
theorem obstruction {P : Finset κ → Prop} (hp : Function.Injective p)
    (inf : S.Infinite) (sub : S ⊆ remainder p q)
    {f : κ → Option ι} (inj : Function.Injective f) (cover : FractionalCover (Tight P))
    (finite : ∀ i j, (∀ A, Tight P A → i ∈ A → j ∈ A) →
      ((fun x => form p (f j) x / form p (f i) x) '' S).Finite) : Obstruction P := by
  refine ⟨cover,fun i j k ij ik jk => ?_⟩
  by_contra! miss
  exact no_triple hp inf sub (inj.ne ij) (inj.ne ik) (inj.ne jk)
    (finite i j (fun A h hi => (miss A h hi).1))
    (finite i k (fun A h hi => (miss A h hi).2))

end Tight
end
end Max.Hypotheses.PolyMax.MarkedSite.Components
