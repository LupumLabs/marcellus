import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveShared

/-! # No individual labels in one shared chart

For any finite nonempty real sample of equilibria, retain at least
one row per n(34n+1)·2^76 original rows. One common ordinary ball or
one common reciprocal cone interpolates every retained label and row
jointly. The same coordinates work for all anchors and signed moments,
including singular roots. The factor two above the geometric selection
accounts for the single mass comparison in a reciprocal cone.

No determinant lower bound, transverse gain, arithmetic height or
separation between distinct sites is used for this selection.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveSelection

open Electrostatics LiftProject HeightAdaptiveRows HeightAdaptiveShared
open HeightAdaptiveWedge Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {S : Finset Space}

def Common (p : Fin n → Space) (q : Fin n → ℝ) (S : Finset Space) :=
  ∃ (v : S → Space) (z : S → ℝ), Chart p q Subtype.val v z

theorem tighten (live : ∃ i, q i ≠ 0) (roots : ∀ x ∈ S, Equilibrium p q x)
    (ne : S.Nonempty) (pool : Shared p 0 0 S) :
    ∃ A ⊆ S, A.Nonempty ∧ S.card ≤ 2*A.card ∧ Common p q A := by
  rcases pool with ⟨c,hc,band⟩|⟨c,A,U,T,up,tp,rows,E,size,clear⟩
  · exact ⟨S,Subset.rfl,ne,by omega,direct (roots c hc).1 live Subtype.val_injective
      (fun i => roots i i.property) (fun i => band _ i.property)⟩
  have empty := card_eq_zero.mp (show E.card = 0 by omega)
  subst E
  have good : HeightLaurentWeight.Clear (A ∘ p) (A c) U T :=
    fun i hi => (clear i (notMem_empty _)).resolve_left hi
  obtain ⟨B,sub,pos,pay,h⟩ := HeightAdaptiveRadialPick.select
    (x := A) up tp good ne rows q
  exact ⟨B,sub,pos,pay,annular A Subtype.val_injective
    (fun i => roots i (sub i.property)) h⟩

def tax (n : ℕ) := n * (34*n+1) * 2^76

theorem select (live : ∃ i, q i ≠ 0) (roots : ∀ x ∈ S, Equilibrium p q x)
    (ne : S.Nonempty) :
    ∃ A ⊆ S, A.Nonempty ∧ S.card ≤ tax n * A.card ∧ Common p q A := by
  obtain ⟨T,inc,pos,pool,price⟩ := HeightAdaptivePool.select
    (p := p) (fun x hx => (roots x hx).1) ne 0 0
  obtain ⟨A,sub,keep,pay,chart⟩ := tighten live (fun x hx => roots x (inc hx)) pos pool
  refine ⟨A,sub.trans inc,keep,?_,chart⟩
  simp only [Nat.zero_add,one_mul] at price
  apply price.trans
  apply (Nat.mul_le_mul_left _ pay).trans_eq
  unfold tax HeightAdaptivePool.overhead
  ring

theorem bound (live : ∃ i, q i ≠ 0) (roots : ∀ x ∈ S, Equilibrium p q x) {B : ℕ}
    (chart : ∀ A ⊆ S, A.Nonempty → Common p q A → A.card ≤ B) :
    S.card ≤ tax n * B := by
  rcases S.eq_empty_or_nonempty with eq|ne
  · simp [eq]
  obtain ⟨A,sub,pos,pay,w⟩ := select live roots ne
  exact pay.trans (Nat.mul_le_mul_left _ (chart A sub pos w))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveSelection
