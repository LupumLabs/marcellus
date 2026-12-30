import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFinite

/-! # Exact transfer from quadratic chart counts

The hypothesis prices every finite occupied sample of one quadratic
chart. Beyond that price all nonzero generalized sphere equations on
the observations belong to one proportionality class. The observations
may be an arbitrary set, with no common curve fixed beforehand. For
isolated equilibria the existing rational-curve bound gives the price.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTransfer

open Electrostatics HeightApolloniusForm Curve Polynomial

set_option autoImplicit false
noncomputable section

def Limited (S : Set Space) (K : ℕ) :=
  ∀ (a : Coordinates) (b : ℝ[X]), (∀ j, (a j).natDegree ≤ 2) → b.natDegree ≤ 2 →
    ∀ T : Finset Space, (T : Set Space) ⊆ S → (T : Set Space) ⊆ chart a b → T.card ≤ K

def Holds (S : Set Space) (A : Form) := ∀ x ∈ S, value A x = 0

variable {A B : Form} {S U : Set Space} {K : ℕ}
  {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}

theorem restrict (price : Limited S K) (sub : U ⊆ S) : Limited U K :=
  fun a b ha hb T small => price a b ha hb T (small.trans sub)

theorem transfer (price : Limited S K) (sep : Distinct A B)
    (ha : Holds S A) (hb : Holds S B) : S.encard ≤ K := by
  by_contra! many
  have next : ((K+1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp)).mpr many
  obtain ⟨T,sub,size⟩ := Set.exists_subset_encard_eq next
  have fin := Set.finite_of_encard_eq_coe size
  obtain ⟨a,b,da,db,chart⟩ := HeightApolloniusFinite.cover sep fin
    (fun x hx => ha x (sub hx)) (fun x hx => hb x (sub hx))
  have h := price a b da db fin.toFinset (by simpa using sub) (by simpa using chart)
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at size
  omega

theorem unique (price : Limited S K) (many : K < S.encard) (na : A ≠ 0) (nb : B ≠ 0)
    (ha : Holds S A) (hb : Holds S B) : Same A B := by
  by_contra h
  exact many.not_ge (transfer price ⟨na,nb,h⟩ ha hb)

theorem isolated (iso : S ⊆ isolatedLocus p q) :
    Limited S (curveBound 2 (Fintype.card ι)) := by
  intro a b da db T sub mem
  exact count_rational (p := p) (q := q) da db T mem fun _ hx =>
    ⟨(iso (sub hx)).1,(iso (sub hx)).2.mono fun _ h _ => h⟩

theorem isolated_bound (iso : S ⊆ isolatedLocus p q)
    (sep : Distinct A B) (ha : Holds S A) (hb : Holds S B) :
    S.encard ≤ curveBound 2 (Fintype.card ι) := transfer (isolated iso) sep ha hb

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTransfer
