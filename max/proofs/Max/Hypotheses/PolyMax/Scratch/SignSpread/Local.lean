import Max.Hypotheses.PolyMax.Scratch.SignSpread.Many
import Max.Hypotheses.PolyMax.Resolution.Component
import Mathlib.Combinatorics.Pigeonhole

/-! # A common transport obstruction inside a single small-field component

The initial roots are in a connected component of the field sublevel
at an exponentially large number of bits. No metric diameter bound
on this component is assumed. Each reversal tests the entire regular
continuation, regardless of where it might move the root.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Local

open Filter Electrostatics Challenge Chamber Height Cube Physical

set_option autoImplicit false
noncomputable section

open Rate Rates Many Resolution.Component Conditioned

variable {n d : ℕ}

def Together [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (j : ℕ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, y ∈ connectedComponentIn (smallField p q (tau j)) x

theorem select :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ {T : Finset Space} {L : Vertex n}, Block p q L T →
      ∀ j : ℕ, C*n*(2^j+1)^3*2^j < T.card →
      ∃ U ⊆ T, 2^j < U.card ∧ Block p q L U ∧ Together p q U j := by
  classical
  obtain ⟨C,bd⟩ := Resolution.Component.bound
  refine ⟨C,?_⟩
  intro n _ p q live T L h j many
  let Z := nodes p live (T : Set Space) j
  let f (x : Space) := connectedComponentIn (smallField p q (tau j)) x
  have mem (x) (hx : x ∈ T) : f x ∈ Z :=
    (Resolution.Component.member p live _).mpr ⟨x,⟨hx,root_core live (h x hx).1.1⟩,rfl⟩
  have card : Z.card ≤ C*n*(2^j+1)^3 := by
    have le := bd p live (T : Set Space) j
    rw [(Resolution.Component.finite p live _ _).encard_eq_coe_toFinset_card,
      ENat.coe_le_coe] at le
    exact le
  obtain ⟨A,_,size⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    mem ((Nat.mul_le_mul_right _ card).trans_lt many)
  refine ⟨_,Finset.filter_subset ..,size,fun x hx => h x (Finset.mem_filter.mp hx).1,?_⟩
  intro x hx y hy
  obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
  change y ∈ f x
  rw [(Finset.mem_filter.mp hx).2,← ey]
  exact mem_connectedComponentIn (core_small live (root_core live (h y hy).1.1))

/-- A common root cluster on one signing of one maximizing integer array. -/
def Bad (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∃ (a : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ), Instance a b ∧
    ∃ (s L : Vertex n) (T : Finset Space), s.card < n-allowance n d ∧
      L.card = labels n d ∧ L ⊆ sᶜ ∧ 2^depth n d < T.card ∧
      Block (latticeSite ∘ b) (change (fun i => (a i : ℝ)) s) L T ∧
      Together (latticeSite ∘ b) (change (fun i => (a i : ℝ)) s) T (depth n d)

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Bad n d := by
  obtain ⟨C,select⟩ := select
  filter_upwards [Many.necessary hd,Rates.eventual C hd] with n pick sizes
  intro high
  have hn : 0 < n := by have := sizes.1; omega
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,b,inst⟩ := record hn
  obtain ⟨s,L,T,fresh,len,sub,pop,h⟩ := pick high inst
  have live := (inst.regular (mask s)).active (⟨0,hn⟩ : Fin n)
  obtain ⟨U,_,large,test,one⟩ := select _ ⟨_,live⟩ h _
    ((Rates.fit C n _ sizes.2.2.1 sizes.2.2.2).trans_lt pop)
  exact ⟨hn,a,b,inst,s,L,U,fresh,len,sub,large,test,one⟩

theorem sufficient (h : Bad n d) : 2^depth n d < maxCount n := by
  obtain ⟨hn,a,b,inst,s,L,T,_,_,_,pop,failed,_⟩ := h
  apply pop.trans_le
  refine le_trans ?_ (Obstruction.upper inst s)
  unfold Obstruction.population
  rw [← Failure.size]
  exact Finset.card_le_card fun x hx =>
    (Failure.member inst.regular s x).mpr (failed x hx).1

/-- The open exclusion is equivalent to subexponential Maxwell. -/
def Exclusion : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Bad n d

theorem criterion : Exclusion ↔ Subexp := by
  constructor
  · intro h d hd
    filter_upwards [h d hd,necessary hd] with n out inside
    exact le_of_not_gt fun high => out (inside high)
  intro h d hd
  filter_upwards [h (64*d) (by omega)] with n le
  exact fun bad => le.not_gt (sufficient bad)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Local
