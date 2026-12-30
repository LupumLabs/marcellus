import Max.Hypotheses.PolyMax.Lone.Dual.Rigid
import Mathlib.Data.Set.Card

/-! # Rigid pieces: the minima of charges of a family, counted by pieces

Rigidity of sites (`Dual.Rigid`) compares any two minima of any two
positive charge vectors. Four coplanar sites are not rigid in general:
three equal charges at an equilateral triangle and a small charge at its
centre have three minima in the plane. So the comparison is asked here
only of charge vectors of a set V and of points of a set K
(`Dual.RigidOn`). With V and K everything it is rigidity
(`Dual.rigidOn_univ`), and it passes to smaller V and K
(`Dual.RigidOn.mono`).

Positive charges of V have at most one equilibrium in a rigid piece K at
which the second derivative of the potential is positive on the nonzero
vectors of S (`Dual.RigidOn.subsingleton`). So if pieces K j indexed by
a finite type are each rigid for V, positive charges of V have at most
as many such equilibria in the union of the pieces as there are pieces
(`Dual.pieces`).

The library proves `Dual.RigidOn` for no sites and no piece.
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {κ : Type*} [Fintype κ] {s : κ → Space} {S : Submodule ℝ Space}
  {V V' : Set (κ → ℝ)} {K K' : Set Space}

/-- Sites are rigid on S for the charges of V and the points of K when, for positive charges
t and t' of V, an equilibrium z of t in K and a different equilibrium y of t' in K, at each
of which the second derivative of its own potential is positive on the nonzero directions
of S, satisfy U_t(z) < U_t(y). -/
def RigidOn (s : κ → Space) (S : Submodule ℝ Space) (V : Set (κ → ℝ)) (K : Set Space) : Prop :=
  ∀ (t t' : κ → ℝ) (z y : Space), t ∈ V → t' ∈ V → z ∈ K → y ∈ K →
    (∀ i, 0 < t i) → (∀ i, 0 < t' i) → Equilibrium s t z → Equilibrium s t' y →
    (∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]) →
    (∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t') y ![a, a]) →
    z ≠ y → Kelvin.potential s t z < Kelvin.potential s t y

/-- Rigidity is rigidity for all charges and all points. -/
theorem rigidOn_univ : RigidOn s S Set.univ Set.univ ↔ Rigid s S :=
  ⟨fun h t t' z y pt pt' ez ey hz hy ne =>
    h t t' z y trivial trivial trivial trivial pt pt' ez ey hz hy ne,
    fun h t t' z y _ _ _ _ pt pt' ez ey hz hy ne => h t t' z y pt pt' ez ey hz hy ne⟩

/-- Rigidity for charges of V and points of K passes to subsets of V and of K. -/
theorem RigidOn.mono (rigid : RigidOn s S V K) (hV : V' ⊆ V) (hK : K' ⊆ K) :
    RigidOn s S V' K' :=
  fun t t' z y mt mt' mz my => rigid t t' z y (hV mt) (hV mt') (hK mz) (hK my)

/-- Positive charges of V have at most one equilibrium in a rigid piece K at which the
second derivative of the potential is positive on the nonzero directions of S. -/
theorem RigidOn.subsingleton (rigid : RigidOn s S V K) {t : κ → ℝ} (mem : t ∈ V)
    (pos : ∀ i, 0 < t i) :
    {z | z ∈ K ∧ Equilibrium s t z ∧
      ∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]}.Subsingleton := by
  intro z hz y hy
  by_contra ne
  exact lt_asymm (rigid t t z y mem mem hz.1 hy.1 pos pos hz.2.1 hy.2.1 hz.2.2 hy.2.2 ne)
    (rigid t t y z mem mem hy.1 hz.1 pos pos hy.2.1 hz.2.1 hy.2.2 hz.2.2 (Ne.symm ne))

/-- Let the pieces K j, indexed by a finite type, each be rigid for the charges of V. Then
positive charges of V have at most as many equilibria in the union of the pieces, at which
the second derivative of the potential is positive on the nonzero directions of S, as
there are pieces. -/
theorem pieces {J : Type*} [Fintype J] {K : J → Set Space}
    (rigid : ∀ j, RigidOn s S V (K j)) {t : κ → ℝ} (mem : t ∈ V) (pos : ∀ i, 0 < t i) :
    {z | (∃ j, z ∈ K j) ∧ Equilibrium s t z ∧
      ∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]}.encard ≤
        (Fintype.card J : ℕ∞) := by
  classical
  set M := {z | (∃ j, z ∈ K j) ∧ Equilibrium s t z ∧
    ∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]} with hM
  rcases isEmpty_or_nonempty J with none | some
  · have e : M = ∅ := Set.eq_empty_of_forall_notMem fun z hz => none.elim hz.1.choose
    simp [e]
  · let f : Space → J := fun z => if h : ∃ j, z ∈ K j then h.choose else Classical.arbitrary J
    have hf (z : Space) (h : ∃ j, z ∈ K j) : z ∈ K (f z) := by
      simp only [f,dif_pos h]
      exact h.choose_spec
    have inj : Set.InjOn f M := fun z hz y hy e =>
      (rigid (f z)).subsingleton mem pos ⟨hf z hz.1,hz.2⟩ ⟨e ▸ hf y hy.1,hy.2⟩
    have le := Set.encard_le_encard_of_injOn (t := Set.univ) (fun z _ => Set.mem_univ (f z)) inj
    rwa [Set.encard_univ,ENat.card_eq_coe_fintype_card] at le

end

end Max.Hypotheses.PolyMax.Lone.Dual
