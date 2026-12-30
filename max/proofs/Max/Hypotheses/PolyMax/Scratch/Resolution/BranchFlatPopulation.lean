import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCount
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspPopulation

/-! # The residual population after the quadratic model test

A crowded component forces every root in it to fail either the cubic
and corrected quartic tests at one weak axis, or the pure-power test
in the regime of full derivative collapse. In the latter regime all
powers m through a selected cap b are tested at a common scale d ≥ b.
The cost budget for m is 2^(d−m).

There are at most C n (d+1)³ (3+b³) roots outside this alternative,
with no common radius hypothesis, even allowing nonisolated roots.
A general bound on the remaining population is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatPopulation

open Electrostatics Component BranchPhysical BranchSpectrum BranchCount Set
open BranchFlatIdeal BranchFlatNormal

set_option autoImplicit false
noncomputable section

variable {n b d m j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Full collapse with failure of all the short pure-power identities. -/
def Failed (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (b d : ℕ) : Prop :=
  Flat p q x (level d) ∧ ∀ m ≤ b, ¬ Control (leading p q x) m (d-m)

/-- Remaining points after both the transverse and the quadratic estimates. -/
def Exceptional (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (b d : ℕ) : Prop :=
  Failed p q x b d ∨ BranchCuspPopulation.Small p q x (level d) d

theorem Failed.no_identity (h : Failed p q x b d) (le : m ≤ b) :
    ¬ Generated (leading p q x) m (d-m) := fun g => h.2 m le g.control

/-- Crowding forces tests at every root in the component at a common precision. -/
theorem crowded :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {x : Space} {b d j : ℕ}, (∃ i, q i ≠ 0) → Equilibrium p q x → b ≤ d →
      16*d+K ≤ 2^j → ↑(3+b^3 : ℕ) < (cluster p q x j).encard → Exceptional p q x b d := by
  obtain ⟨K,old⟩ := BranchCuspPopulation.crowded
  refine ⟨K+216,?_⟩
  intro n _ p q x b d j live root cap fine many
  have hi : 3 < (cluster p q x j).encard :=
    lt_of_le_of_lt (by exact_mod_cast (show 3 ≤ 3+b^3 by omega)) many
  rcases old (L := level d) (W := d) live root (by unfold level; omega) hi with flat | weak
  · refine .inl ⟨flat,?_⟩
    intro m small cert
    have eq : d-m+m = d := by omega
    have controlled := BranchFlatCount.component (j := j) live root (by rwa [eq]) cert
      (by rw [eq]; unfold level; omega)
    apply many.not_ge
    exact controlled.trans (ENat.coe_le_coe.mpr
      ((Nat.pow_le_pow_left small _).trans (Nat.le_add_left _ _)))
  exact .inr weak

/-- Uniform charge to occupied components. This also handles infinite ambient root sets. -/
theorem sparse :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ j r : ℕ,
      {x | Equilibrium p q x ∧ (cluster p q x j).encard ≤ r}.encard ≤
        ↑(C*n*(2^j+1)^3*r : ℕ) := by
  obtain ⟨C,bd⟩ := Component.bound
  refine ⟨C,?_⟩
  intro n _ p q live j r
  let U := {x | Equilibrium p q x ∧ (cluster p q x j).encard ≤ r}
  let s := nodes p live U j
  have sub : U ⊆ ⋃ A ∈ s, A ∩ roots p q := by
    intro y hy
    have mem := root_core (j := j) live hy.1
    exact mem_iUnion₂.mpr ⟨_,(member p live U).mpr ⟨y,⟨hy,mem⟩,rfl⟩,
      mem_connectedComponentIn (core_small live mem),hy.1⟩
  have each (A) (ha : A ∈ s) : (A ∩ roots p q).encard ≤ r := by
    obtain ⟨x,⟨hx,_⟩,rfl⟩ := (member p live U).mp ha
    exact hx.2
  apply (encard_le_encard sub).trans
  apply (s.set_encard_biUnion_le (fun A => A ∩ roots p q)).trans
  apply (Finset.sum_le_card_nsmul s _ (r : ℕ∞) each).trans
  rw [nsmul_eq_mul,← Nat.cast_mul,ENat.coe_le_coe]
  have bound := bd p live U j
  rw [(Component.finite p live U _).encard_eq_coe_toFinset_card,ENat.coe_le_coe] at bound
  exact Nat.mul_le_mul_right _ bound

theorem ordinary :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ b d : ℕ, b ≤ d →
      {x | Equilibrium p q x ∧ ¬ Exceptional p q x b d}.encard ≤
        ↑(C*n*(d+1)^3*(3+b^3) : ℕ) := by
  obtain ⟨K,excl⟩ := crowded
  obtain ⟨C,bd⟩ := sparse
  refine ⟨C*(172*(K+9))^3,?_⟩
  intro n _ p q live b d cap
  let j := BranchPopulation.level (8*d+K) 0
  have fine : 16*d+K ≤ 2^j := by
    unfold j
    have := BranchPopulation.fine (8*d+K) 0
    omega
  have size : 2^j+1 ≤ 172*(K+9)*(d+1) := (BranchPopulation.size (8*d+K) 0).trans (by nlinarith)
  have sub : {x | Equilibrium p q x ∧ ¬ Exceptional p q x b d} ⊆
      {x | Equilibrium p q x ∧ (cluster p q x j).encard ≤ ↑(3+b^3 : ℕ)} :=
    fun _ hx => ⟨hx.1,le_of_not_gt fun high => hx.2 (excl live hx.1 cap fine high)⟩
  refine (encard_mono sub).trans ((bd p live _ _).trans (ENat.coe_le_coe.mpr ?_))
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))).trans_eq
    (by ring)

/-- Remaining count obligation without an a priori finite equilibrium set. -/
theorem reduction :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ b d : ℕ, b ≤ d → (roots p q).encard ≤
        ↑(C*n*(d+1)^3*(3+b^3) : ℕ) + {x | Equilibrium p q x ∧ Exceptional p q x b d}.encard := by
  obtain ⟨C,bd⟩ := ordinary
  refine ⟨C,?_⟩
  intro n _ p q live b d cap
  have sub : roots p q ⊆ {x | Equilibrium p q x ∧ ¬ Exceptional p q x b d} ∪
      {x | Equilibrium p q x ∧ Exceptional p q x b d} := by
    intro x hx
    exact (em (Exceptional p q x b d)).elim (fun h => .inr ⟨hx,h⟩) (fun h => .inl ⟨hx,h⟩)
  exact (encard_le_encard sub).trans ((encard_union_le _ _).trans (add_le_add_left
    (bd p live b d cap) _))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatPopulation
