import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCusp
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchDichotomy

/-! # Exceptional population after the quartic test

All but C n (L+W+1)^3 actual roots have one of two forms. Either the
full derivative is small, or a single weak eigenaxis has two resolved
transverse directions and both a small axial cubic and a small effective
quartic. The latter includes the transverse correction to the fourth
derivative along the straight line.

No regularity, separation or integer height condition is required.
Bounding the two residual classes in general remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspPopulation

open Electrostatics Conditioned Component BranchCount BranchCone BranchPhysical BranchEigen
open BranchMoment BranchSpectrum BranchChartPlane BranchCuspQuartic Set

set_option autoImplicit false
noncomputable section

variable {n L W j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Both higher corrections are small for the same tested transverse plane. -/
def Small (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L W : ℕ) : Prop :=
  ∃ e, Axis p q x e ∧ Weak p q x e (L+2*W+31) ∧ Transverse p q x e L ∧
    2^W * (SplitScale.gap p x * |moment p q x e e|) < slope p q x ∧
    ∀ B, Inverse p q x e L B →
      2^W * (SplitScale.gap p x ^ 2 * |effective p q x e B|) < slope p q x

/-- The two exceptional classes are allowed to overlap. -/
def Exceptional (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L W : ℕ) : Prop :=
  Flat p q x L ∨ Small p q x L W

/-- The universal inverse condition in the exceptional class is nonvacuous. -/
theorem witness (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (h : Small p q x L W) :
    ∃ e B, Axis p q x e ∧ Inverse p q x e L B ∧
      2^W * (SplitScale.gap p x * |moment p q x e e|) < slope p q x ∧
      2^W * (SplitScale.gap p x ^ 2 * |effective p q x e B|) < slope p q x := by
  obtain ⟨e,ax,_,t,m,all⟩ := h
  obtain ⟨B,inv⟩ := exists_inverse live root.1 ax t
  exact ⟨e,B,ax,inv,m,all B inv⟩

theorem previous (h : Exceptional p q x L W) : BranchDichotomy.Exceptional p q x L W := by
  rcases h with flat | ⟨e,a,w,t,m,_⟩
  · exact .inl flat
  exact .inr ⟨e,a,w,t,m⟩

/-- A component with at least four equilibria has only exceptional roots. -/
theorem crowded :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {x : Space} {L W j : ℕ}, (∃ i, q i ≠ 0) → Equilibrium p q x → 6*L+4*W+K ≤ 2^j →
      3 < (cluster p q x j).encard → Exceptional p q x L W := by
  obtain ⟨K,hK,bd⟩ := BranchCusp.count
  refine ⟨K,?_⟩
  intro n _ p q x L W j live root fine many
  have old := BranchDichotomy.triple (L := L) (W := W) live root (by omega)
    (lt_trans (by norm_num : (2 : ℕ∞) < 3) many)
  rcases old with flat | ⟨e,a,w,t,m⟩
  · exact .inl flat
  refine .inr ⟨e,a,w,t,m,?_⟩
  intro B inv
  exact lt_of_not_ge fun le => many.not_ge (bd live root ⟨e,B,a,inv,le⟩ fine)

private theorem charge (p : Fin n → Space) (live : ∃ i, q i ≠ 0) (U : Set Space)
    (root : U ⊆ roots p q) (each : ∀ x ∈ U, (cluster p q x j).encard ≤ 3) :
    U.encard ≤ ↑((nodes p live U j).card * 3 : ℕ) := by
  let s := nodes p live U j
  have sub : U ⊆ ⋃ A ∈ s, A ∩ roots p q := by
    intro y hy
    have mem := root_core (j := j) live (root hy)
    exact mem_iUnion₂.mpr ⟨_,(member p live U).mpr ⟨y,⟨hy,mem⟩,rfl⟩,
      mem_connectedComponentIn (core_small live mem),root hy⟩
  have bound (A) (ha : A ∈ s) : (A ∩ roots p q).encard ≤ 3 := by
    obtain ⟨x,⟨hx,_⟩,rfl⟩ := (member p live U).mp ha
    exact each x hx
  apply (encard_le_encard sub).trans
  apply (s.set_encard_biUnion_le (fun A => A ∩ roots p q)).trans
  exact (Finset.sum_le_card_nsmul s _ 3 bound).trans_eq
    (by rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat])

/-- Uniform count on the complement of the two exceptional classes. -/
theorem ordinary :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ L W : ℕ,
      {x | Equilibrium p q x ∧ ¬ Exceptional p q x L W}.encard ≤
        ↑(C*n * (L+W+1)^3 : ℕ) := by
  obtain ⟨K,excl⟩ := crowded
  obtain ⟨C,bd⟩ := Component.bound
  refine ⟨3*C*(172*(K+3))^3,?_⟩
  intro n _ p q live L W
  let j := BranchPopulation.level (3*L+K) W
  have fine : 6*L+4*W+K ≤ 2^j := by
    unfold j
    have := BranchPopulation.fine (3*L+K) W
    omega
  have size : 2^j+1 ≤ 172*(K+3)*(L+W+1) :=
    (BranchPopulation.size (3*L+K) W).trans (by nlinarith)
  let U := {x | Equilibrium p q x ∧ ¬ Exceptional p q x L W}
  have b := bd p live U j
  rw [(Component.finite p live U _).encard_eq_coe_toFinset_card,ENat.coe_le_coe] at b
  have three (x) (hx : x ∈ U) : (cluster p q x j).encard ≤ 3 :=
    le_of_not_gt fun high => hx.2 (excl live hx.1 fine high)
  refine (charge p live U (fun _ hx => hx.1) three).trans (ENat.coe_le_coe.mpr ?_)
  calc
    _ ≤ C*n * (2^j+1)^3 * 3 := Nat.mul_le_mul_right _ b
    _ ≤ C*n * (172*(K+3)*(L+W+1))^3 * 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))
    _ = _ := by ring

/-- Reduction of the full root count, without an initial finiteness assumption. -/
theorem reduction :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ L W : ℕ, (roots p q).encard ≤
        ↑(C*n * (L+W+1)^3 : ℕ) + {x | Equilibrium p q x ∧ Exceptional p q x L W}.encard := by
  obtain ⟨C,bd⟩ := ordinary
  refine ⟨C,?_⟩
  intro n _ p q live L W
  have sub : roots p q ⊆ {x | Equilibrium p q x ∧ ¬ Exceptional p q x L W} ∪
      {x | Equilibrium p q x ∧ Exceptional p q x L W} := by
    intro x hx
    exact (em (Exceptional p q x L W)).elim (fun h => .inr ⟨hx,h⟩) (fun h => .inl ⟨hx,h⟩)
  exact (encard_le_encard sub).trans ((encard_union_le _ _).trans (add_le_add_left
    (bd p live L W) _))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspPopulation
