import Max.Hypotheses.PolyMax.Conditioned.Components
import Max.Hypotheses.PolyMax.Scratch.Resolution.Tree

/-! # Refinement of normalized small-field components

At level j the number of precision bits is 2^j. A component is retained
if its sixteenfold smaller core meets the fixed set U of observations.
Taking U to be all of space keeps approximation witnesses. Taking U to
be the equilibria keeps exactly the occupied components, so no branch
dies before the final depth.

This file proves the finite forest structure, the absolute linear
initial bound and the transfer from terminal separation to a root count.
There is no assumption of simple roots in these statements.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Component

open Electrostatics Conditioned Set

set_option autoImplicit false
noncomputable section

/-- Relative field threshold after j doublings of the precision. -/
def tau (j : ℕ) : ℝ := ((2 : ℝ)^(2^j : ℕ))⁻¹

theorem positive (j : ℕ) : 0 < tau j := by unfold tau; positivity

theorem square (j : ℕ) : tau (j+1) = tau j ^ 2 := by
  unfold tau
  rw [pow_succ (2:ℕ), pow_mul, inv_pow]

theorem decreasing : Antitone tau :=
  fun _ _ h => inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) h))

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j k : ℕ}
variable {x : Space} {A B D : Set Space}

theorem scale_positive (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) : 0 < scale p q x := by
  rw [scale_eq]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
  rw [hi]
  exact mul_pos (dist_pos.mpr (off i)) (slope_pos active off)

theorem core_small (active : ∃ i, q i ≠ 0) : core p q (tau j) ⊆ smallField p q (tau j) := by
  intro x hx
  have lt : tau j / 16 < tau j := by linarith [positive j]
  exact ⟨hx.1,hx.2.trans_lt (mul_lt_mul_of_pos_right lt (scale_positive active hx.1))⟩

theorem root_core (active : ∃ i, q i ≠ 0) (h : Equilibrium p q x) : x ∈ core p q (tau j) := by
  have := scale_positive active h.1
  have := positive j
  exact ⟨h.1,by rw [h.2,norm_zero]; positivity⟩

theorem core_anti (active : ∃ i, q i ≠ 0) (h : j ≤ k) :
    core p q (tau k) ⊆ core p q (tau j) :=
  fun _ hx => ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (decreasing h) (by norm_num)) (scale_positive active hx.1).le)⟩

theorem small_anti (active : ∃ i, q i ≠ 0) (h : j ≤ k) :
    smallField p q (tau k) ⊆ smallField p q (tau j) :=
  fun _ hx => ⟨hx.1,hx.2.trans_le (mul_le_mul_of_nonneg_right
    (decreasing h) (scale_positive active hx.1).le)⟩

variable (p) (active : ∃ i, q i ≠ 0) (U : Set Space)

/-- The retained components, labelled by their actual sets of points. -/
def family (q : Fin n → ℝ) (j : ℕ) :=
  connectedComponentIn (smallField p q (tau j)) '' (U ∩ core p q (tau j))

theorem bound :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ (U : Set Space) (j : ℕ),
      (family p U q j).encard ≤ ((C * n * (2^j+1)^3 : ℕ) : ℕ∞) := by
  obtain ⟨C,count⟩ := component_encard
  refine ⟨C,?_⟩
  intro n _ p q h U j
  exact (encard_le_encard (image_mono inter_subset_right)).trans
    (count (p := p) (τ := tau j) h (2^j) le_rfl)

include active in
theorem finite (j : ℕ) : (family p U q j).Finite := by
  obtain ⟨_,count⟩ := bound
  exact finite_of_encard_le_coe (count p active U j)

/-- Finite population at a given level. -/
def nodes (j : ℕ) := (finite p active U j).toFinset

/-- The children are finer components contained in the given component. -/
def children : Tree.Children (Set Space) := by
  classical
  exact fun j A => (nodes p active U (j+1)).filter (· ⊆ A)

theorem member : A ∈ nodes p active U j ↔
    ∃ x ∈ U ∩ core p q (tau j), connectedComponentIn (smallField p q (tau j)) x = A :=
  (finite p active U j).mem_toFinset

theorem edge : B ∈ children p active U j A ↔ B ∈ nodes p active U (j+1) ∧ B ⊆ A := by
  classical
  exact Finset.mem_filter

theorem covers : Tree.Covers (nodes p active U) (children p active U) := by
  intro j B hB
  obtain ⟨x,⟨hu,hx⟩,rfl⟩ := (member p active U).mp hB
  have le := Nat.le_succ j
  exact ⟨_,(member p active U).mpr ⟨x,⟨hu,core_anti active le hx⟩,rfl⟩,
    (edge p active U).mpr ⟨hB,connectedComponentIn_mono x (small_anti active le)⟩⟩

theorem label (hA : A ∈ nodes p active U j) (hx : x ∈ A) :
    A = connectedComponentIn (smallField p q (tau j)) x := by
  obtain ⟨_,_,rfl⟩ := (member p active U).mp hA
  exact connectedComponentIn_eq hx

theorem inhabited (hA : A ∈ nodes p active U j) : A.Nonempty := by
  obtain ⟨x,⟨_,hx⟩,rfl⟩ := (member p active U).mp hA
  exact ⟨x,mem_connectedComponentIn (core_small active hx)⟩

theorem unique (hA : A ∈ nodes p active U j) (hD : D ∈ nodes p active U j)
    (a : B ∈ children p active U j A) (d : B ∈ children p active U j D) : A = D := by
  obtain ⟨hB,ba⟩ := (edge p active U).mp a
  obtain ⟨x,hx⟩ := inhabited p active U hB
  have xd := ((edge p active U).mp d).2 hx
  exact (label p active U hA (ba hx)).trans (label p active U hD xd).symm

theorem initial :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ}
      (active : ∃ i, q i ≠ 0) (U : Set Space), (nodes p active U 0).card ≤ C*n := by
  obtain ⟨C,count⟩ := bound
  refine ⟨8*C,?_⟩
  intro n _ p q h U
  have b := count p h U 0
  rw [(finite p h U 0).encard_eq_coe_toFinset_card,ENat.coe_le_coe] at b
  exact b.trans (by ring_nf; exact le_rfl)

/-- When the labels separate equilibria at this depth, they count all roots. -/
theorem terminal (includeRoots : {x | Equilibrium p q x} ⊆ U)
    (sep : InjOn (connectedComponentIn (smallField p q (tau j))) {x | Equilibrium p q x}) :
    {x | Equilibrium p q x}.encard ≤ ↑(nodes p active U j).card := by
  rw [← sep.encard_image, nodes, ← (finite p active U j).encard_eq_coe_toFinset_card]
  exact encard_le_encard (image_mono fun _ hx => ⟨includeRoots hx,root_core active hx⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.Component
