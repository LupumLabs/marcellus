import Max.Hypotheses.PolyMax.JetMoments
import Mathlib.LinearAlgebra.Vandermonde

/-! # The site bound on the first nonconstant Coulomb jet

Separate the inverted displacements and the origin by the same null
direction. The first n positive moments then form a Vandermonde system
with nonzero diagonal weights. This works for signed charges and does
not need an isolation assumption.
-/

namespace Max.Hypotheses.PolyMax

open Complex Electrostatics EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem NullDirection.exists_separating (hp : Function.Injective p) (away : ∀ i, x ≠ p i) :
    ∃ z : NullDirection, Function.Injective (fun i => z.node x (p i)) ∧
      ∀ i, z.node x (p i) ≠ 0 := by
  let w (i : Fin n) := inversion 0 1 (x - p i)
  have hw : Function.Injective w := (inversion_injective 0 one_ne_zero).comp
    (fun _ _ h => hp (sub_right_injective h))
  have hn (i : Fin n) : w i ≠ 0 :=
    (inversion_eq_center one_ne_zero).not.mpr (sub_ne_zero.mpr (away i))
  obtain ⟨z, hz⟩ := NullDirection.exists_injOn ((Set.finite_range w).insert 0)
  have mem (i : Fin n) : w i ∈ insert 0 (Set.range w) :=
    Set.mem_insert_of_mem _ (Set.mem_range_self i)
  refine ⟨z, fun i j h => hw (hz (mem i) (mem j) h), ?_⟩
  intro i h
  apply hn i
  apply hz (mem i) (Set.mem_insert _ _)
  rwa [map_zero]

/-- A nonzero strength suffices once all sites are distinct. The field and
potential derivatives can be chosen at consecutive orders. -/
theorem exists_coulomb_jet_ne_zero (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) :
    ∃ k < n, iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k+1) (Kelvin.potential p q) x ≠ 0 := by
  obtain ⟨z, inj, ne⟩ := NullDirection.exists_separating hp away
  let c (i : Fin n) : ℂ := (q i / dist x (p i) : ℝ)
  let t (i : Fin n) := z.node x (p i)
  have nonzero : ∃ k : Fin n, ∑ i, c i * t i ^ (k.val+1) ≠ 0 := by
    by_contra! vanish
    have eq : (fun i => c i * t i) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
      intro k
      simpa only [pow_succ', mul_assoc, t] using vanish k
    obtain ⟨j, hj⟩ := hq
    have hc : c j ≠ 0 := ofReal_ne_zero.mpr (div_ne_zero hj (dist_ne_zero.mpr (away j)))
    exact mul_ne_zero hc (ne j) (congrFun eq j)
  obtain ⟨k, hk⟩ := nonzero
  refine ⟨k.val, k.isLt, ?_, ?_⟩
  · intro h
    have eq := z.contract_field away q k.val
    rw [h, map_zero] at eq
    exact mul_ne_zero (NullDirection.factor_ne_zero 1 k.val) hk eq.symm
  · intro h
    have eq := z.contract_potential away q (k.val+1)
    rw [h, map_zero] at eq
    exact mul_ne_zero (NullDirection.factor_ne_zero 0 (k.val+1)) hk eq.symm

/-- At a field zero the order is strictly smaller than the number of sites. -/
theorem exists_field_jet_ne_zero (hn : 0 < n) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (away : ∀ i, x ≠ p i) :
    ∃ k < n, iteratedFDeriv ℝ k (field p q) x ≠ 0 := by
  obtain ⟨k, h, hf, _⟩ := exists_coulomb_jet_ne_zero hp ⟨⟨0, hn⟩, hq _⟩ away
  exact ⟨k, h, hf⟩

/-- The degree of the first nonconstant term of the potential is at most n. -/
theorem exists_potential_jet_ne_zero (hn : 0 < n) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (away : ∀ i, x ≠ p i) :
    ∃ d, 1 ≤ d ∧ d ≤ n ∧ iteratedFDeriv ℝ d (Kelvin.potential p q) x ≠ 0 := by
  obtain ⟨k, h, _, hv⟩ := exists_coulomb_jet_ne_zero hp ⟨⟨0, hn⟩, hq _⟩ away
  exact ⟨k+1, Nat.succ_pos _, h, hv⟩

/-- At an equilibrium the first nonzero field jet has positive order, and the
first nonconstant potential jet is exactly one order higher. -/
theorem exists_leading_coulomb_jet (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (hx : Equilibrium p q x) :
    ∃ k, 0 < k ∧ k < n ∧ iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k+1) (Kelvin.potential p q) x ≠ 0 ∧
      ∀ j < k, iteratedFDeriv ℝ j (field p q) x = 0 ∧
        iteratedFDeriv ℝ (j+1) (Kelvin.potential p q) x = 0 := by
  classical
  obtain ⟨l, hl, hf, _⟩ := exists_coulomb_jet_ne_zero hp hq hx.1
  have h : ∃ j, iteratedFDeriv ℝ j (field p q) x ≠ 0 := ⟨l, hf⟩
  have hk := Nat.find_spec h
  refine ⟨Nat.find h, ?_, lt_of_le_of_lt (Nat.find_min' h hf) hl, hk,
    (potential_jet_succ_eq_zero_iff hx.1 q _).not.mpr hk, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hk
    exact hk (norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero, hx.2, norm_zero]))
  · intro j hj
    have eq := not_ne_iff.mp (Nat.find_min h hj)
    exact ⟨eq, (potential_jet_succ_eq_zero_iff hx.1 q j).mpr eq⟩

end
end Max.Hypotheses.PolyMax
