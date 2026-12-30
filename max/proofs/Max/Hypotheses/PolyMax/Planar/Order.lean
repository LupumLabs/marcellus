import Max.Hypotheses.PolyMax.JetMoments
import Max.Hypotheses.PolyMax.Planar.Spatial
import Max.Hypotheses.PolyMax.Planar.Projection

/-! # Counting support in the inverted plane or sphere

Balancing the constant moment adds one point when the potential is
nonzero. If the potential vanishes, the origin is absent and the support
can be collinear even when the original sites are on a circle.
-/

namespace Max.Hypotheses.PolyMax.Planar

open Electrostatics EuclideanGeometry Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- The number of nonzero masses after adjoining the balancing origin. -/
def count (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℕ :=
  if Kelvin.potential p q x = 0 then n else n + 1

/-- Convert vanishing field derivatives to cancellation on the augmented inverted support. -/
theorem transfer (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (plane : Coplanar ℝ (Set.range p))
    {d : ℕ} (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    ∃ (w : Option (Fin n) → Space) (c : Option (Fin n) → ℂ),
      Function.Injective w ∧ Cancels w c d ∧
      Set.range (invSite x ∘ p) ⊆ w '' (supp c : Set (Option (Fin n))) ∧
      (Kelvin.potential p q x ≠ 0 → 0 ∈ w '' (supp c : Set (Option (Fin n)))) ∧
      Set.range w ⊆ insert 0 (Set.range (invSite x ∘ p)) ∧
      (supp c).card ≤ count p q x := by
  classical
  let w : Option (Fin n) → Space := fun i => i.elim 0 (invSite x ∘ p)
  let c : Option (Fin n) → ℂ := fun i =>
    i.elim (-(Kelvin.potential p q x : ℂ)) (fun j => (q j / dist x (p j) : ℝ))
  have hw : Function.Injective w := by
    have ne (i) : w (some i) ≠ 0 :=
      (inversion_eq_center one_ne_zero).not.mpr (sub_ne_zero.mpr (away i))
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (ne j h.symm).elim
    · exact (ne i h).elim
    · exact congrArg some (hp (sub_right_injective (inversion_injective 0 one_ne_zero h)))
  have mom (z : NullDirection) (k : ℕ) (hk : k ≤ d) : ∑ i, c i * z.coord (w i) ^ k = 0 := by
    rw [Fintype.sum_option]
    cases k with
    | zero => simp [c, Kelvin.potential]
    | succ k =>
      rw [show w none = 0 from rfl, map_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add]
      have h := z.contract_field away q k
      rw [zero k hk, map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (NullDirection.factor_ne_zero _ _)
  obtain ⟨v, hv, h, hs⟩ := surface plane away
  have rel : Cancels w c d := cancels_of_null hv (h := h) (by
    rintro (_ | i)
    · simp [w]
    · exact hs i) mom
  have mem (i) : some i ∈ supp c := mem_supp.mpr
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (hq i) (dist_ne_zero.mpr (away i))))
  have sub : Set.range (invSite x ∘ p) ⊆ w '' (supp c : Set (Option (Fin n))) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, mem i, rfl⟩
  refine ⟨w, c, hw, rel, sub, ?_, ?_, ?_⟩
  · exact fun hz => ⟨none, mem_supp.mpr (by simp [c, hz]), rfl⟩
  · rintro _ ⟨(_ | i), rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
  unfold count
  split_ifs with hz
  · have sub' : supp c ⊆ univ.erase none := fun i hi => mem_erase.mpr
      ⟨by rintro rfl; exact mem_supp.mp hi (by simp [c, hz]), mem_univ _⟩
    simpa using card_le_card sub'
  · simpa using (card_le_univ (supp c))

theorem order_bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (away : ∀ i, x ≠ p i)
    (plane : Coplanar ℝ (Set.range p)) (nl : ¬Collinear ℝ (insert x (Set.range p)))
    (nc : Kelvin.potential p q x = 0 → ¬Concyclic (insert x (Set.range p)))
    {d : ℕ} (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    2 * d + 2 ≤ count p q x := by
  obtain ⟨w, c, hw, rel, sub, origin, _, size⟩ := transfer hp hq away plane zero
  have nonline : ¬Collinear ℝ (w '' (supp c : Set (Option (Fin n)))) := by
    intro line
    by_cases hz : Kelvin.potential p q x = 0
    · exact nc hz (circle_of_line away nl (line.subset sub))
    apply nl
    apply line_of_line away
    apply line.subset
    exact Set.insert_subset (origin hz) sub
  exact (rel.double_le hw nonline).trans size

theorem spatial_order_bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (plane : Coplanar ℝ (Set.range p))
    (off : ¬Coplanar ℝ (insert x (Set.range p)))
    (nc : Kelvin.potential p q x = 0 → ¬Concyclic (Set.range p))
    {d : ℕ} (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    3 * d + 2 ≤ count p q x := by
  obtain ⟨w, c, hw, rel, sub, origin, sphere, size⟩ := transfer hp hq away plane zero
  apply le_trans _ size
  apply rel.triple_le hw ((inverted_sphere away off plane).subset sphere)
  intro flat
  by_cases hz : Kelvin.potential p q x = 0
  · exact nc hz (circle_of_plane away off plane (flat.subset sub))
  exact inverted_nonplane away off (flat.subset (Set.insert_subset (origin hz) sub))

end
end Max.Hypotheses.PolyMax.Planar
