import Navier.CyclicTail.SymmetricStencil
import Navier.CyclicTail.Far

/-!
# Exterior rows of the squared symmetric drift

Starting outside cube seven, both shifts stay outside cube five. There the
weights are one, and the separate path bounds already fit the row budget.
-/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

private theorem norm_symBlock_le (k : Wave) (j : Fin 3) (s : Bool) (v : Vec)
    {a : ℝ} (ha : 0 ≤ a)
    (bound : ∀ x y : Vec, transverse k x → transverse (neighbor k j s) y →
      |(edge k j s x y + edge (neighbor k j s) j (!s) y x) / 2| ≤ a * ‖x‖ * ‖y‖) :
    ‖symBlock k j s v‖ ≤ a * ‖v‖ := by
  let u := symBlock k j s v
  rcases (norm_nonneg u).eq_or_lt with h | h
  · exact h.ge.trans (by positivity)
  apply le_of_mul_le_mul_left _ h
  calc
    ‖u‖ * ‖u‖ = ⟪symBlock k j s v, u⟫_ℝ := by rw [← sq, ← real_inner_self_eq_norm_sq]
    _ ≤ |⟪symBlock k j s v, u⟫_ℝ| := le_abs_self _
    _ ≤ a * ‖project k u‖ * ‖project (neighbor k j s) v‖ := by
      rw [symBlock_inner]
      exact bound _ _ (project_transverse _ _) (project_transverse _ _)
    _ ≤ a * ‖u‖ * ‖v‖ := mul_le_mul (mul_le_mul_of_nonneg_left (norm_project_le _ _) ha)
      (norm_project_le _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem outside_neighbor {k : Wave} {r : ℕ} (hk : ∃ i, r + 1 < (k i).natAbs)
    (j : Fin 3) (s : Bool) : ∃ i, r < (neighbor k j s i).natAbs := by
  obtain ⟨i, hi⟩ := hk
  refine ⟨i, ?_⟩
  unfold neighbor sign
  split_ifs <;> omega

private theorem far_path (k : Wave) (hk : ∃ i, 7 < (k i).natAbs)
    (j : Fin 3) (s : Bool) (i : Fin 3) (t : Bool) (v : Vec) :
    ‖symBlock k j s (symBlock (neighbor k j s) i t v)‖ ≤
      (3 / (2 * 31) * (3 / (2 * 23))) * ‖v‖ := by
  have hl : ∃ p, 6 < (neighbor k j s p).natAbs := outside_neighbor hk j s
  rw [mul_assoc]
  refine (norm_symBlock_le k j s _ (a := 3 / (2 * 31)) (by norm_num) ?_).trans ?_
  · exact fun x y hx hy => far_edge_at k j s x y hx hy (by decide) hk (by norm_num) (by norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    apply norm_symBlock_le _ _ _ _ (by norm_num)
    exact fun x y hx hy => far_edge_at _ i t x y hx hy (by decide) hl (by norm_num) (by norm_num)

/-- Each of the 36 paths contributes to exactly one endpoint. Summing their
caps over any set of endpoints costs at most `(9/31)(9/23)`. -/
theorem square_far (w : Wave → ℝ) (hw : ∀ k, (∃ i, 5 < (k i).natAbs) → w k = 1)
    (k : Wave) (hk : ∃ i, 7 < (k i).natAbs) :
    ∃ c : Wave → ℝ, (∀ m (u v : Vec),
      |⟪u, symDrift (symDrift (lp.single 2 m v)) k⟫_ℝ| ≤ c m * ‖u‖ * ‖v‖) ∧
      ∀ F : Finset Wave, ∑ m ∈ F, c m * w m ≤ (129600 / 1000000 : ℝ) * w k := by
  let a : ℝ := 3 / (2 * 31) * (3 / (2 * 23))
  let c := fun m => ∑ j, ∑ s, ∑ i, ∑ t, if neighbor (neighbor k j s) i t = m then a else 0
  refine ⟨c, ?_, ?_⟩
  · intro m u v
    rw [symSquare_apply]
    simp only [inner_sum, c, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    split
    · refine (abs_real_inner_le_norm _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left (far_path k hk j s i t v) (norm_nonneg u)).trans_eq
        (by unfold a; ring)
    · simp
  · intro F
    calc
      _ ≤ ∑ _j : Fin 3, ∑ _s : Bool, ∑ _i : Fin 3, ∑ _t : Bool, a := by
        simp only [c, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun t _ => ?_
        have hm := hw _ (outside_neighbor (outside_neighbor hk j s) i t)
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hm, mul_one]
        split
        · exact le_rfl
        · unfold a
          positivity
      _ ≤ _ := by
        obtain ⟨i, hi⟩ := hk
        rw [hw k ⟨i, by omega⟩]
        norm_num [Finset.sum_const, a]

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.square_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.square_far
