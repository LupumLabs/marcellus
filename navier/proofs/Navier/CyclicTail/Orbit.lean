import Navier.CyclicTail.SquareSymmetry

/-!
# Orbit reduction for the weighted square test

A single signed rotation transports the entire row, including both halo
layers and all return paths. Rotating a maximal absolute coordinate to the
first position leaves the other two coordinates in cyclic order.
-/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open SquareSymmetry

set_option autoImplicit false

noncomputable section

/-- One row of the grouped square comparison for the 16/25 floor. -/
def RowAt (w : Wave → ℝ) (k : Wave) : Prop :=
  ∃ c : Wave → ℝ, (∀ m (u v : Vec),
    |⟪u, symDrift (symDrift (lp.single 2 m v)) k⟫_ℝ| ≤ c m * ‖u‖ * ‖v‖) ∧
    ∀ F : Finset Wave, ∑ m ∈ F, c m * w m ≤ (129600 / 1000000 : ℝ) * w k

/-- Pull back both the caps and the test set. Injectivity prevents a
transported row from charging an endpoint more than once. -/
theorem RowAt.pullback {w : Wave → ℝ} {k : Wave} (r : Fin 3) (e : Fin 3 → Bool)
    (hw : ∀ m, w m = w (mode r e m)) (h : RowAt w (mode r e k)) : RowAt w k := by
  obtain ⟨c, blocks, rows⟩ := h
  refine ⟨fun m => c (mode r e m), ?_, ?_⟩
  · intro m u v
    simpa only [square_pair, LinearIsometryEquiv.norm_map] using
      blocks (mode r e m) (basis r e u) (basis r e v)
  · intro F
    let f : Wave ↪ Wave := ⟨mode r e, mode_injective r e⟩
    have hr := rows (F.map f)
    rw [Finset.sum_map, ← hw k] at hr
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) hr
    rw [hw m]
    rfl

private theorem sign_abs (x : ℤ) :
    sign (decide (0 ≤ x)) * x = (x.natAbs : ℤ) := by
  rw [Int.natCast_natAbs]
  by_cases h : 0 ≤ x
  · simp [h, sign, abs_of_nonneg h]
  · simp [h, sign, abs_of_neg (lt_of_not_ge h)]

/-- A maximal coordinate may be chosen arbitrarily in a tie. The hypothesis
on the representative rows permits all such choices. -/
theorem orbit_rows (w : Wave → ℝ)
    (hw : ∀ k l : Wave, (∃ j : Fin 3, ∀ i : Fin 3,
      (k i).natAbs = (l (i + j)).natAbs) → w k = w l)
    (near : ∀ x y z : ℕ, x < 8 → y ≤ x → z ≤ x →
      RowAt w ![(x : ℤ), (y : ℤ), (z : ℤ)])
    (k : Wave) (hk : ∀ i, (k i).natAbs < 8) : RowAt w k := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => (k i).natAbs)
    Finset.univ_nonempty
  let e := fun i => decide (0 ≤ k i)
  refine RowAt.pullback (-j) e (fun m => hw _ _ ⟨-j, fun i => (mode_abs _ _ m i).symm⟩) ?_
  have hm : mode (-j) e k =
      ![((k j).natAbs : ℤ), ((k (1 + j)).natAbs : ℤ), ((k (2 + j)).natAbs : ℤ)] := by
    funext i
    fin_cases i <;> simp [mode, e, sign_abs]
  rw [hm]
  exact near _ _ _ (hk j) (hj _ (Finset.mem_univ _)) (hj _ (Finset.mem_univ _))

end
end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.orbit_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.orbit_rows
