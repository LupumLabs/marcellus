import Navier.CyclicTail.PathGroups
import Navier.CyclicTail.Orbit

/-! A checked list of grouped norms pays for every finite subset of a row. -/

namespace Navier.CyclicTail.Lattice.TwoHop

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private def charge (k : Wave) (gs : List Group) (m : Wave) : ℝ :=
  (gs.map fun g => if endpoint k g.first = m then cap k g / (1000000 : ℝ) else 0).sum

private theorem bound (k m : Wave) (v : Vec) (gs : List Group)
    (h : ∀ g ∈ gs, gramFits (combine k g.paths).num (combine k g.paths).den (cap k g) = true) :
    ‖(gs.map fun g => if endpoint k g.first = m then (combine k g.paths).apply v else 0).sum‖ ≤
      charge k gs m * ‖v‖ := by
  unfold charge
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun a ha => h a (List.mem_cons_of_mem _ ha)))
    split
    · exact FractionBlock.norm_le _ _ (h g (List.mem_cons_self ..)) v
    · simp

private theorem cost (k : Wave) (w : Wave → ℕ) (F : Finset Wave) (gs : List Group) :
    ∑ m ∈ F, charge k gs m * w m ≤
      ((gs.map fun g => cap k g * w (endpoint k g.first)).sum : ℕ) / (1000000 : ℝ) := by
  unfold charge
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Nat.cast_add,
      Nat.cast_mul, add_div]
    refine add_le_add ?_ ih
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, div_mul_eq_mul_div]
    split <;> first | exact le_rfl | positivity

private theorem on_grid (a b : ℕ) (h : a ≤ 129600 * b) :
    a / (1000000 : ℝ) ≤ 129600 / 1000000 * b := by
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast h

theorem checkRow_sound (w : Wave → ℕ) (k : Wave) (h : checkRow w k = true) :
    RowAt (fun m => (w m : ℝ)) k := by
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨charge k groups, ?_, ?_⟩
  · intro m u v
    rw [grouped]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm (charge _ _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound k m v groups h.1) (norm_nonneg _)
  · intro F
    exact (cost k w F groups).trans (on_grid _ _ h.2)

end

end Navier.CyclicTail.Lattice.TwoHop

/-- info: 'Navier.CyclicTail.Lattice.TwoHop.checkRow_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.TwoHop.checkRow_sound
