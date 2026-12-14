import Navier.CyclicTail.DirectRows

/-! Geometry and a two-mode test of the Schur boundary charge. -/

namespace Navier.CyclicTail.Lattice.Direct

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private theorem unique_inward {N : ℕ} {l : Wave} (hl : outsideCube N l)
    {i j : Fin 3} {s t : Bool} (hi : ¬outsideCube N (neighbor l i s))
    (hj : ¬outsideCube N (neighbor l j t)) : i = j ∧ s = t := by
  obtain ⟨a, ha⟩ := hl
  have h (b : Fin 3) (r : Bool) (hb : ¬outsideCube N (neighbor l b r)) : a = b := by
    by_contra ne
    exact hb ⟨a, by simpa only [neighbor, if_neg ne] using ha⟩
  have ei := h i s hi
  have ej := h j t hj
  subst i j
  have hs : (l a - sign s).natAbs ≤ N :=
    le_of_not_gt fun bad => hi ⟨a, by simpa [neighbor] using bad⟩
  have ht : (l a - sign t).natAbs ≤ N :=
    le_of_not_gt fun bad => hj ⟨a, by simpa [neighbor] using bad⟩
  cases s <;> cases t <;> simp [sign] at * <;> omega

private theorem off {k l : Wave} (h : ¬ ∃ i s, neighbor l i s = k) (v : Vec) :
    symDrift (lp.single 2 k v) l = 0 := by
  rw [symDrift_apply]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
  rw [lp.single_apply_ne _ _ _ (show neighbor l j t ≠ k from fun e => h ⟨j,t,e⟩),
    symBlock_zero]

/-- The outgoing Gram matrix has no coupling between distinct core sites. -/
theorem boundary_orthogonal {N : ℕ} {k m : Wave} (hk : ¬outsideCube N k)
    (hm : ¬outsideCube N m) (ne : k ≠ m) (u v : Vec) :
    ⟪exterior N (symDrift (lp.single 2 k u)), exterior N (symDrift (lp.single 2 m v))⟫_ℝ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0 : ℝ)) (fun l => ?_)).trans tsum_zero
  rw [exterior_apply, exterior_apply]
  split
  · rename_i hl
    by_cases e : ∃ i s, neighbor l i s = k
    · have f : ¬ ∃ j t, neighbor l j t = m := by
        obtain ⟨i, s, rfl⟩ := e
        rintro ⟨j, t, rfl⟩
        obtain ⟨rfl, rfl⟩ := unique_inward hl hk hm
        exact ne rfl
      rw [off f, inner_zero_right]
    · rw [off e, inner_zero_left]
  · exact inner_zero_right _

private def k : Wave := ![3, 1, 0]
private def l : Wave := ![4, 1, 0]
private def e : Vec := EuclideanSpace.single 2 1

private theorem crossing :
    ⟪symDrift (lp.single 2 k e), lp.single 2 l e⟫_ℝ = 21 / 340 := by
  have onlyEdge : ∀ j s, neighbor l j s = k → j = 0 ∧ s = true := by decide
  have he (j : Fin 3) (s : Bool) (h : ¬(j = 0 ∧ s = true)) :
      symBlock l j s ((lp.single 2 k e : Lattice) (neighbor l j s)) = 0 := by
    rw [lp.single_apply_ne _ _ _ (mt (onlyEdge j s) h), symBlock_zero]
  rw [lp.inner_single_right, symDrift_apply, Finset.sum_eq_single 0, Finset.sum_eq_single true]
  · have hk : project k e = e := project_of_transverse (by simp [transverse, e, k])
    have hl : project l e = e := project_of_transverse (by simp [transverse, e, l])
    have hkl : neighbor l 0 true = k := by decide
    rw [hkl, lp.single_apply_self, symBlock_inner, hkl, hl, hk]
    have h1 : tail l := by decide
    have h2 : tail k := by decide
    norm_num [edge, hkl, show neighbor k 0 false = l by decide, h1, h2,
      show weight k = 10 by decide, show weight l = 17 by decide,
      show l 1 = 1 by decide, show k 1 = 1 by decide, sign, e,
      show (0 : Fin 3) ≠ 2 by decide]
  · exact fun s _ hs => he _ _ fun h => hs h.2
  · simp
  · exact fun j _ hj => Finset.sum_eq_zero fun s _ => he _ _ fun h => hj h.1
  · simp

/-- On a two-mode compression at the cube-three face both diagonal
forms vanish. Their sum misses the positive crossing. -/
theorem missing_boundary :
    ∃ u v : Lattice, exterior 3 u = 0 ∧ exterior 3 v = v ∧
      ⟪symDrift u, u⟫_ℝ = 0 ∧ ⟪symDrift v, v⟫_ℝ = 0 ∧
      (1 / 20 : ℝ) * ‖u + v‖ ^ 2 < ⟪symDrift (u + v), u + v⟫_ℝ := by
  let u : Lattice := lp.single 2 k e
  let v : Lattice := lp.single 2 l e
  have hu : exterior 3 u = 0 := by
    refine lp.ext (funext fun m => ?_)
    rw [exterior_apply]
    by_cases hm : m = k
    · subst m
      exact if_neg (by decide)
    · simp [u, Pi.single_eq_of_ne hm]
  have hv : exterior 3 v = v := by
    refine lp.ext (funext fun m => ?_)
    rw [exterior_apply]
    by_cases hm : m = l
    · subst m
      exact if_pos (by decide)
    · simp [v, Pi.single_eq_of_ne hm]
  have h1 : ⟪symDrift u, u⟫_ℝ = 0 := by
    rw [show u = lp.single 2 k e from rfl, lp.inner_single_right,
      off (by decide), inner_zero_left]
  have h2 : ⟪symDrift v, v⟫_ℝ = 0 := by
    rw [show v = lp.single 2 l e from rfl, lp.inner_single_right,
      off (by decide), inner_zero_left]
  refine ⟨u, v, hu, hv, h1, h2, ?_⟩
  have h3 : ⟪symDrift u, v⟫_ℝ = 21 / 340 := crossing
  have hn (m : Wave) : ‖(lp.single 2 m e : Lattice)‖ = 1 := by
    rw [lp.norm_single (by norm_num), e, PiLp.norm_single, norm_one]
  rw [norm_add_sq_real, real_inner_comm v u, supported_inner hv hu, map_add,
    inner_add_left, inner_add_right, inner_add_right, symDrift_inner v u,
    real_inner_comm (symDrift u) v, h1, h2, h3, show ‖u‖ = 1 from hn k,
    show ‖v‖ = 1 from hn l]
  norm_num

end
end Navier.CyclicTail.Lattice.Direct

/-- info: 'Navier.CyclicTail.Lattice.Direct.boundary_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.boundary_orthogonal

/-- info: 'Navier.CyclicTail.Lattice.Direct.missing_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.missing_boundary
