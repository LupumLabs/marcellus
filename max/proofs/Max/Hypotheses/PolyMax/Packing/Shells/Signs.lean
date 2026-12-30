import Max.Hypotheses.PolyMax.Packing.Shells.Cube

/-! # Strict extrema and persistence of signs

A finite line bound rules out a component vanishing on an open ball.
At an equilibrium this gives a strictly positive cube maximum. If that
maximum grows by at most a factor of two on the next cube, the sign
persists at distance up to one eighth of the step.
-/

namespace Max.Hypotheses.PolyMax.Packing.Shells

open Electrostatics Incidence Finset Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y : Space} {s w : ℝ}

private theorem nonzero {u : Space → ℝ} (lines : Lines p u L) (hs : 0 < s)
    (far : ∀ i, s < dist x (p i)) : ∃ z, dist x z ≤ s ∧ u z ≠ 0 := by
  classical
  let f (j : ℕ) : Space := x + EuclideanSpace.single 0 (s / (j+2:ℝ))
  have inj : Function.Injective f := by
    intro i j e
    have a := congrArg (fun z : Space => z 0) e
    simp only [f, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, if_true, add_right_inj] at a
    have hi : 0 < (i:ℝ)+2 := by positivity
    have hj : 0 < (j:ℝ)+2 := by positivity
    rw [div_eq_div_iff hi.ne' hj.ne', mul_right_inj' hs.ne', add_left_inj] at a
    exact_mod_cast a.symm
  have close (j) : dist x (f j) ≤ s := by
    rw [dist_comm, dist_eq_norm]
    have hn : 0 ≤ s / (j+2:ℝ) := by positivity
    simpa [f, EuclideanSpace.single, Real.norm_of_nonneg hn] using
      div_le_self hs.le (show 1 ≤ (j:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) j])
  by_contra! bad
  have h := lines 0 x ((range (L+1)).image f) (by
    intro z hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hz
    exact ⟨Energy.Mean.away_of_dist far (close j), bad _ (close j), fun k hk => by simp [f,hk]⟩)
  rw [card_image_of_injective _ inj, card_range] at h
  omega

theorem inner_bound (v : Space) (eq : Equilibrium p q x) (hs : 0 < s)
    (far : ∀ i, 2*s < dist x (p i)) (near : dist x y ≤ s/2) :
    |component p q v y| ≤ 15 * peak p q v x s := by
  have high := (maximum q v hs far).1
  have clear : ∀ i, s < dist x (p i) := fun i => by linarith [far i]
  have equ : component p q v x = 0 := by simp [component, eq.2]
  have bound := harnack hs clear (M := peak p q v x s) (v := v) (q := q)
    (fun z hz => high z (in_cube hz)) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (show dist x y ≤ (1-1/2)*s by linarith)
  rw [equ] at bound
  have nn := equ.ge.trans (high x (center x hs.le))
  have hy := high y (in_cube (show dist x y ≤ s by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem peak_pos (lines : Lines p (component p q v) L)
    (eq : Equilibrium p q x) (hs : 0 < s) (far : ∀ i, 2*s < dist x (p i)) :
    0 < peak p q v x s := by
  obtain ⟨z, near, nz⟩ := nonzero (x := x) lines (by positivity : 0 < s/2)
    (fun i => by linarith [far i])
  linarith [abs_pos.mpr nz, inner_bound v eq hs far near]

theorem positive_ball (lines : Lines p (component p q v) L) (eq : Equilibrium p q x)
    (hs : 0 < s) (hw : 0 < w) (far : ∀ i, 2*(s+w) < dist x (p i))
    (step : peak p q v x (s+w) ≤ 2 * peak p q v x s) :
    ∃ y, Boundary x s y ∧ ∀ z ∈ ball y (w/8), 0 < component p q v z := by
  have clear : ∀ i, 2*s < dist x (p i) := fun i => by linarith [far i]
  obtain ⟨y, hy, value⟩ := (maximum q v hs clear).2
  have hpos := peak_pos lines eq hs clear
  have away : ∀ i, w < dist y (p i) := fun i => by
    linarith [cube_radius hy.1, dist_triangle x y (p i), far i]
  have bound (z) (hz : dist y z ≤ w) : component p q v z ≤ 2 * peak p q v x s :=
    ((maximum q v (add_pos hs hw) far).1 z (enlarge hy.1 hz)).trans step
  refine ⟨y, hy, fun z hz => ?_⟩
  have near : dist y z ≤ (1-7/8)*w := by
    rw [dist_comm]
    linarith [mem_ball.mp hz]
  have h := harnack hw away bound (by norm_num : (0:ℝ) < 7/8) (by norm_num) near
  rw [value] at h
  linarith

theorem neg_lines (lines : Lines p (component p q v) L) :
    Lines p (component p q (-v)) L := by
  intro i a T test
  apply lines i a T
  simpa [component] using test

theorem signs (lines : Lines p (component p q v) L) (eq : Equilibrium p q x)
    (hs : 0 < s) (hw : 0 < w) (far : ∀ i, 2*(s+w) < dist x (p i))
    (up : peak p q v x (s+w) ≤ 2 * peak p q v x s)
    (down : peak p q (-v) x (s+w) ≤ 2 * peak p q (-v) x s) :
    Signs (component p q v) x s w := by
  obtain ⟨y, hy, neg⟩ := positive_ball (neg_lines lines) eq hs hw far down
  exact ⟨positive_ball lines eq hs hw far up, y, hy, by simpa [component] using neg⟩

end
end Max.Hypotheses.PolyMax.Packing.Shells
