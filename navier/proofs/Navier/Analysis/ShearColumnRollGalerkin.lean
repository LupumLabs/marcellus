import Navier.Analysis.ShearColumnRollCut

/-!
# Admissibility of the zero-boundary observation

On the finite interval each interior edge contributes opposite powers
to its endpoints. Zero exterior data leave only viscous dissipation.
-/

namespace Navier.Shear.Nonlinear.Column.RollLadder

open Real Set

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H}
  {T k t : ℝ} {n : ℕ}

private def band (n : ℕ) := Finset.Ioo (-(n:ℤ)) (n:ℤ)

private theorem mem_band (i : ℤ) : i ∈ band n ↔ |i| < (n:ℤ) := by
  rw [band, Finset.mem_Ioo, abs_lt]

private theorem cancel_edges (u : ℤ → ℝ) (zero : ∀ i, ¬ |i| < (n:ℤ) → u i = 0) :
    ∑ i ∈ band n, u i * u (i+1) = ∑ i ∈ band n, u i * u (i-1) := by
  have live (i : ℤ) (h : u i ≠ 0) : i ∈ band n :=
    (mem_band i).mpr (by_contra fun hi => h (zero i hi))
  refine Finset.sum_bij_ne_zero (fun i _ _ => i+1)
    (fun i _ h => live _ (right_ne_zero_of_mul h)) (by intros; omega) ?_ ?_
  · intro j _ h
    refine ⟨j-1, live _ (right_ne_zero_of_mul h), ?_, by ring⟩
    rwa [sub_add_cancel, mul_comm]
  · intro i _ _
    rw [add_sub_cancel_right, mul_comm]

/-- Zero exterior data imply the cap even at the two outermost retained rows. -/
theorem cut_bound (v : ℤ → ℝ → ℝ)
    (zero : ∀ i, ¬ |i| < (n:ℤ) → ∀ s, v i s = 0)
    (seed : ∀ i, |i| < (n:ℤ) → v i 0 = if i = 1 then 1 else 0)
    (rows : ∀ i, |i| < (n:ℤ) → ∀ s ∈ Icc 0 T, HasDerivAt (v i)
      (-(i:ℝ)^2 * v i s + k*exp s*(v (i+1) s - v (i-1) s)) s)
    (ht : t ∈ Icc 0 T) (j : ℤ) : |v j t| ≤ 1 := by
  let E := fun s => ∑ i ∈ band n, v i s ^ 2
  have init : E 0 ≤ 1 := by
    calc
      _ = ∑ i ∈ band n, if i = 1 then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [seed i ((mem_band i).mp hi)]
        split <;> norm_num
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split <;> norm_num
  have dec : E t ≤ E 0 := by
    apply LadderPath.dec ht.1
    intro s hs
    let d := fun i : ℤ => 2 * v i s *
      (-(i:ℝ)^2 * v i s + k*exp s*(v (i+1) s - v (i-1) s))
    refine ⟨∑ i ∈ band n, d i, HasDerivAt.fun_sum (A := fun i s => v i s ^ 2) ?_, ?_⟩
    · intro i hi
      refine ((rows i ((mem_band i).mp hi) s ⟨hs.1,hs.2.trans ht.2⟩).fun_pow 2).congr_deriv ?_
      simp [d]
    have edges := cancel_edges (n := n) (fun i => v i s) (fun i hi => zero i hi s)
    calc
      _ ≤ ∑ i ∈ band n, 2*k*exp s * (v i s * v (i+1) s - v i s * v (i-1) s) := by
        apply Finset.sum_le_sum
        intro i _
        unfold d
        linarith only [sq_nonneg ((i:ℝ) * v i s)]
      _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, edges, sub_self, mul_zero]
  by_cases hj : |j| < (n:ℤ)
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs, one_pow]
    exact (Finset.single_le_sum (f := fun i => v i t ^ 2) (fun _ _ => sq_nonneg _)
      ((mem_band j).mpr hj)).trans (dec.trans init)
  simp [zero j hj]

/-- With only three interior rows, the seed saturates the cap. In
particular the boundary value +1 is impossible at launch for k > 1. -/
theorem Window.boundary_test {p : RollLadder c T k} (w : Window p 2) (ht : 0 < T) :
    k * w.v 2 0 ≤ 1 := by
  have d : HasDerivAt (w.v 1) (-1 + k*w.v 2 0) 0 := by
    have one := w.seed 1 (by norm_num)
    have zero := w.seed 0 (by norm_num)
    have row := w.row 1 (by norm_num) 0 (left_mem_Icc.mpr ht.le)
    norm_num [one, zero] at row
    exact row
  have h : -1 + k*w.v 2 0 ≤ 0 := by
    apply le_of_tendsto d.tendsto_slope_zero_right
    filter_upwards [Ioc_mem_nhdsGT ht] with t h
    simp only [zero_add, smul_eq_mul]
    have cap := (le_abs_self _).trans (w.cap 1 (by norm_num) t ⟨h.1.le, h.2⟩)
    rw [w.seed 1 (by norm_num), if_pos rfl]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h.1.le) (sub_nonpos.mpr cap)
  linarith only [h]

theorem galerkin_exists (p : RollLadder c T k) (ht : 0 ≤ T) (phase : Continuous p.phase) (n : ℕ) :
    ∃ w : Window p n, ∀ i, ¬ |i| < (n:ℤ) → ∀ t, w.v i t = 0 := by
  have hk : 0 ≤ k := p.coupling.symm ▸ mul_nonneg (exp_pos _).le c.nonneg
  obtain ⟨v, hv, zero, seed, rows⟩ := roll_cut_exists ht hk n
  let source := fun s => 6 * exp (-s) * (cos (p.phase s) * v 0 s)
  have ct : Continuous source := by
    have := hv 0
    unfold source
    fun_prop
  refine ⟨{
    v := v, W := fun t => ∫ s in (0:ℝ)..t, source s
    cap := fun j _ _ h => cut_bound v zero seed rows h j
    seed := seed, row := rows, start := by simp, source := ?_ }, zero⟩
  intro t _
  exact intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 t)
    ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt

end
end Navier.Shear.Nonlinear.Column.RollLadder

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.Window.boundary_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.Window.boundary_test

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.galerkin_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.galerkin_exists
