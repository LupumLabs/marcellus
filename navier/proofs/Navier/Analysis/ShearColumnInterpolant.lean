import Navier.Analysis.ShearColumnStencil

/-!
# Linear trials on a uniform mesh

Each increment is switched on linearly across one closed cell. Completed
increments telescope, and future increments vanish.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

open Set

set_option autoImplicit false
noncomputable section

def knotAt (T : ℝ) (n i : ℕ) := (i : ℝ) * (T / (n : ℝ))

private def increment (v : ℕ → strip.Field) (u : ℝ) (i : ℕ) :=
  min 1 (max 0 (u - i)) • (v (i+1) - v i)

def interpolate (T : ℝ) (n : ℕ) (v : ℕ → strip.Field) (t : ℝ) :=
  v 0 + ∑ i ∈ Finset.range n, increment v (t * (n / T)) i

variable {T : ℝ} {n : ℕ}

theorem interpolate_cont (_hT : 0 < T) (_hn : 0 < n) (v : ℕ → strip.Field) :
    ContinuousOn (interpolate T n v) (Icc 0 T) := by
  unfold interpolate increment
  apply Continuous.continuousOn
  fun_prop

private theorem scaled (hT : 0 < T) (hn : 0 < n) (i : ℕ) :
    knotAt T n i * (n / T) = i := by
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold knotAt
  field_simp

private theorem past (v : ℕ → strip.Field) {u : ℝ} {i : ℕ} (hu : (i : ℝ) ≤ u) :
    ∑ j ∈ Finset.range i, increment v u j = v i - v 0 := by
  rw [← Finset.sum_range_sub v i]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.mp hj
  have hk : 1 ≤ u - j := by linarith only [h,hu]
  rw [increment, min_eq_left (hk.trans (le_max_right _ _)), one_smul]

private theorem future (v : ℕ → strip.Field) {u : ℝ} {i : ℕ} (hu : u ≤ (i : ℝ)) :
    ∑ j ∈ Finset.Ico i n, increment v u j = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h : (i : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
  rw [increment, max_eq_left (sub_nonpos.mpr (hu.trans h)), min_eq_right zero_le_one, zero_smul]

theorem interpolate_node (hT : 0 < T) (hn : 0 < n) (v : ℕ → strip.Field)
    (i : ℕ) (hi : i ≤ n) : interpolate T n v (knotAt T n i) = v i := by
  rw [interpolate, scaled hT hn, ← Finset.sum_range_add_sum_Ico _ hi,
    past v le_rfl, future v le_rfl, add_zero, add_sub_cancel]

theorem on_cell (hT : 0 < T) (hn : 0 < n) (v : ℕ → strip.Field)
    (i : ℕ) (hi : i < n) {t : ℝ} (ht : t ∈ Ioo (knotAt T n i) (knotAt T n (i+1))) :
    t * (n / T) - i ∈ Icc (0 : ℝ) 1 ∧
      interpolate T n v t = v i + (t * (n / T) - i) • (v (i+1) - v i) := by
  have hr : 0 < n / T := by positivity
  have hl := mul_le_mul_of_nonneg_right ht.1.le hr.le
  have hu := mul_le_mul_of_nonneg_right ht.2.le hr.le
  rw [scaled hT hn] at hl hu
  have k : t * (n / T) - i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr hl, ?_⟩
    push_cast at hu
    linarith only [hu]
  refine ⟨k, ?_⟩
  rw [interpolate, ← Finset.sum_range_add_sum_Ico _ (show i+1 ≤ n from hi),
    Finset.sum_range_succ, past v hl, future v hu, add_zero, ← add_assoc,
    add_sub_cancel, increment, max_eq_right k.1, min_eq_right k.2]

theorem interpolate_cell (hT : 0 < T) (hn : 0 < n) (v : ℕ → strip.Field)
    (i : ℕ) (hi : i < n) {t : ℝ} (ht : t ∈ Ioo (knotAt T n i) (knotAt T n (i+1))) :
    (∃ k ∈ Icc (0 : ℝ) 1, interpolate T n v t = (1-k) • v i + k • v (i+1)) ∧
    HasDerivAt (interpolate T n v) (((n : ℝ) / T) • (v (i+1) - v i)) t := by
  obtain ⟨hk,he⟩ := on_cell hT hn v i hi ht
  refine ⟨⟨_, hk, ?_⟩, ?_⟩
  · rw [he, smul_sub, sub_smul (1 : ℝ), one_smul]
    abel
  have d := ((((hasDerivAt_id' t).mul_const (n / T)).sub_const (i : ℝ)).smul_const
    (v (i+1) - v i)).const_add (v i)
  rw [one_mul] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (on_cell hT hn v i hi hs).2

theorem interpolate_guard (_hT : 0 < T) (_hn : 0 < n) (v : ℕ → strip.Field)
    (hv : ∀ i : ℕ, ∀ j : strip.waves, 6 < |j.val.1| → v i j = 0) :
    ∀ t ∈ Ioo 0 T, ∀ j : strip.waves, 6 < |j.val.1| → interpolate T n v t j = 0 := by
  intro t _ j hj
  rw [interpolate, PiLp.add_apply, hv 0 j hj, zero_add]
  refine Finset.sum_induction _ (fun z : strip.Field => z j = 0) ?_ rfl ?_
  · intro a b ha hb
    rw [PiLp.add_apply, ha, hb, zero_add]
  · intro i _
    simp [increment, hv _ j hj]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_cell

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_node' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_node

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_guard' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_guard

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_cont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.interpolate_cont
