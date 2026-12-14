import Mhd.Hall.Layer.CellShift

/-! Strong field error, including the half-cell change of physical registration. -/

noncomputable section

namespace Mhd.HallLayer.Cell

open MeasureTheory Finset

variable {N : ℕ} {ε : ℝ}

/-- Cell i covers [iε,(i+1)ε] translated by the negative offset.
Zero gives edge cells and ε/2 gives the requested centered cells. -/
def errorSq (ε : ℝ) (a : Fin N → ℂ) (f : ℝ → ℂ) (offset : ℝ) : ℝ :=
  ∑ i : Fin N, ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε,
    ‖a i - f (x - offset)‖ ^ 2

theorem centered_eq (a : Fin N → ℂ) (f : ℝ → ℂ) :
    errorSq ε a f (ε / 2) =
      ∑ i : Fin N, ∫ x in (i.val : ℝ) * ε - ε / 2..((i.val : ℝ) + 1) * ε - ε / 2,
        ‖a i - f x‖ ^ 2 := by
  refine sum_congr rfl fun i _ ↦ ?_
  exact intervalIntegral.integral_comp_sub_right (fun x ↦ ‖a i - f x‖ ^ 2) (ε / 2)

/-- Minkowski for the sum of cell integrals. The slack covers a vanishing term. -/
theorem triangle {F G : Fin N → ℝ → ℂ} {A B : ℝ} (hε : 0 < ε)
    (hf : ∀ i, Continuous (F i)) (hg : ∀ i, Continuous (G i))
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (fa : (∑ i : Fin N, ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, ‖F i x‖ ^ 2) ≤ A ^ 2)
    (gb : (∑ i : Fin N, ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, ‖G i x‖ ^ 2) ≤ B ^ 2) :
    (∑ i : Fin N, ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε,
      ‖F i x + G i x‖ ^ 2) ≤ (A + B) ^ 2 := by
  refine (Real.sqrt_le_iff.mp (show √_ ≤ A + B from ?_)).2
  apply le_of_forall_pos_le_add
  intro r hr
  let a := A + r / 2
  let b := B + r / 2
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  rw [show A + B + r = a + b by unfold a b; ring, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos pa pb)
  rw [mul_sum]
  calc
    _ ≤ ∑ i : Fin N, ((a + b) * b *
          (∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, ‖F i x‖ ^ 2) +
          (a + b) * a * (∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, ‖G i x‖ ^ 2)) := by
      refine sum_le_sum fun i _ ↦ ?_
      have cf := hf i
      have cg := hg i
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_mono_on (by linarith)
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)
        intro x _
        refine (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F i x) (G i x)) 2)
          (mul_pos pa pb).le).trans ?_
        nlinarith only [sq_nonneg (b * ‖F i x‖ - a * ‖G i x‖)]
      all_goals apply Continuous.intervalIntegrable; fun_prop
    _ ≤ (a + b) * b * a ^ 2 + (a + b) * a * b ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (fa.trans (pow_le_pow_left₀ ha (by unfold a; linarith) _)) (by positivity))
        (mul_le_mul_of_nonneg_left
          (gb.trans (pow_le_pow_left₀ hb (by unfold b; linarith) _)) (by positivity))
    _ = _ := by ring

variable {f v : ℝ → ℂ}

theorem edge_error (hε : 0 < ε) (hf : Continuous f) (a : Fin N → ℂ) :
    errorSq ε a f 0 =
      ε * ∑ i, ‖a i - averages N ε f i‖ ^ 2 + errorSq ε (averages N ε f) f 0 := by
  simp only [errorSq, sub_zero, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ average_pythagoras hε hf i _

theorem projection_error (hε : 0 < ε) (hf : Continuous f) :
    errorSq ε (averages N ε f) f 0 + ε * (∑ i, ‖averages N ε f i‖ ^ 2) =
      ∫ x in (0 : ℝ)..N * ε, ‖f x‖ ^ 2 := by
  have h := edge_error (N := N) hε hf (fun _ ↦ 0)
  simp only [zero_sub, norm_neg] at h
  rw [add_comm, ← h, ← sum_cells N ε (fun a b ↦ (hf.norm.pow 2).intervalIntegrable a b)]
  simp [errorSq]

/-- Changing the initialization costs its full mass discrepancy, including the mean. -/
theorem change_data (hε : 0 < ε) (hf : Continuous f) {a b : Fin N → ℂ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : errorSq ε a f 0 ≤ A ^ 2)
    (diff : ε * ∑ i, ‖b i - a i‖ ^ 2 ≤ B ^ 2) :
    errorSq ε b f 0 ≤ (A + B) ^ 2 := by
  have d := triangle (F := fun i x ↦ a i - f x) (G := fun i _ ↦ b i - a i)
    hε (fun i ↦ continuous_const.sub hf) (fun i ↦ continuous_const) ha hb
    (by simpa only [errorSq, sub_zero] using h) (by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, add_mul, one_mul,
        add_sub_cancel_left, ← mul_sum] using diff)
  simpa only [errorSq, sub_zero, sub_add_sub_cancel'] using d

/-- Move the continuum field, so the discrete field needs no derivative. -/
theorem centered (hε : 0 < ε) (hf : PeriodicH1 (N * ε) f v) {a : Fin N → ℂ} {A D : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (h : errorSq ε a f 0 ≤ A ^ 2)
    (deriv : (∫ x in (0 : ℝ)..N * ε, ‖v x‖ ^ 2) ≤ D ^ 2) :
    errorSq ε a f (ε / 2) ≤ (A + ε / 2 * D) ^ 2 := by
  have cont := hf.continuous
  have cg : Continuous (fun x ↦ f x - f (x - ε / 2)) := by fun_prop
  have d := triangle (F := fun i x ↦ a i - f x) (G := fun _ x ↦ f x - f (x - ε / 2))
    hε (fun i ↦ continuous_const.sub cont) (fun _ ↦ cg) ha
    (by positivity : 0 ≤ ε / 2 * D) (by simpa only [errorSq, sub_zero] using h) (by
      rw [sum_cells N ε (fun a b ↦ (cg.norm.pow 2).intervalIntegrable a b), mul_pow]
      exact (hf.shift_back_le (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_left deriv (sq_nonneg _)))
  simpa only [errorSq, sub_add_sub_cancel] using d

/-- Use two staggered circuits on an even grid and one length-two circuit on
an odd grid. In both cases the physical squared norm uses half the sum. -/
def physicalSq {ι : Type*} [Fintype ι] (ε : ℝ)
    (a : ι → Fin N → ℂ) (f : ι → ℝ → ℂ) : ℝ :=
  (∑ j, errorSq ε (a j) (f j) (ε / 2)) / 2

theorem physical_le {ι : Type*} [Fintype ι] {a : ι → Fin N → ℂ} {f : ι → ℝ → ℂ}
    {energy : ι → ℝ} {C E : ℝ}
    (bound : ∀ j, errorSq ε (a j) (f j) (ε / 2) ≤ (C * √(energy j)) ^ 2)
    (positive : ∀ j, 0 ≤ energy j) (total : (∑ j, energy j) / 2 = E) :
    physicalSq ε a f ≤ C ^ 2 * E := by
  unfold physicalSq
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun j _ ↦ bound j)) (by norm_num)).trans_eq ?_
  simp_rw [mul_pow, Real.sq_sqrt (positive _)]
  rw [← mul_sum, mul_div_assoc, total]

end Mhd.HallLayer.Cell
