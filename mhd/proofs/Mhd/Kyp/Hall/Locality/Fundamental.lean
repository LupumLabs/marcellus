import Mhd.Kyp.Hall.Locality.DarkCompression
import Mhd.Kyp.Hall.Locality.ModeRecovery

/-!
# Only the fundamental frequency can determine the minimum rate

At the weak floor the rate times the squared gap is at least 9/5.
Every other positive squared frequency is at least twice the gap
squared, so the explicit trial can afford all of them even at 7/4.
The strict separation of these budgets lets us test a single real
block without an extra lower bound on its rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Real Mhd.HallCycle

variable {m : ℕ} {l L : ℝ}

def WeakBlock (s l : ℝ) : Prop :=
  ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U.IsSymm ∧ ∀ x, 0 ≤ modePerformance s l U x

theorem ModeTrial.weak {s : ℝ} {U : Matrix (Fin 4) (Fin 4) ℝ} (h : ModeTrial s l U) :
    WeakBlock s l := by
  refine ⟨U,h.symmetric,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,modePerformance]
  exact (h.strict x hx).le

theorem weak_nonempty (hm : 3 ≤ m) : (weakRates m).Nonempty :=
  ⟨_,strict_subset_weak m (trial_mem hm)⟩

theorem inf_budget (hm : 3 ≤ m) : 7/4 / sin (π/m)^2 < sInf (weakRates m) := by
  have hp := sq_pos_of_pos (gap_pos hm)
  apply lt_of_lt_of_le (div_lt_div_of_pos_right (show (7:ℝ)/4 < 9/5 by norm_num) hp)
  apply le_csInf (weak_nonempty hm)
  rintro l ⟨hl,inst,c,B,hs,hw⟩
  obtain ⟨f,hf,he,hd⟩ := dark_wave hm
  have h := hw.linear_mode_bound hs hf hp he (hd c)
  rw [div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,sin_sq_le_one (π/m)]

private theorem higher {s r : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (h : 7/4 ≤ l*r^2) (he : 2*r^2 ≤ s^2) : ∃ U, ModeTrial s l U := by
  have ht : 7/2 ≤ l*s^2 := by linarith only [h,mul_le_mul_of_nonneg_left he hl.le]
  have h₅ : Real.sqrt 21*s^5 ≤ 5 := by
    have b : Real.sqrt 21 ≤ 5 := by nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)]
    exact (mul_le_of_le_one_right (by positivity)
      (show s^5 ≤ 1 by simpa using pow_le_pow_left₀ hs.le hu 5)).trans b
  refine ⟨_,Modal.trial hs hu hl ?_⟩
  linarith only [pow_le_pow_left₀ (by norm_num) ht 2,sq_nonneg s,
    pow_le_pow_left₀ hs.le hu 4,h₅,pow_le_pow_left₀ hs.le hu 6]

private theorem split {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (w : Waves m) (i)
    (hi : w.s i ≠ 0) (hl : 0 < l) (h : 7/4 / sin (π/m)^2 ≤ l) :
    w.s i = sin (π/m) ∨ ∃ U, ModeTrial (w.s i) l U := by
  have hn : w.f i ≠ 0 := by
    intro e
    have a := w.magnetic i i
    simp [e] at a
  have hp := lt_of_le_of_ne (w.nonneg i) hi.symm
  exact (second_gap hm hp hn (w.eigen i)).imp_right
    (higher hp (w.range hm i hi).2 hl ((div_le_iff₀ (sq_pos_of_pos (gap_pos hm))).mp h))

theorem strict_of_first (hm : 3 ≤ m) (hl : 0 < l)
    (h : 7/4 / sin (π/m)^2 ≤ l) (hf : ∃ U, ModeTrial (sin (π/m)) l U) :
    l ∈ strictRates m := by
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨w⟩ := waves_nonempty m
  refine ⟨hl,inferInstance,w.lift hm ?_⟩
  intro i hi
  exact (split hm w i hi hl h).elim (fun e => e.symm ▸ hf) id

theorem above_first (hm : 3 ≤ m) (hl : 0 < l) (hf : WeakBlock (sin (π/m)) l)
    (hL : l < L) : ∃ U, ModeTrial (sin (π/m)) L U := by
  obtain ⟨_,hs,h⟩ := hf
  exact recover_mode (gap_pos hm) (sin_le_one _) hl hL hs h

theorem first_floor (hm : 3 ≤ m) (hl : 0 < l) (hf : WeakBlock (sin (π/m)) l) :
    sInf (weakRates m) ≤ l := by
  by_contra! h
  obtain ⟨L,hL,hb⟩ := exists_between (max_lt (inf_budget hm) h)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  have hs := strict_of_first hm (hl.trans h₂) h₁.le (above_first hm hl hf h₂)
  exact hb.not_ge (csInf_le ⟨0,fun _ ha => ha.1.le⟩ (strict_subset_weak m hs))

/-- Even when the original witness uses a defect, an admissible homogeneous
matrix can realize weak performance at exactly the same positive rate. -/
theorem homogeneous_of_first (hm : 3 ≤ m) (hl : 0 < l) (hf : WeakBlock (sin (π/m)) l)
    [NeZero (2*m)] : ∃ B : Storage m, Admissible B ∧ Weak 0 l B := by
  obtain ⟨w⟩ := waves_nonempty m
  apply w.lift_weak hm
  intro i hi
  have hw : WeakBlock (w.s i) l := by
    rcases split hm w i hi hl ((inf_budget hm).le.trans (first_floor hm hl hf)) with e|⟨_,h⟩
    · rwa [e]
    exact h.weak
  obtain ⟨_,hs,h⟩ := hw
  exact bounded_mode (lt_of_le_of_ne (w.nonneg i) hi.symm) (w.range hm i hi).2 hl hs h

/-- Exact test at one real frequency, regardless of the size of the cycle. -/
theorem weak_iff_first (hm : 3 ≤ m) (hl : 0 < l) :
    l ∈ weakRates m ↔ WeakBlock (sin (π/m)) l := by
  refine ⟨fun h => weak_mode_of_dark hm h,fun h => ?_⟩
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨B,hb,hp⟩ := homogeneous_of_first hm hl h
  exact ⟨hl,inferInstance,0,B,hb.symmetric,hp⟩

end
end Mhd.Kyp.Hall.Model.Cycle
