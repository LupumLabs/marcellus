import Mhd.Kyp.Hall.Locality.DefectFrontierContinuity

/-!
# A uniform comparison for Hall performance at two contrasts

Use the same reference form for the slack of a strict storage and
the contrast loss of an arbitrary weak storage. The bound only sees
the compression of each storage to live inputs.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle

variable {m : ℕ} [NeZero (2*m)] {c d q l ε : ℝ} {B : Storage m}

def reference (x : State m) := budget 0 x + budget 1 x

def Margin (c q ε : ℝ) (B : Storage m) : Prop :=
  ∀ x ∈ unitLive m, ε * reference x ≤ performance c q B x

private theorem reference_nonneg (x : State m) : 0 ≤ reference x := by
  have h (u : State m) : 0 ≤ u ⬝ᵥ u :=
    Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (u i)
  exact add_nonneg (add_nonneg (h x) (h _)) (add_nonneg (h x) (h _))

theorem strict_margin (h : Strict c q B) : ∃ ε, 0 < ε ∧ Margin c q ε B := by
  have hf : Continuous (performance c q B) := by
    unfold performance supply
    simp only [← act]
    fun_prop
  have hg : Continuous (fun z : ℝ × State m => -reference z.2) := by
    unfold reference budget
    simp only [← act]
    fun_prop
  obtain ⟨ε,he,hu⟩ := perturb (compact_unit m) hf hg (fun x hx => (h x hx.2 (nonzero hx)).le)
    (fun x hx he => ((h x hx.2 (nonzero hx)).ne' he).elim)
  refine ⟨ε,he,fun x hx => ?_⟩
  have ht := hu x hx
  simp only [mul_neg,← sub_eq_add_neg] at ht
  exact (sub_pos.mp ht).le

theorem weak_of_unit (h : ∀ x ∈ unitLive m, 0 ≤ performance c q B x) : Weak c q B := by
  intro x hx
  by_cases hn : x = 0
  · simp [hn,performance,supply]
  have hy : ‖x‖⁻¹ • x ∈ unitLive m := ⟨by simp [norm_smul,hn],(liveSpace m).smul_mem _ hx⟩
  have hp := h _ hy
  rw [scale_performance] at hp
  exact nonneg_of_mul_nonneg_right hp (by positivity)

theorem Margin.weak (h : Margin c q ε B) (he : 0 ≤ ε) : Weak c q B :=
  weak_of_unit (fun x hx => (mul_nonneg he (reference_nonneg x)).trans (h x hx))

/-- A weak storage controls its contrast loss on every live input.
There is no ambient bound on its uncharged leakage. -/
theorem contrast_loss (hs : LiveSymm B) (hw : Weak c l B) (hl : 0 < l) (d : ℝ)
    {x : State m} (hx : Live x) :
    |performance d l B x - performance c l B x| ≤ 4*l*|d-c| * reference x := by
  have h : performance d l B x - performance c l B x =
      4*l*(d-c)*(gain 1 B x - gain 0 B x) := by
    rw [performance,performance,← gain,← gain,gain_affine d,gain_affine c]
    ring
  rw [h,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 4*l by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add (exchange_bound 1 hs hw hx) (exchange_bound 0 hs hw hx)).trans_eq
      (add_comm _ _))) (by positivity)

/-- The same matrix gives a certified margin at a different contrast. -/
theorem Margin.shift (h : Margin c q ε B) (hs : LiveSymm B) (hq : 0 < q)
    (he : 0 ≤ ε) (d : ℝ) : Margin d q (ε - 4*q*|d-c|) B := by
  intro x hx
  have ht := (abs_le.mp (contrast_loss hs (h.weak he) hq d hx.2)).1
  linarith only [ht,h x hx]

/-- A single excluded contrast bounds the relative margin of every trial. -/
theorem Margin.separation {R : ℕ} {p : Prop} (h : Margin c q ε B) (hb : Local p R B)
    (hq : 0 < q) (hn : ¬(weakSet p m R d).Nonempty) : ε < 4*q*|d-c| := by
  by_contra! hl
  have he := (show 0 ≤ 4*q*|d-c| by positivity).trans hl
  exact hn ⟨q,hq,B,hb,(h.shift hb.symm hq he d).weak (sub_nonneg.mpr hl)⟩

/-- The original storage keeps at least half its relative slack throughout
this closed interval. -/
theorem Margin.half (h : Margin c q ε B) (hs : LiveSymm B) (hq : 0 < q)
    (he : 0 < ε) (hd : |d-c| ≤ ε/(8*q)) : Margin d q (ε/2) B := by
  intro x hx
  have hu : ε/2 ≤ ε - 4*q*|d-c| := by linarith only [(le_div_iff₀ (by positivity)).mp hd]
  exact (mul_le_mul_of_nonneg_right hu (reference_nonneg x)).trans (h.shift hs hq he.le d x hx)

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
