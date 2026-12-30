import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailDebit

/-! # Angular cost on the original unit square

For a unit normal e and δ ≤ 1/4096 the band has area at most
(693/200)δ. When both variable coefficients are small, the fixed
coefficient forces both coordinates towards the far corner.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAngle

open RaySurface RayBudget RayAngle JointTailStrip Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

set_option autoImplicit false
noncomputable section

variable {e : Space} {t b δ w : ℝ} {a : Plane}

def cut : ℝ := 400 / 693

theorem coord (unit : ‖e‖ = 1) (tiny : δ ≤ 1/4096) (h : a ∈ band e δ)
    (w1 : |e 1| ≤ w) (w2 : |e 2| ≤ w) :
    1 - w/cut ≤ a.1 ∧ 1 - w/cut ≤ a.2 := by
  have cp : 0 < cut := by unfold cut; norm_num
  have wp := (abs_nonneg _).trans w1
  by_cases high : cut ≤ w
  · have u := (le_div_iff₀ cp).mpr (show 1*cut ≤ w by simpa)
    exact ⟨by linarith [h.1.1.1],by linarith [h.1.2.1]⟩
  have one : (e 0)^2 + (e 1)^2 + (e 2)^2 = 1 := by
    simpa [unit,Fin.sum_univ_three,Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq e).symm
  have big : cut + 1/4096 ≤ |e 0| := by
    by_contra! low
    have p := pow_le_pow_left₀ (abs_nonneg _) low.le 2
    have q := pow_le_pow_left₀ (abs_nonneg _) (w1.trans (not_le.mp high).le) 2
    have r := pow_le_pow_left₀ (abs_nonneg _) (w2.trans (not_le.mp high).le) 2
    rw [sq_abs] at p q r
    unfold cut at p q r
    linarith only [one,p,q,r]
  have low := h.2
  rw [dot] at low
  have c := abs_sub_abs_le_abs_sub (e 0) (e 0 + e 1 * a.1)
  have d := abs_sub_abs_le_abs_sub (e 0 + e 1 * a.1) (e 0 + e 1 * a.1 + e 2 * a.2)
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos h.1.1.1] at c
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos h.1.2.1] at d
  have sum : cut ≤ w*a.1 + w*a.2 := by
    linarith only [low,c,d,big,tiny,mul_le_mul_of_nonneg_right w1 h.1.1.1.le,
      mul_le_mul_of_nonneg_right w2 h.1.2.1.le]
  have side (x : ℝ) (le : cut ≤ w*x+w) : 1-w/cut ≤ x := by
    have sq := sq_nonneg (cut-w)
    have aux := mul_le_mul_of_nonneg_left le cp.le
    rw [sub_le_comm,le_div_iff₀ cp]
    have wp' : 0 < w := lt_of_le_of_ne wp (by intro eq; rw [← eq] at le; linarith)
    apply le_of_mul_le_mul_left _ wp'
    linarith only [sq,aux]
  exact ⟨side _ (by linarith [mul_le_of_le_one_right wp h.1.2.2.le]),
    side _ (by linarith [mul_le_of_le_one_right wp h.1.1.2.le])⟩

theorem slice {S : Set ℝ} (pos : 0 < |t|) (sub : ∀ x ∈ S, |b+t*x| ≤ δ) :
    volume S ≤ ENNReal.ofReal (2*δ/|t|) := by
  have nz := abs_pos.mp pos
  have inc : S ⊆ Icc (-b/t - δ/|t|) (-b/t + δ/|t|) := by
    intro x hx
    have eq : b+t*x = t * (x - -b/t) := by field_simp; ring
    have low := sub x hx
    rw [eq,abs_mul,mul_comm,← le_div_iff₀ pos] at low
    obtain ⟨u,v⟩ := abs_le.mp low
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono inc).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

theorem integrate {f : ℝ → Set ℝ} (wp : 0 < w) (dp : 0 ≤ δ)
    (win : ∀ x y, y ∈ f x → x ∈ Icc (1-w/cut) 1)
    (le : ∀ x, volume (f x) ≤ ENNReal.ofReal (2*δ/w)) :
    (∫⁻ x, volume (f x)) ≤ ENNReal.ofReal (693/200*δ) := by
  let I := Icc (1-w/cut) 1
  calc
    _ ≤ ∫⁻ x, I.indicator (fun _ => ENNReal.ofReal (2*δ/w)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx]
        exact le x
      have empty : f x = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy => hx (win _ _ hy)
      simp only [indicator_of_notMem hx,empty,measure_empty,le_refl]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold cut
      field_simp
      ring

theorem area (unit : ‖e‖ = 1) (tiny : δ ≤ 1/4096) :
    volume (band e δ) ≤ ENNReal.ofReal (693/200*δ) := by
  rcases (band e δ).eq_empty_or_nonempty with eq|⟨a,h⟩
  · simp [eq]
  have dp : 0 ≤ δ := (abs_nonneg _).trans h.2
  have width := wide unit (by linarith) h
  rw [Measure.volume_eq_prod]
  rcases le_total |e 2| |e 1| with fst|snd
  · have pos : 0 < |e 1| := by rcases width with g|g <;> linarith
    rw [Measure.prod_apply_symm (JointTailStrip.measurable e δ)]
    apply JointMixedAngle.integrate pos dp
    · intro y x hy
      have hit : (x,y) ∈ band e δ := hy
      exact ⟨(coord unit tiny hit le_rfl fst).2,hit.1.2.2.le⟩
    intro y
    refine JointMixedAngle.slice (b := e 0 + e 2 * y) pos ?_
    intro x hx
    have v : |⟪e,dir (x,y)⟫| ≤ δ := hx.2
    rw [dot] at v
    exact (by simpa only [add_right_comm] using v)
  have pos : 0 < |e 2| := by rcases width with g|g <;> linarith
  rw [Measure.prod_apply (JointTailStrip.measurable e δ)]
  apply JointMixedAngle.integrate pos dp
  · intro x y hy
    have hit : (x,y) ∈ band e δ := hy
    exact ⟨(coord unit tiny hit snd le_rfl).1,hit.1.1.2.le⟩
  intro x
  refine JointMixedAngle.slice (b := e 0 + e 1 * x) pos ?_
  intro y hy
  have v : |⟪e,dir (x,y)⟫| ≤ δ := hy.2
  rwa [dot] at v

theorem price {n m K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
    (s : Level.Sample p q 0 z) (hk : 12 ≤ K) (L : ℕ) (j : Fin m) :
    200 * (2:ℝ≥0∞)^K * volume (JointTailDebit.hidden s L K j) ≤ 693 := by
  rcases Resolution.BranchSpectrum.alternative (s.reg j).off q L with flat|⟨u,axis,tr⟩
  · have empty : JointTailDebit.hidden s L K j = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => h.2.1 flat
    rw [empty,measure_empty,mul_zero]
    exact bot_le
  have sub : JointTailDebit.hidden s L K j ⊆ blind u K := fun _ h => ⟨h.1,h.2.2 u axis tr⟩
  have lo : (4096:ℝ) ≤ 2^K := by
    rw [show (4096:ℝ) = 2^12 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hk
  rw [JointTailStrip.eq] at sub
  have hi := JointMixedAngle.area axis.1 (show (1:ℝ)/2^K ≤ 1/4096 by gcongr)
  refine (mul_le_mul_right ((measure_mono sub).trans hi) _).trans_eq ?_
  have val : 200 * (2:ℝ≥0∞)^K = ENNReal.ofReal (200*(2:ℝ)^K) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [val,← ENNReal.ofReal_mul (by positivity),
    show 200*(2:ℝ)^K * (693/200 * (1/2^K)) = 693 by field_simp]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAngle
