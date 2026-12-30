import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPattern

/-! # Strict sign margins measured in physical field units

At both endpoints of every bracket an arbitrary response error
of order t^m h^(2m+1) is allowed. The constant depends on m and
the relative location tolerance, not on the parameter ratio.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMargin

open BranchPairsLattice BranchPairsScale BranchPairsPattern Filter Metric Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {t h ε : ℝ}

theorem positive (m : ℕ) (tp : 0 < t) (hp : 0 < h) : 0 < size m t h := by
  unfold size
  positivity

theorem tests (m : ℕ) (ep : 0 < ε) (small : ε < 1) :
    ∀ᶠ w : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 0, 0 < w.1.1 → 0 < w.1.2 → ∀ i : Spot m,
      (axial m w.1.1 w.1.2 (w.1.2*(site i-ε)) + size m w.1.1 w.1.2 * w.2.1) *
      (axial m w.1.1 w.1.2 (w.1.2*(site i+ε)) + size m w.1.1 w.1.2 * w.2.2) < 0 := by
  let W := (ℝ × ℝ) × (ℝ × ℝ)
  have one (i : Spot m) : ∀ᶠ w : W in 𝓝 0, 0 < w.1.1 → 0 < w.1.2 →
      (axial m w.1.1 w.1.2 (w.1.2*(site i-ε)) + size m w.1.1 w.1.2 * w.2.1) *
      (axial m w.1.1 w.1.2 (w.1.2*(site i+ε)) + size m w.1.1 w.1.2 * w.2.2) < 0 := by
    obtain ⟨R,cr,er,lr⟩ := scaled m (site i-ε)
    obtain ⟨S,cs,es,ls⟩ := scaled m (site i+ε)
    have f : Tendsto (fun w : W => w.1) (𝓝 0) (𝓝 0) := continuousAt_fst
    have a : ContinuousAt (fun w : W => (R w.1+w.2.1)*(S w.1+w.2.2)) 0 :=
      ((cr.continuousAt.comp (f := Prod.fst) continuousAt_fst).add continuousAt_snd.fst).mul
        ((cs.continuousAt.comp (f := Prod.fst) continuousAt_fst).add continuousAt_snd.snd)
    have lt : ∀ᶠ w : W in 𝓝 0, (R w.1+w.2.1)*(S w.1+w.2.2) < 0 :=
      a.eventually (gt_mem_nhds (by simpa [er,es] using cross i ep small))
    filter_upwards [lt,f.eventually lr,f.eventually ls] with w hw rs ss tp hp
    rw [rs,ss,← mul_add,← mul_add,mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (positive m tp hp).ne') hw
  filter_upwards [eventually_all.mpr one] with w hw tp hp i
  exact hw i tp hp

theorem uniform (m : ℕ) (ep : 0 < ε) (small : ε < 1) :
    ∃ c > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → ∀ f : ℝ → ℝ,
      (∀ y : ℝ, |y| ≤ w.2*(2*(m:ℝ)+1) →
        dist (f y) (axial m w.1 w.2 y) < c*size m w.1 w.2) → Signs m w.2 ε f := by
  obtain ⟨c,cp,ok⟩ := Metric.eventually_nhds_iff.mp (tests m ep small)
  refine ⟨c,cp,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ × ℝ) cp] with w hw tp hp f error i
  let e := fun y => (f (w.2*y)-axial m w.1 w.2 (w.2*y))/size m w.1 w.2
  have pos := positive m tp hp
  have bd (y) (hy : |y| ≤ 2*(m:ℝ)+1) : dist (e y) 0 < c := by
    have le : |w.2*y| ≤ w.2*(2*(m:ℝ)+1) := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left hy hp.le
    unfold e
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    simpa only [Real.dist_eq] using error _ le
  have b := abs_le.mp (bound i)
  have p := ok (y := (w,e (site i-ε),e (site i+ε))) (by
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨hw,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨bd _ (abs_le.mpr (by constructor <;> linarith)),
      bd _ (abs_le.mpr (by constructor <;> linarith))⟩) tp hp i
  have eq (y) : axial m w.1 w.2 (w.2*y) + size m w.1 w.2 * e y = f (w.2*y) := by
    unfold e
    rw [mul_div_cancel₀ _ pos.ne']
    ring
  simpa only [eq] using p

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMargin
