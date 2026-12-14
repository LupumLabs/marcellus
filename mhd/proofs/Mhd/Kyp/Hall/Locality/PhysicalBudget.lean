import Mhd.Kyp.Hall.Locality.PhysicalBudgetPrice
import Mhd.Kyp.Hall.Locality.PhysicalBudgetMix
import Mhd.Kyp.Hall.Locality.PhysicalAffine
import Mhd.Kyp.Hall.Locality.LocalIntervals

/-!
# Exact polynomial tests at a prescribed rate and radius

The weak endpoint permits singular blocks. To recover a strict design,
mix its polynomial entries with any interior trial using the available
increase in squared rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Mhd.HallCycle Sampled Filter Topology

variable {m R : ℕ} {l : ℝ}

private theorem sampled [NeZero (2*m)] (w : Waves m) (hm : 3 ≤ m)
    (i) (hi : w.s i ≠ 0) : ∃ k, gap (m := m) k = w.s i^2 := by
  obtain ⟨k,hk⟩ := grid w hm i hi
  exact ⟨k,by rw [gap,← hk]; ring⟩

theorem Design.realize_weak [NeZero (2*m)] (hm : 3 ≤ m) (hl : 0 < l) (D : Design R)
    (h : ∀ k, D.Covers (budget l) (gap (m := m) k)) :
    Admissible (m := m) (D.matrix l⁻¹) ∧ Weak (m := m) 0 l (D.matrix l⁻¹) := by
  obtain ⟨w⟩ := waves_nonempty m
  have hw : ∀ i, w.s i ≠ 0 → ∀ x, 0 ≤ modePerformance (w.s i) l (D.block l⁻¹ (w.s i)) x := by
    intro i hi
    obtain ⟨k,hk⟩ := sampled w hm i hi
    exact (D.covers_iff hl hi).mp (hk ▸ h k)
  exact w.of_action_weak hm (D.action l⁻¹ w) (fun _ _ => Recovery.block_symmetric _ _ _ _)
    (fun i hi => Window.mode (Recovery.block_symmetric _ _ _ _) (hw i hi)) hw

theorem Design.realize_strict [NeZero (2*m)] (hm : 3 ≤ m) (hl : 0 < l) (D : Design R)
    (h : ∀ k, D.Beats (budget l) (gap (m := m) k)) :
    Admissible (m := m) (D.matrix l⁻¹) ∧ Strict (m := m) 0 l (D.matrix l⁻¹) := by
  obtain ⟨w⟩ := waves_nonempty m
  apply w.of_action hm (D.action l⁻¹ w)
  intro i hi
  obtain ⟨k,hk⟩ := sampled w hm i hi
  have hh := (D.beats_iff hl hi).mp (hk ▸ h k)
  refine ⟨Recovery.block_symmetric _ _ _ _,Window.mode (s := w.s i) (l := l)
    (Recovery.block_symmetric _ _ _ _) ?_,hh⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,modePerformance]
  exact (hh x hx).le

theorem weak_rate_iff (hm : 3 ≤ m) (hl : 0 < l) :
    l ∈ localWeakRates m R ↔ ∃ D : Design R, ∀ k, D.Covers (budget l) (gap (m := m) k) := by
  constructor
  · rintro ⟨_,inst,B,hr,hs,hw⟩
    obtain ⟨K,hK,hc,hf⟩ := projected hm hr hs hw
    obtain ⟨w⟩ := waves_nonempty m
    obtain ⟨D,hD⟩ := design_of_kernel w hK hc
    refine ⟨Design.combine l 0 D D,fun k => ?_⟩
    obtain ⟨i,hi,hk⟩ := sample_mode w hm k
    rw [← hk,Design.covers_iff _ hl hi,Design.scale_block hl]
    obtain ⟨hs,hp⟩ := hf w i hi
    obtain ⟨hu,hp',hw',hv⟩ := hD i hi
    simpa only [Design.block,one_mul,hu,hp',hw',hv] using Recovery.project hs hp
  rintro ⟨D,hD⟩
  haveI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨ha,hp⟩ := D.realize_weak hm hl hD
  exact ⟨hl,inferInstance,_,D.radius _,ha.symmetric,hp⟩

theorem strict_rate_iff (hm : 3 ≤ m) (hl : 0 < l) :
    l ∈ localStrictRates m R ↔ ∃ D : Design R, ∀ k, D.Beats (budget l) (gap (m := m) k) := by
  constructor
  · intro h
    have hw := local_weak_attained hm ⟨_,local_subset m R h⟩
    obtain ⟨D,hD⟩ := (weak_rate_iff hm hw.1).mp hw
    obtain ⟨E,hE⟩ := (strict_iff hm).mp ⟨_,h⟩
    have hb : ∀ᶠ q : ℝ in atTop, E.peak m hm < budget q :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).const_mul_atTop
        (by norm_num : (0:ℝ) < 4/15)).eventually (eventually_gt_atTop _)
    obtain ⟨q,hq,he⟩ := ((eventually_gt_atTop 0).and hb).exists
    let a := Recovery.Weights.of_lt hw.1 (local_strict_above h) q
    have hn := (E.beats_iff_peak hm (budget_pos hq)).mpr ⟨hE,he⟩
    refine ⟨Design.combine (1-a.share) a.share D E,fun k =>
      Design.mix a.positive a.below.le (budget_pos hw.1) (budget_pos hq) (budget_pos hl)
        ?_ (hD k) (hn k)⟩
    unfold budget
    linarith only [a.budget]
  rintro ⟨D,hD⟩
  haveI : NeZero (2*m) := ⟨by omega⟩
  exact ⟨hl,inferInstance,_,D.radius _,D.realize_strict hm hl hD⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
