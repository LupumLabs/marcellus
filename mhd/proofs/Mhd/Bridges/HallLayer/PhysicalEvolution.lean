import Mhd.Bridges.HallLayer.RegisteredChain
import Mhd.Bridges.HallLayer.CellBudget

/-! Sampled graph trajectories compared with the full centered physical field. -/

namespace Mhd.LayerCertificate.Moments.Readout

open Mhd.HallLayer Mhd.HallLayer.Cell Mhd.HallLayer.CellLift Mhd.HallLayer.Propagation
open Mhd.HallLayer.SpectralCut (Comparison)
open CellFilter (HasEnergy)

variable {N : ℕ} {ε c e η : ℝ} {width : 0 < ε}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : zeroMean N →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean N} {K : H →L[ℂ] H}
  {B A : zeroMean N →ₗ[ℂ] zeroMean N}

private theorem initial_mean {s : zeroMean N} {m : ℂ} {f : ℝ → ℂ}
    (init : values width s m = samples N ε f) (μ : ℂ) :
    values width s (m + μ) = samples N ε (fun x ↦ f x + μ) := by
  funext i
  exact (add_assoc _ _ _).symm.trans (congrArg (· + μ) (congrFun init i))

private theorem common_mean (z : zeroMean N) (m μ : ℂ) (f : ℝ → ℂ) :
    errorSq ε (values width z (m + μ)) (fun x ↦ f x + μ) (ε / 2) =
      errorSq ε (values width z m) f (ε / 2) := by
  simp only [errorSq, values, ← add_assoc, add_sub_add_right_eq_sub]

variable (a : Readout width c J P K)
  (lift : Compression (E := ↥(zeroMean N)) J P K.toLinearMap B (ε / √(2 * c)))
  (graph : Comparison (E := ↥(zeroMean N)) B A η)

include lift graph

/-- The sampled mean m is retained, even when it differs from the physical mean μ. -/
theorem flow {g : ℝ} {u : ℝ → H} (hu : WeakFlow K g u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ) :
    ∃ (w : ℝ → zeroMean N) (m : ℂ), Flow A g w ∧
      values width (w 0) m = samples N ε (fun x ↦ a.field (u 0) x + μ) ∧
      ∀ t : ℝ, 0 ≤ t →
        errorSq ε (values width (w t) m) (fun x ↦ a.field (u t) x + μ) (ε / 2) ≤
          (spatial ε c η (t * |g|) * e) ^ 2 := by
  obtain ⟨s, m, init⟩ := split_samples width (samples N ε (a.field (u 0)))
  obtain ⟨w, hw, w₀⟩ := exists_flow graph.target.isSymmetric g s
  obtain ⟨z, hz, z₀⟩ := exists_flow graph.target.isSymmetric g (P (u 0))
  obtain ⟨v, hv, v₀⟩ := exists_flow graph.reference.isSymmetric g (P (u 0))
  refine ⟨w, m + μ, hw, by rw [w₀]; exact initial_mean init μ, fun t ht ↦ ?_⟩
  have keep : Flow A g (fun r ↦ w r - z r) := by
    intro r
    rw [map_sub, smul_sub]
    exact (hw r).sub (hz r)
  have dist := keep.norm_eq graph.target.isSymmetric t
  rw [w₀, z₀] at dist
  have bound := hu.hasEnergy a.positive a.injective he initial
  have hc := a.elliptic
  have ideal := lift.flow hu hv v₀ he bound ht (by positivity : 0 < (√(ε / √(2 * c)))⁻¹)
  rw [balanced (by positivity)] at ideal
  have gap := graph.flow_le hv hz (z₀.trans v₀.symm) ht
  rw [v₀] at gap
  rw [common_mean]
  exact a.combine he initial (bound t) init dist (by positivity) graph.nonneg
    (Real.sqrt_nonneg _) (lift.initial_energy he initial) ideal gap

/-- The registration costs are unchanged for arbitrary signed midpoint increments. -/
theorem midpoint_schedule {d : ℕ → ℝ} {u : ℕ → H} (hu : WeakSchedule K d u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ) :
    ∃ (w : ℕ → zeroMean N) (m : ℂ), Schedule A d w ∧
      values width (w 0) m = samples N ε (fun x ↦ a.field (u 0) x + μ) ∧
      ∀ n : ℕ,
        errorSq ε (values width (w n) m) (fun x ↦ a.field (u n) x + μ) (ε / 2) ≤
          (spatial ε c η (∑ j ∈ Finset.range n, |d j|) * e) ^ 2 := by
  obtain ⟨s, m, init⟩ := split_samples width (samples N ε (a.field (u 0)))
  obtain ⟨w, hw, w₀⟩ := exists_schedule graph.target.isSymmetric d s
  obtain ⟨z, hz, z₀⟩ := exists_schedule graph.target.isSymmetric d (P (u 0))
  obtain ⟨v, hv, v₀⟩ := exists_schedule graph.reference.isSymmetric d (P (u 0))
  refine ⟨w, m + μ, hw, by rw [w₀]; exact initial_mean init μ, fun n ↦ ?_⟩
  have keep : Schedule A d (fun r ↦ w r - z r) := by
    intro r
    rw [sub_sub_sub_comm, hw r, hz r, ← smul_sub, ← map_sub, ← smul_sub, sub_add_sub_comm]
  have dist := keep.norm_eq graph.target.isSymmetric n
  rw [w₀, z₀] at dist
  have bound := hu.hasEnergy a.positive a.injective he initial
  have hc := a.elliptic
  have ideal := lift.midpoint_schedule hu hv v₀ he bound n (by positivity : 0 < (√(ε / √(2 * c)))⁻¹)
  rw [balanced (by positivity)] at ideal
  have gap := graph.midpoint_schedule_le hv hz (z₀.trans v₀.symm) n
  rw [v₀] at gap
  rw [common_mean]
  exact a.combine he initial (bound n) init dist (by positivity) graph.nonneg
    (Real.sqrt_nonneg _) (lift.initial_energy he initial) ideal gap

/-- Same-step comparison for every signed d, with the same registration costs. -/
theorem midpoint {d : ℝ} {u : ℕ → H} (hu : WeakSteps K d u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ) :
    ∃ (w : ℕ → zeroMean N) (m : ℂ), Steps A d w ∧
      values width (w 0) m = samples N ε (fun x ↦ a.field (u 0) x + μ) ∧
      ∀ n : ℕ,
        errorSq ε (values width (w n) m) (fun x ↦ a.field (u n) x + μ) (ε / 2) ≤
          (spatial ε c η (n * |d|) * e) ^ 2 := by
  simpa only [Steps, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    a.midpoint_schedule lift graph (d := fun _ ↦ d) hu he initial μ

end Mhd.LayerCertificate.Moments.Readout

namespace Mhd.LayerCertificate.Moments

open Mhd.HallLayer Mhd.HallLayer.Cell Mhd.HallLayer.CellLift Mhd.HallLayer.Propagation
open CellFilter (HasEnergy)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : H →L[ℂ] H} {ε c e : ℝ}

private theorem rate {τ : ℝ} (hc : 0 < c) (ht : 0 ≤ τ) (he : 0 ≤ e)
    (hε : 0 < ε) (small : ε / √(2 * c) ≤ 1) :
    (spatial ε c (ε ^ 2 / (4 * c)) τ * e) ^ 2 ≤
      ((14 + 2 * τ) * √(ε / √(2 * c)) * e) ^ 2 :=
  pow_le_pow_left₀ (by unfold spatial; dsimp; positivity)
    (mul_le_mul_of_nonneg_right (corrected_spatial hε hc ht small) he) _

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain Mhd.LayerCertificate.Resistance

variable {x : Slice HatMoments} {buf y : Slice Link} {start : ℕ}
  {scale a : ℝ} {ρ : ℕ → ℝ → ℝ} {report : Chains} {b : Discrepancy}

/-- Successful assembly and scan give both sampled graph flows on the physical circuit. -/
theorem physical_flow
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    (ha : 0 < a)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    {J : zeroMean (count y.length) →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean (count y.length)}
    (view : Readout reg.width c J P K) (flux : CellFlux (count y.length) reg.width ρ J K)
    {g : ℝ} {u : ℝ → H} (hu : WeakFlow K g u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ) (small : ε / √(2 * c) ≤ 1) :
    let hn : 3 ≤ y.length := (assembled valid build).length.symm ▸ (assembled valid build).extent
    ∃ model : ChainEvolution (count y.length) reg.width c (scale * b.peak.val) ρ
      (decode hn start scale Link.discrete) (decode hn start scale Link.reference),
      (∃ (w : ℝ → zeroMean (count y.length)) (m : ℂ), Flow model.corrected g w ∧
        values reg.width (w 0) m = samples (count y.length) ε (fun x ↦ view.field (u 0) x + μ) ∧
        ∀ t : ℝ, 0 ≤ t →
          errorSq ε (values reg.width (w t) m) (fun x ↦ view.field (u t) x + μ) (ε / 2) ≤
            ((14 + 2 * (t * |g|)) * √(ε / √(2 * c)) * e) ^ 2) ∧
      (∃ (w : ℝ → zeroMean (count y.length)) (m : ℂ), Flow model.raw g w ∧
        values reg.width (w 0) m = samples (count y.length) ε (fun x ↦ view.field (u 0) x + μ) ∧
        ∀ t : ℝ, 0 ≤ t →
          errorSq ε (values reg.width (w t) m) (fun x ↦ view.field (u t) x + μ) (ε / 2) ≤
            (spatial ε c (2 * (count y.length * ε) * (scale * b.peak.val) + ε ^ 2 / (4 * c))
              (t * |g|) * e) ^ 2) := by
  intro hn
  obtain ⟨model, lift⟩ := registered_chain valid build run sel reg ha bounds view flux
  obtain ⟨w, m, hw, h₀, bound⟩ := view.flow lift model.cell hu he initial μ
  exact ⟨model, ⟨w, m, hw, h₀, fun t ht ↦
    (bound t ht).trans (rate view.elliptic (by positivity) he reg.width small)⟩,
    view.flow lift model.measured hu he initial μ⟩

/-- Both registered graphs follow the physical schedule, including reversals and zero steps. -/
theorem physical_midpoint_schedule
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    (ha : 0 < a)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    {J : zeroMean (count y.length) →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean (count y.length)}
    (view : Readout reg.width c J P K) (flux : CellFlux (count y.length) reg.width ρ J K)
    {d : ℕ → ℝ} {u : ℕ → H} (hu : WeakSchedule K d u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ) (small : ε / √(2 * c) ≤ 1) :
    let hn : 3 ≤ y.length := (assembled valid build).length.symm ▸ (assembled valid build).extent
    ∃ model : ChainEvolution (count y.length) reg.width c (scale * b.peak.val) ρ
      (decode hn start scale Link.discrete) (decode hn start scale Link.reference),
      (∃ (w : ℕ → zeroMean (count y.length)) (m : ℂ), Schedule model.corrected d w ∧
        values reg.width (w 0) m = samples (count y.length) ε (fun x ↦ view.field (u 0) x + μ) ∧
        ∀ n : ℕ,
          errorSq ε (values reg.width (w n) m) (fun x ↦ view.field (u n) x + μ) (ε / 2) ≤
            ((14 + 2 * (∑ j ∈ Finset.range n, |d j|)) * √(ε / √(2 * c)) * e) ^ 2) ∧
      (∃ (w : ℕ → zeroMean (count y.length)) (m : ℂ), Schedule model.raw d w ∧
        values reg.width (w 0) m = samples (count y.length) ε (fun x ↦ view.field (u 0) x + μ) ∧
        ∀ n : ℕ,
          errorSq ε (values reg.width (w n) m) (fun x ↦ view.field (u n) x + μ) (ε / 2) ≤
            (spatial ε c (2 * (count y.length * ε) * (scale * b.peak.val) + ε ^ 2 / (4 * c))
              (∑ j ∈ Finset.range n, |d j|) * e) ^ 2) := by
  intro hn
  obtain ⟨model, lift⟩ := registered_chain valid build run sel reg ha bounds view flux
  obtain ⟨w, m, hw, h₀, bound⟩ := view.midpoint_schedule lift model.cell hu he initial μ
  exact ⟨model, ⟨w, m, hw, h₀, fun n ↦
    (bound n).trans (rate view.elliptic (by positivity) he reg.width small)⟩,
    view.midpoint_schedule lift model.measured hu he initial μ⟩

/-- The same accepted columns give centered bounds at every matching midpoint step. -/
theorem physical_midpoint
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    (ha : 0 < a)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    {J : zeroMean (count y.length) →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean (count y.length)}
    (view : Readout reg.width c J P K) (flux : CellFlux (count y.length) reg.width ρ J K)
    {d : ℝ} {u : ℕ → H} (hu : WeakSteps K d u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ) (small : ε / √(2 * c) ≤ 1) :
    let hn : 3 ≤ y.length := (assembled valid build).length.symm ▸ (assembled valid build).extent
    ∃ model : ChainEvolution (count y.length) reg.width c (scale * b.peak.val) ρ
      (decode hn start scale Link.discrete) (decode hn start scale Link.reference),
      (∃ (w : ℕ → zeroMean (count y.length)) (m : ℂ), Steps model.corrected d w ∧
        values reg.width (w 0) m = samples (count y.length) ε (fun x ↦ view.field (u 0) x + μ) ∧
        ∀ n : ℕ,
          errorSq ε (values reg.width (w n) m) (fun x ↦ view.field (u n) x + μ) (ε / 2) ≤
            ((14 + 2 * (n * |d|)) * √(ε / √(2 * c)) * e) ^ 2) ∧
      (∃ (w : ℕ → zeroMean (count y.length)) (m : ℂ), Steps model.raw d w ∧
        values reg.width (w 0) m = samples (count y.length) ε (fun x ↦ view.field (u 0) x + μ) ∧
        ∀ n : ℕ,
          errorSq ε (values reg.width (w n) m) (fun x ↦ view.field (u n) x + μ) (ε / 2) ≤
            (spatial ε c (2 * (count y.length * ε) * (scale * b.peak.val) + ε ^ 2 / (4 * c))
              (n * |d|) * e) ^ 2) := by
  simpa only [Steps, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    physical_midpoint_schedule valid build run sel reg ha bounds view flux
      (d := fun _ ↦ d) hu he initial μ small

end Mhd.LayerCertificate.Moments
