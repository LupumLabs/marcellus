import Mhd.Bridges.HallLayer.GraphStencil
import Mhd.Bridges.HallLayer.PhysicalEvolution

/-! Centered field estimates for computed trajectories and arbitrary terminal observations. -/

namespace Mhd.LayerCertificate.Moments

open Mhd.HallLayer Mhd.HallLayer.Cell Mhd.HallLayer.CellLift Mhd.HallLayer.Propagation
open Mhd.HallLayer.SpectralCut (Comparison)
open CellFilter (HasEnergy)
open Finset Inexact

variable {N : ℕ} {ε c e η : ℝ} {width : 0 < ε}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : zeroMean N →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean N} {K : H →L[ℂ] H}
  {B A : zeroMean N →ₗ[ℂ] zeroMean N} {d : ℕ → ℝ} {u : ℕ → H}

private theorem observe {f : ℝ → ℂ} {x y : Fin N → ℂ} {a b : ℝ}
    (hε : 0 < ε) (hf : Continuous f) (ha : 0 ≤ a)
    (est : errorSq ε x f (ε / 2) ≤ a ^ 2) (gap : mass ε (y - x) ≤ b) :
    errorSq ε y f (ε / 2) ≤ (a + b) ^ 2 := by
  have hb := (mass_nonneg _ _).trans gap
  have diff := pow_le_pow_left₀ (mass_nonneg _ _) gap 2
  rw [mass_sq hε] at diff
  simpa only [errorSq, sub_zero] using
    change_data (f := fun t ↦ f (t - ε / 2)) (a := x) (b := y)
      hε (by fun_prop) ha hb (by simpa only [errorSq, sub_zero] using est) diff

/-- Local defect from two raw density arrays in circuit order. -/
noncomputable def Inexact.localDefect (ε : ℝ) (r : ℕ → ℝ) (d : ℝ) (a b : Fin N → ℂ) : ℝ :=
  let mid (i : Fin N) := (b i + a i) / 2
  let flux (i : Fin N) := (mid (finRotate N i) - mid i) / r i.val
  mass ε (fun i ↦ b i - a i -
    (Complex.I * (d : ℂ)) * ((flux ((finRotate N).symm i) - flux i) / ε))

private theorem rotate_val (i : Fin N) : (finRotate N i).val = (i.val + 1) % N := by
  letI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  rw [finRotate_apply, Fin.add_def, Fin.val_one']
  simpa only [Nat.mod_eq_of_lt i.isLt] using (Nat.add_mod i.val 1 N).symm

namespace Readout

variable (a : Readout width c J P K)
  (lift : Compression (E := ↥(zeroMean N)) J P K.toLinearMap B (ε / √(2 * c)))
  (graph : Comparison (E := ↥(zeroMean N)) B A η)

include lift graph

/-- The local solve starts at (x j, p j) and ends at (z (j+1), q (j+1)).
No compatibility, energy bound or mean constraint is imposed on these data. -/
theorem inexact_restart (hu : WeakSchedule K d u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ)
    (z x : ℕ → zeroMean N) (q p : ℕ → ℂ) (n : ℕ) (obs : Fin N → ℂ) :
    errorSq ε obs (fun t ↦ a.field (u n) t + μ) (ε / 2) ≤
      (spatial ε c η (∑ j ∈ range n, |d j|) * e +
        Inexact.mass ε (values width (z 0) (q 0) - samples N ε (fun t ↦ a.field (u 0) t + μ)) +
        (∑ j ∈ range n, (Inexact.mass ε (values width (x j) (p j) - values width (z j) (q j)) +
          defect width A (d j) (x j) (z (j + 1)) (p j) (q (j + 1)))) +
        Inexact.mass ε (obs - values width (z n) (q n))) ^ 2 := by
  obtain ⟨w, m, hw, init, exact_bound⟩ := a.midpoint_schedule lift graph hu he initial μ
  have gap := prefix_le width graph.target.isSymmetric hw m z x q p n
  rw [init] at gap
  have energy := hu.hasEnergy a.positive a.injective he initial n
  have cont := (a.regular _ _ he energy).1.continuous
  have hc := a.elliptic
  rw [add_assoc _ _ (∑ _ ∈ _, _), add_assoc]
  exact observe width (cont.add continuous_const) (by unfold spatial; dsimp; positivity)
    (exact_bound n) ((mass_triangle width _ _ _).trans (add_le_add gap le_rfl))

/-- Contiguous trajectories pay only the initial, per-step and final discrepancies. -/
theorem inexact (hu : WeakSchedule K d u)
    (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ)
    (z : ℕ → zeroMean N) (q : ℕ → ℂ) (n : ℕ) (obs : Fin N → ℂ) :
    errorSq ε obs (fun t ↦ a.field (u n) t + μ) (ε / 2) ≤
      (spatial ε c η (∑ j ∈ range n, |d j|) * e +
        Inexact.mass ε (values width (z 0) (q 0) - samples N ε (fun t ↦ a.field (u 0) t + μ)) +
        (∑ j ∈ range n, defect width A (d j) (z j) (z (j + 1)) (q j) (q (j + 1))) +
        Inexact.mass ε (obs - values width (z n) (q n))) ^ 2 := by
  simpa only [sub_self, mass_zero, zero_add] using
    a.inexact_restart lift graph hu he initial μ z z q q n obs

/-- Split the observed arrays internally. No mean or graph solution is supplied. -/
theorem inexact_arrays {r : ℕ → ℝ} (inv : SpectralCut.inverse graph.target =
    (massFrame N width).graphInverse r) (hr : ∀ i < N, 0 < r i)
    (hu : WeakSchedule K d u) (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ)
    (w : ℕ → Fin N → ℂ) (n : ℕ) (obs : Fin N → ℂ) :
    errorSq ε obs (fun t ↦ a.field (u n) t + μ) (ε / 2) ≤
      (spatial ε c η (∑ j ∈ range n, |d j|) * e +
        Inexact.mass ε (w 0 - samples N ε (fun t ↦ a.field (u 0) t + μ)) +
        (∑ j ∈ range n, localDefect ε r (d j) (w j) (w (j + 1))) +
        Inexact.mass ε (obs - w n)) ^ 2 := by
  choose z q hz using fun j ↦ split_samples width (w j)
  have left (i : Fin N) : i.val = (((finRotate N).symm i).val + 1) % N := by
    rw [← rotate_val, Equiv.apply_symm_apply]
  have eq (j : ℕ) : defect width A (d j) (z j) (z (j + 1)) (q j) (q (j + 1)) =
      localDefect ε r (d j) (w j) (w (j + 1)) := by
    rw [stencil_defect width graph.target inv hr _ _ _ _ _ _ _ left rotate_val]
    simp only [hz, localDefect, Equiv.apply_symm_apply]
  simpa only [eq, hz] using a.inexact lift graph hu he initial μ z q n obs

end Readout

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain Mhd.LayerCertificate.Resistance

variable {x : Slice HatMoments} {buf y : Slice Link} {start : ℕ}
  {scale a : ℝ} {ρ : ℕ → ℝ → ℝ} {report : Chains} {b : Discrepancy}

/-- One accepted registration supplies both operators. Each column is tested
against its own residual, with no small-step or small-mesh assumption. -/
theorem physical_inexact
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    (ha : 0 < a)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    {J : zeroMean (count y.length) →ₗᵢ[ℂ] H} {P : H →ₗ[ℂ] zeroMean (count y.length)}
    (view : Readout reg.width c J P K) (flux : CellFlux (count y.length) reg.width ρ J K)
    (hu : WeakSchedule K d u) (he : 0 ≤ e) (initial : HasEnergy K (u 0) e) (μ : ℂ) :
    let hn : 3 ≤ y.length := (assembled valid build).length.symm ▸ (assembled valid build).extent
    let bound := fun (r : ℕ → ℝ) (η : ℝ) ↦
      ∀ (w : ℕ → Fin (count y.length) → ℂ) (n : ℕ) (obs : Fin (count y.length) → ℂ),
        errorSq ε obs (fun t ↦ view.field (u n) t + μ) (ε / 2) ≤
          (spatial ε c η (∑ j ∈ range n, |d j|) * e +
            mass ε (w 0 - samples (count y.length) ε (fun t ↦ view.field (u 0) t + μ)) +
            (∑ j ∈ range n, localDefect ε r (d j) (w j) (w (j + 1))) +
            mass ε (obs - w n)) ^ 2
    bound (decode hn start scale Link.discrete) (ε ^ 2 / (4 * c)) ∧
      bound (decode hn start scale Link.reference)
        (2 * (count y.length * ε) * (scale * b.peak.val) + ε ^ 2 / (4 * c)) := by
  intro hn bound
  obtain ⟨model, lift⟩ := registered_chain valid build run sel reg ha bounds view flux
  obtain ⟨_, m⟩ := measured_of_compare run sel
  refine ⟨view.inexact_arrays lift model.cell model.corrected_eq ?_ hu he initial μ,
    view.inexact_arrays lift model.measured model.raw_eq ?_ hu he initial μ⟩
  · exact fun i hi ↦ mul_pos reg.unit (by exact_mod_cast (m.valid i hi).1)
  · exact fun i hi ↦ mul_pos reg.unit (by exact_mod_cast (m.valid i hi).2)

end Mhd.LayerCertificate.Moments
