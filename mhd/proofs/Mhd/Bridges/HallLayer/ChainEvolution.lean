import Mhd.Bridges.HallLayer.ScanComparison
import Mhd.Bridges.HallLayer.ChainOperators
import Mhd.Bridges.HallLayer.MassFrame
import Mhd.Hall.Layer.CutoffRate
import Mhd.Hall.Layer.Propagator

/-! A single affine reference and two graph evolutions on the measured mean-zero chain. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain
open Mhd.LayerCertificate.Resistance Mhd.HallLayer.SpectralCut Mhd.HallLayer.Propagation

/-- S and R are the decoded corrected and raw resistances. P is in physical units. -/
structure ChainEvolution (N : ℕ) {ε : ℝ} (width : 0 < ε) (c P : ℝ)
    (ρ : ℕ → ℝ → ℝ) (S R : ℕ → ℝ) where
  ideal : zeroMean N →ₗ[ℂ] zeroMean N
  corrected : zeroMean N →ₗ[ℂ] zeroMean N
  raw : zeroMean N →ₗ[ℂ] zeroMean N
  cell : Comparison (E := ↥(zeroMean N)) ideal corrected (ε ^ 2 / (4 * c))
  scan : Comparison (E := ↥(zeroMean N)) corrected raw (2 * (N * ε) * P)
  ideal_eq : inverse cell.reference = (massFrame N width).affineInverse S ρ
  corrected_eq : inverse cell.target = (massFrame N width).graphInverse S
  raw_eq : inverse scan.target = (massFrame N width).graphInverse R

variable {x : Slice HatMoments} {buf y : Slice Link} {start : ℕ}
  {ε scale a c : ℝ} {ρ : ℕ → ℝ → ℝ} {report : Chains} {b : Discrepancy}

/-- No spectral data, inverse norm or graph solutions are inputs to this construction. -/
theorem chain_evolution
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    (ha : 0 < a) (hc : 0 < c)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, a ≤ ρ i s ∧ ρ i s ≤ 1 / c) :
    let hn : 3 ≤ y.length := (assembled valid build).length.symm ▸ (assembled valid build).extent
    Nonempty (ChainEvolution (count y.length) reg.width c (scale * b.peak.val) ρ
      (decode hn start scale Link.discrete) (decode hn start scale Link.reference)) := by
  intro hn
  let frame := massFrame (count y.length) reg.width
  have lower := fun i hi s hs ↦ (bounds i hi s hs).1
  have band := fun i hi s hs ↦ And.intro (ha.le.trans (lower i hi s hs)) (bounds i hi s hs).2
  obtain ⟨S, R, scan, kS, iS, iR⟩ := scan_comparison run sel hn reg.unit reg.width frame
  have built := assembled valid build
  obtain ⟨_, m⟩ := measured_of_compare run sel
  have hd (i : ℕ) (hi : i < count y.length) : 0 < decode hn start scale Link.discrete i :=
    mul_pos reg.unit (by exact_mod_cast (m.valid i hi).1)
  obtain ⟨hi, ki⟩ := frame.affine_positive built reg hd ha lower
  obtain ⟨I, hI, kI, iI⟩ := generator hi ki
  have hε := reg.width
  have drift : (count y.length * ε) * (scale * (|(b.total.val : ℝ)| + 2 * b.peak.val)) =
      2 * (count y.length * ε) * (scale * b.peak.val) := by
    rw [(corrected_report built run sel).1, Int.cast_zero, abs_zero]
    ring
  refine ⟨I, S, R, Comparison.of_quadratic hI scan.reference (kI.trans kS.symm)
    (by positivity) ?_, drift ▸ scan, iI, iS, iR⟩
  rw [iS, iI]
  exact frame.corrected_energy built reg hc band _

namespace ChainEvolution

variable {N : ℕ} {width : 0 < ε} {P : ℝ} {S R : ℕ → ℝ}
  (model : ChainEvolution N width c P ρ S R)

theorem measured : Comparison (E := ↥(zeroMean N)) model.ideal model.raw
    (2 * (N * ε) * P + ε ^ 2 / (4 * c)) := by
  rw [add_comm]
  exact model.cell.trans model.scan

/-- Both comparisons charge only the initial affine energy. -/
def referenceEnergy (z : zeroMean N) : ℝ :=
  Mhd.HallLayer.SpectralCut.energy (E := ↥(zeroMean N)) model.ideal z

/-- Compare both columns at the same physical time from the same data. -/
theorem flow (z : zeroMean N) (g : ℝ) :
    ∃ u v w : ℝ → zeroMean N,
      Flow model.ideal g u ∧ Flow model.corrected g v ∧ Flow model.raw g w ∧
      u 0 = z ∧ v 0 = z ∧ w 0 = z ∧ ∀ t : ℝ, 0 ≤ t →
      ‖u t - v t‖ ≤ envelope (ε ^ 2 / (4 * c)) (t * |g|) * √(model.referenceEnergy z) ∧
      ‖u t - w t‖ ≤ envelope (2 * (N * ε) * P + ε ^ 2 / (4 * c)) (t * |g|) *
        √(model.referenceEnergy z) := by
  obtain ⟨u, hu, eu⟩ := exists_flow model.cell.reference.isSymmetric g z
  obtain ⟨v, hv, ev⟩ := exists_flow model.cell.target.isSymmetric g z
  obtain ⟨w, hw, ew⟩ := exists_flow model.measured.target.isSymmetric g z
  refine ⟨u, v, w, hu, hv, hw, eu, ev, ew, fun t ht ↦ ?_⟩
  rw [← eu]
  exact ⟨model.cell.flow_le hu hv (ev.trans eu.symm) ht,
    model.measured.flow_le hu hw (ew.trans eu.symm) ht⟩

/-- The same two budgets hold for every step count at signed step d = h g. -/
theorem midpoint (z : zeroMean N) (d : ℝ) :
    ∃ u v w : ℕ → zeroMean N,
      Steps model.ideal d u ∧ Steps model.corrected d v ∧ Steps model.raw d w ∧
      u 0 = z ∧ v 0 = z ∧ w 0 = z ∧ ∀ m : ℕ,
      ‖u m - v m‖ ≤ envelope (ε ^ 2 / (4 * c)) (m * |d|) * √(model.referenceEnergy z) ∧
      ‖u m - w m‖ ≤ envelope (2 * (N * ε) * P + ε ^ 2 / (4 * c)) (m * |d|) *
        √(model.referenceEnergy z) := by
  obtain ⟨u, hu, eu⟩ := exists_steps model.cell.reference.isSymmetric d z
  obtain ⟨v, hv, ev⟩ := exists_steps model.cell.target.isSymmetric d z
  obtain ⟨w, hw, ew⟩ := exists_steps model.measured.target.isSymmetric d z
  refine ⟨u, v, w, hu, hv, hw, eu, ev, ew, fun m ↦ ?_⟩
  rw [← eu]
  exact ⟨model.cell.midpoint_le hu hv (ev.trans eu.symm) m,
    model.measured.midpoint_le hu hw (ew.trans eu.symm) m⟩

end ChainEvolution

end Mhd.LayerCertificate.Moments
