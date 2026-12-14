import Mhd.Bridges.HallLayer.MomentChain

/-! Keep the change of static links separate from the affine flux integration defect. -/

namespace Mhd.LayerCertificate.Moments

open Aeneas Aeneas.Std Result Finset MeasureTheory
open Mhd.Generated.HallResistance Mhd.HallLayer.Chain
open Mhd.LayerCertificate.Resistance Mhd.HallLayer.DualFlux
open Mhd.HallLayer.Resistance (Solution)

variable {x : Slice HatMoments} {buf y : Slice Link} {start : ℕ}
  {ε scale : ℝ} {ρ : ℕ → ℝ → ℝ} {f g u v w q p t : ℕ → ℝ}

/-- Physical registration is an input. The final left hat wraps to the initial center. -/
structure Registered (hx : 3 ≤ x.length) (start : ℕ) (scale ε : ℝ) (ρ : ℕ → ℝ → ℝ) : Prop where
  unit : 0 < scale
  width : 0 < ε
  integrable : ∀ i < count x.length, IntervalIntegrable (ρ i) volume 0 1
  left_hat : ∀ i ≤ count x.length, left ε ρ i = scale * (sample hx start i).left.val
  right_hat : ∀ i < count x.length, right ε ρ i = scale * (sample hx start i).right.val

variable {hx : 3 ≤ x.length} {hn : 3 ≤ y.length}

theorem Registered.close (reg : Registered hx start scale ε ρ) :
    left ε ρ (count x.length) = left ε ρ 0 := by
  have eq : link hx start (count x.length) = link hx start 0 := by
    simpa using link_period hx start 0
  rw [reg.left_hat _ le_rfl, reg.left_hat _ (Nat.zero_le _), sample, eq]
  rfl

theorem Assembled.decode_eq (a : Assembled x y) (reg : Registered a.extent start scale ε ρ)
    (hn : 3 ≤ y.length) (i : ℕ) (hi : i < count y.length) :
    decode hn start scale Link.discrete i = corrected (left ε ρ) (right ε ρ) i ∧
    decode hn start scale Link.reference i = ε * ∫ s in (0 : ℝ)..1, ρ i s := by
  rw [a.length] at hi
  have row := a.edge_eq hn start i
  have raw : left ε ρ i + right ε ρ i = ε * ∫ s in (0 : ℝ)..1, ρ i s := by
    have hr := reg.integrable i hi
    have l : IntervalIntegrable (fun s ↦ ρ i s * (1 - s)) volume 0 1 :=
      hr.mul_continuousOn (by fun_prop)
    have r : IntervalIntegrable (fun s ↦ ρ i s * s) volume 0 1 :=
      hr.mul_continuousOn continuousOn_id
    rw [left, right, ← mul_add, ← intervalIntegral.integral_add l r]
    simp only [← mul_add, sub_add_cancel, mul_one]
  simp only [decode, row.1, row.2, Nat.cast_add, mul_add, corrected, ← raw,
    reg.left_hat i hi.le, reg.left_hat (i + 1) hi, reg.right_hat i hi, and_self]

private theorem physical_solution (a : Assembled x y)
    (reg : Registered a.extent start scale ε ρ)
    (hu : Solution (count y.length) (decode hn start scale Link.discrete) f u q) :
    Solution (count y.length) (corrected (left ε ρ) (right ε ρ)) f u q := by
  refine ⟨hu.periodic, hu.flux_periodic, hu.divergence, fun i hi ↦ ?_⟩
  rw [← (a.decode_eq reg hn i hi).1, hu.gradient i hi]

/-- The extracted corrected column yields the affine pairing plus the exact load defect. -/
theorem corrected_pairing (a : Assembled x y) (reg : Registered a.extent start scale ε ρ)
    (hu : Solution (count y.length) (decode hn start scale Link.discrete) f u q)
    (hv : Solution (count y.length) (decode hn start scale Link.discrete) g v p) :
    (∑ i ∈ range (count y.length), u i * g i) - pairing (count y.length) ε ρ q p =
      ∑ i ∈ range (count y.length), gamma ε ρ i * f i * g i := by
  exact inverse_bilinear_eq (a.length.symm ▸ reg.integrable) (a.length.symm ▸ reg.close)
    (physical_solution a reg hu) (physical_solution a reg hv)

/-- A raw inverse comparison using only the measured peak and the affine defect.
The raw potential w is tested against the first integrated load. -/
theorem raw_pairing {report : Chains} {b : Discrepancy}
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ)
    (hu : Solution (count y.length) (decode hn start scale Link.discrete) f u q)
    (hv : Solution (count y.length) (decode hn start scale Link.discrete) g v p)
    (hw : Solution (count y.length) (decode hn start scale Link.reference) g w t) :
    let N := count y.length
    |(∑ i ∈ range N, f i * w i) - pairing N ε ρ q p -
      ∑ i ∈ range N, gamma ε ρ i * f i * g i| ≤
      scale * (2 * b.peak.val) * (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  have a := assembled valid build
  have gap := inverse_pairing run sel hn reg.unit hu hw
  rw [(corrected_report a run sel).1, Int.cast_zero, abs_zero, zero_add, sum_sub_distrib] at gap
  dsimp only
  rw [← corrected_pairing a reg hu hv, sub_sub_sub_cancel_right, abs_sub_comm]
  exact gap

/-- For one load the affine defect is one-sided and needs no second moment measurement. -/
theorem raw_quadratic_bounds {report : Chains} {b : Discrepancy} {c : ℝ}
    (valid : ∀ j, Valid (x.val.get j)) (build : corrected_links x buf = ok (.Ok (), y))
    (run : Mhd.Generated.HallResistance.compare y = ok (.Ok report)) (sel : selected report start b)
    (reg : Registered (assembled valid build).extent start scale ε ρ) (hc : 0 < c)
    (bounds : ∀ i < count y.length, ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ i s ∧ ρ i s ≤ 1 / c)
    (hu : Solution (count y.length) (decode hn start scale Link.discrete) f u q)
    (hw : Solution (count y.length) (decode hn start scale Link.reference) f w t) :
    let N := count y.length
    let cost := scale * (2 * b.peak.val) * (∑ i ∈ range N, |f i|) ^ 2
    let gap := (∑ i ∈ range N, f i * w i) - pairing N ε ρ q q
    (-cost) ≤ gap ∧ gap ≤ cost + ε / (4 * c) * ∑ i ∈ range N, f i ^ 2 := by
  have h := raw_pairing valid build run sel reg hu hu hw
  dsimp only at h ⊢
  rw [abs_le, mul_assoc (scale * _), ← sq] at h
  have size := (assembled valid build).length
  have hγ (i : ℕ) (hi : i ∈ range (count y.length)) :=
    gamma_bounds reg.width.le hc (reg.integrable i (by rw [← size]; exact mem_range.mp hi))
      (bounds i (mem_range.mp hi))
  constructor
  · refine le_trans h.1 (sub_le_self _ (sum_nonneg fun i hi ↦ ?_))
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hγ i hi).1 (sq_nonneg _)
  · refine (sub_le_iff_le_add.mp h.2).trans (add_le_add le_rfl ?_)
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hγ i hi).2 (sq_nonneg _)

end Mhd.LayerCertificate.Moments
