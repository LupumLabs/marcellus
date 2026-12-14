import Mhd.Bridges.HallLayer.ResistanceScan
import Mhd.Hall.Layer.Resistance

/-! From the exact Rust comparison to inverse pairings on the native centered stencil. -/

namespace Mhd.LayerCertificate.Resistance

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallResistance
open Mhd.HallLayer Mhd.HallLayer.Chain

variable {x : Slice Link}

/-- The returned variant determines both the topology and the anchors. -/
def Report (x : Slice Link) (out : Chains) : Prop :=
  ∃ hn : 3 ≤ x.length, match out with
    | .Odd b => x.length % 2 = 1 ∧ Measured hn 0 (count x.length) b.total b.peak
    | .Even b c => x.length % 2 = 0 ∧ Measured hn 0 (count x.length) b.total b.peak ∧
        Measured hn 1 (count x.length) c.total c.peak

theorem compare_spec (x : Slice Link) :
    ∃ out, Mhd.Generated.HallResistance.compare x = ok out ∧
      match out with
      | .Err e => Invalid x e
      | .Ok b => Report x b := by
  simp only [Mhd.Generated.HallResistance.compare, UScalar.lt_equiv, Slice.len_val,
    show (3#usize).val = 3 by rfl]
  split
  · exact ⟨_, rfl, by assumption⟩
  have hn : 3 ≤ x.length := by omega
  obtain ⟨r, hr, vr⟩ := spec_imp_exists (Usize.rem_spec x.len (y := 2#usize) (by decide))
  change r.val = x.length % 2 at vr
  simp only [hr, bind_tc_ok, UScalar.eq_equiv, vr, show (1#usize).val = 1 by rfl]
  split
  · rename_i hodd
    obtain ⟨s, hs, vs⟩ := spec_imp_exists
      (scan_spec hn 0 0#usize x.len rfl (by omega) (by simp [count, hodd]))
    simp only [hs, bind_tc_ok]
    cases s with
    | Err e => exact ⟨.Err e, rfl, vs⟩
    | Ok b => exact ⟨.Ok (.Odd b), rfl, hn, hodd, vs⟩
  have he : x.length % 2 = 0 := by omega
  obtain ⟨m, hm, vm⟩ := spec_imp_exists (Usize.div_spec x.len (y := 2#usize) (by decide))
  change m.val = x.length / 2 at vm
  have mc : m.val = count x.length := by simp [count, he, vm]
  obtain ⟨s, hs, vs⟩ := spec_imp_exists (scan_spec hn 0 0#usize m rfl (by omega) mc)
  simp only [hm, hs, bind_tc_ok]
  cases s with
  | Err e => exact ⟨.Err e, rfl, vs⟩
  | Ok b =>
    obtain ⟨t, ht, vt⟩ := spec_imp_exists (scan_spec hn 1 1#usize m rfl (by omega) mc)
    cases t with
    | Err e => exact ⟨.Err e, by rw [ht]; rfl, vt⟩
    | Ok c => exact ⟨.Ok (.Even b c), by rw [ht]; rfl,
        hn, he, vs, vt⟩

def selected (out : Chains) (start : ℕ) (b : Discrepancy) : Prop :=
  match out with
  | .Odd a => start = 0 ∧ b = a
  | .Even a c => (start = 0 ∧ b = a) ∨ (start = 1 ∧ b = c)

variable {out : Chains} {start : ℕ} {b : Discrepancy}

theorem measured_of_compare (run : Mhd.Generated.HallResistance.compare x = ok (.Ok out))
    (sel : selected out start b) :
    ∃ hn : 3 ≤ x.length, Measured hn start (count x.length) b.total b.peak := by
  obtain ⟨o, ho, vo⟩ := compare_spec x
  rw [run] at ho
  cases ho
  obtain ⟨hn, v⟩ : Report x out := vo
  refine ⟨hn, ?_⟩
  cases out with
  | Odd a =>
    obtain ⟨rfl, rfl⟩ := sel
    exact v.2
  | Even a c =>
    rcases sel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact v.2.1
    · exact v.2.2

open Mhd.HallLayer.Resistance Finset

noncomputable section

/-- Decode integrated resistance in the common physical unit. -/
def decode (hn : 3 ≤ x.length) (start : ℕ) (scale : ℝ) (read : Link → U32) (i : ℕ) : ℝ :=
  scale * (read (edge hn start i)).val

theorem drift_real (hn : 3 ≤ x.length) (scale : ℝ) (j : ℕ) :
    ∑ i ∈ range j, (decode hn start scale Link.discrete i -
      decode hn start scale Link.reference i) = scale * drift hn start j := by
  simp [drift, difference, decode, mul_sum, mul_sub]

/-- The total mismatch and both flux variations are charged in the input unit. -/
theorem inverse_pairing (run : Mhd.Generated.HallResistance.compare x = ok (.Ok out))
    (sel : selected out start b) (hn : 3 ≤ x.length) {scale : ℝ} (hs : 0 < scale)
    {f g u v q p : ℕ → ℝ}
    (hu : Solution (count x.length) (decode hn start scale Link.discrete) f u q)
    (hv : Solution (count x.length) (decode hn start scale Link.reference) g v p) :
    |∑ i ∈ range (count x.length), (u i * g i - f i * v i)| ≤
      scale * (|(b.total.val : ℝ)| + 2 * b.peak.val) *
        (∑ i ∈ range (count x.length), |f i|) * (∑ i ∈ range (count x.length), |g i|) := by
  obtain ⟨_, m⟩ := measured_of_compare run sel
  have hr (i : ℕ) (hi : i < count x.length) : 0 < decode hn start scale Link.discrete i :=
    mul_pos hs (by exact_mod_cast (m.valid i hi).1)
  have ht (i : ℕ) (hi : i < count x.length) : 0 < decode hn start scale Link.reference i :=
    mul_pos hs (by exact_mod_cast (m.valid i hi).2)
  have hd (j : ℕ) (hj : j ≤ count x.length) :
      |∑ i ∈ range j, (decode hn start scale Link.discrete i -
        decode hn start scale Link.reference i)| ≤ scale * b.peak.val := by
    rw [drift_real, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast m.bound j hj) hs.le
  refine (inverse_bilinear_le_with_total hr ht hd hu hv).trans_eq ?_
  rw [drift_real, abs_mul, abs_of_pos hs, ← m.sum]
  ring

/-- The coefficient in the unscaled bend is conductance, k divided by link length. -/
def conductance (x : Slice Link) (scale : ℝ) (read : Link → U32) (j : Fin x.length) : ℝ :=
  (scale * (read (atSite x j)).val)⁻¹

theorem native_solution (hn : 3 ≤ x.length) {scale : ℝ} (hs : 0 < scale)
    (read : Link → U32) (hr : ∀ i < count x.length, 0 < (read (edge hn start i)).val)
    (u : Fin x.length → ℝ) :
    Solution (count x.length) (decode hn start scale read)
      (fun i ↦ -pull hn start (bend (conductance x scale read) u) i)
      (pull hn start u) (incoming hn start (conductance x scale read) u) := by
  refine ⟨pull_close .., incoming_close .., fun i _ ↦ balance .., ?_⟩
  intro i hi
  have h : 0 < decode hn start scale read i := mul_pos hs (by exact_mod_cast hr i hi)
  have hk : conductance x scale read (link hn start i) ≠ 0 := inv_ne_zero h.ne'
  rw [drop hn start _ _ i hk, resistance, conductance, inv_inv]
  rfl

/-- The integrated node load for a potential on the original periodic line. -/
def load (hn : 3 ≤ x.length) (start : ℕ) (scale : ℝ) (read : Link → U32)
    (u : Fin x.length → ℝ) (i : ℕ) : ℝ :=
  -pull hn start (bend (conductance x scale read) u) i

/-- No extra flux or positivity witnesses are needed for the two decoded stencils. -/
theorem native_pairing (run : Mhd.Generated.HallResistance.compare x = ok (.Ok out))
    (sel : selected out start b) (hn : 3 ≤ x.length) {scale : ℝ} (hs : 0 < scale)
    (u v : Fin x.length → ℝ) :
    let f := load hn start scale Link.discrete u
    let g := load hn start scale Link.reference v
    let N := count x.length
    |∑ i ∈ range N, (pull hn start u i * g i - f i * pull hn start v i)| ≤
      scale * (|(b.total.val : ℝ)| + 2 * b.peak.val) *
        (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  obtain ⟨_, m⟩ := measured_of_compare run sel
  exact inverse_pairing run sel hn hs
    (native_solution hn hs Link.discrete (fun i hi ↦ (m.valid i hi).1) u)
    (native_solution hn hs Link.reference (fun i hi ↦ (m.valid i hi).2) v)

end

end Mhd.LayerCertificate.Resistance
