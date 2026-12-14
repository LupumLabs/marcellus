import Mhd.Replay.NativeCtReplayWork

/-! Correspondence for the extracted native CT tangent and signed work ledger. -/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.NativeCt.native_ct_replay.kernel
open Mhd.HallReplayRows (Row component)
open Mhd.NativeCt (Triple)
open scoped BigOperators

/-- The nine independent measurements satisfy the five signed work relations. -/
structure Balanced (w : WorkLedger) : Prop where
  induction : w.ideal_magnetic_work_numerator.val = w.ideal_edge_work_numerator.val
  exchange : w.ideal_magnetic_work_numerator.val + w.lorentz_work_numerator.val = 0
  resistive : w.resistive_magnetic_work_numerator.val + w.joule_loss_numerator.val = 0
  pressure : w.pressure_force_work_numerator.val = w.pressure_divergence_work_numerator.val
  viscous : w.viscous_force_work_numerator.val + w.viscous_loss_numerator.val = 0
  joule_nonnegative : 0 ≤ w.joule_loss_numerator.val
  viscous_nonnegative : 0 ≤ w.viscous_loss_numerator.val

private theorem ledger_balanced {layout : Layout} (h guide : Triple)
    (u b : NativeCt.Field (Site layout)) (p : Site layout → ℤ) (value : WorkLedger)
    (work : ∀ k, ledgerValues value k =
      ∑ q, workTerms (wraps layout) h u b p (NativeCt.current (wraps layout) h b)
        (NativeCt.motion (wraps layout) h guide u) (NativeCt.motionalRate (wraps layout) h guide u)
        (NativeCt.resistiveRate (wraps layout) h (NativeCt.current (wraps layout) h b))
        (NativeCt.lorentz (wraps layout) h guide (NativeCt.current (wraps layout) h b)) q k) :
    Balanced value := by
  let w := wraps layout
  let j := NativeCt.current w h b
  let m := NativeCt.motion w h guide u
  let i := NativeCt.motionalRate w h guide u
  let r := NativeCt.resistiveRate w h j
  let l := NativeCt.lorentz w h guide j
  have equal k := (work k).trans (sum_workTerms w h u b p j m i r l k)
  have edge : value.ideal_edge_work_numerator.val = NativeCt.pair j m := equal 0
  have ideal : value.ideal_magnetic_work_numerator.val = NativeCt.pair (NativeCt.hodge h b) i :=
    equal 1
  have lorentz : value.lorentz_work_numerator.val = NativeCt.pair u l := equal 2
  have joule : value.joule_loss_numerator.val = NativeCt.pair j (NativeCt.hodge h j) := equal 3
  have resistive : value.resistive_magnetic_work_numerator.val =
      NativeCt.pair (NativeCt.hodge h b) r := equal 4
  have divWork : value.pressure_divergence_work_numerator.val =
      NativeCt.scalarPair p (NativeCt.velocityDivergence w h u) := equal 5
  have forceWork : value.pressure_force_work_numerator.val =
      NativeCt.pair u (NativeCt.pressureForce w h p) := equal 6
  have viscous : value.viscous_loss_numerator.val = NativeCt.viscousLoss w h u := equal 7
  have viscousForce : value.viscous_force_work_numerator.val =
      NativeCt.pair u (NativeCt.viscousForce w h u) := equal 8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ideal, edge]
    exact NativeCt.curl_adjoint w (NativeCt.hodge h b) m
  · rw [ideal, lorentz]
    exact NativeCt.motional_work w h guide u b
  · rw [resistive, joule]
    exact NativeCt.resistive_work w h b
  · rw [forceWork, divWork]
    exact NativeCt.pressure_work w h u p
  · rw [viscousForce, viscous]
    exact NativeCt.viscous_work w h u
  · rw [joule]
    exact NativeCt.joule_nonneg h j
  · rw [viscous]
    exact NativeCt.viscousLoss_nonneg w h u

/-- All five extracted tables have their intended native meaning and word bounds. -/
structure TangentRows (layout : Layout) (h guide : Triple) (u b : NativeCt.Field (Site layout))
    (current motion ideal resistive lorentz : Slice (Row I64)) : Prop where
  currentRows : RowsAt current decode64 (WordBound (2 ^ 33)) (NativeCt.current (wraps layout) h b)
  motionRows : RowsAt motion decode64 (WordBound (2 ^ 40)) (NativeCt.motion (wraps layout) h guide u)
  idealRows : RowsAt ideal decode64 (WordBound (2 ^ 42)) (NativeCt.motionalRate (wraps layout) h guide u)
  resistiveRows : RowsAt resistive decode64 (WordBound (2 ^ 51))
    (NativeCt.resistiveRate (wraps layout) h (NativeCt.current (wraps layout) h b))
  lorentzRows : RowsAt lorentz decode64 (WordBound (2 ^ 58))
    (NativeCt.lorentz (wraps layout) h guide (NativeCt.current (wraps layout) h b))

/-- Each admitted replay computes the native current, magnetic rates and Lorentz
load, and its actual work sums satisfy the signed balance. The mutable arrays
need only the admitted length. -/
theorem replay_spec (layout : Layout) (admitted : Admitted layout)
    (heights : Row U8) (velocity flux : Slice (Row I16)) (pressure : Slice I16)
    (guide : Row I16) (current motion ideal resistive lorentz : Slice (Row I64))
    (uv : velocity.length = layout.sites.val) (fb : flux.length = layout.sites.val)
    (pp : pressure.length = layout.sites.val)
    (cq : current.length = layout.sites.val) (mm : motion.length = layout.sites.val)
    (ci : ideal.length = layout.sites.val) (cr : resistive.length = layout.sites.val)
    (cl : lorentz.length = layout.sites.val) :
    let h := decode8 heights
    let g := decode16 guide
    let u := inputField admitted velocity uv decode16
    let b := inputField admitted flux fb decode16
    let p := inputField admitted pressure pp IScalar.val
    ∃ (work : WorkLedger) (j m rateIdeal rateResistive load : Slice (Row I64)),
      replay layout heights velocity flux pressure guide current motion ideal resistive lorentz =
        ok (work, j, m, rateIdeal, rateResistive, load) ∧
      TangentRows layout h g u b j m rateIdeal rateResistive load ∧
      (∀ k, ledgerValues work k =
        ∑ q, workTerms (wraps layout) h u b p (NativeCt.current (wraps layout) h b)
          (NativeCt.motion (wraps layout) h g u) (NativeCt.motionalRate (wraps layout) h g u)
          (NativeCt.resistiveRate (wraps layout) h (NativeCt.current (wraps layout) h b))
          (NativeCt.lorentz (wraps layout) h g (NativeCt.current (wraps layout) h b)) q k) ∧
      Balanced work := by
  intro h g u b p
  have hu := input_rows admitted velocity uv decode16 (fun _ ↦ True) (fun _ ↦ trivial)
  have hb := input_rows admitted flux fb decode16 (fun _ ↦ True) (fun _ ↦ trivial)
  have hp := input_rows admitted pressure pp IScalar.val (fun _ ↦ True) (fun _ ↦ trivial)
  obtain ⟨w, weightRun, ws⟩ := weights_spec heights guide
  obtain ⟨j, currentRun, hj⟩ := fill_spec admitted .Current w velocity flux motion current cq
    (fun q i id ↦ by
      obtain ⟨minus, plus, run, back, _⟩ := site_neighbors_spec admitted q i id
      simpa only [compute_row, run, bind_tc_ok, uncurry_apply_pair] using
        current_row_spec hb w ws id minus back)
  obtain ⟨m, motionRun, hm⟩ := fill_spec admitted .MotionalVoltage w velocity flux j motion mm
    (fun q i id ↦ by
      obtain ⟨minus, plus, run, back, _⟩ := site_neighbors_spec admitted q i id
      simpa only [compute_row, run, bind_tc_ok, uncurry_apply_pair] using
        motion_row_spec hu w ws id minus back)
  obtain ⟨rateIdeal, idealRun, hi⟩ := fill_spec admitted .IdealRate w velocity flux m ideal ci
    (fun q i id ↦ by
      obtain ⟨minus, plus, run, _, ahead⟩ := site_neighbors_spec admitted q i id
      simpa only [compute_row, run, bind_tc_ok, uncurry_apply_pair] using
        ideal_row_spec hm id plus ahead)
  obtain ⟨rateResistive, resistiveRun, hr⟩ := fill_spec admitted .ResistiveRate w velocity flux j
    resistive cr (fun q i id ↦ by
      obtain ⟨minus, plus, run, _, ahead⟩ := site_neighbors_spec admitted q i id
      simpa only [compute_row, run, bind_tc_ok, uncurry_apply_pair] using
        resistive_row_spec hj w ws id plus ahead)
  obtain ⟨load, lorentzRun, hl⟩ := fill_spec admitted .Lorentz w velocity flux j lorentz cl
    (fun q i id ↦ by
      obtain ⟨minus, plus, run, _, ahead⟩ := site_neighbors_spec admitted q i id
      simpa only [compute_row, run, bind_tc_ok, uncurry_apply_pair] using
        lorentz_row_spec hj w ws id plus ahead)
  obtain ⟨work, workRun, value⟩ := diagnostics_spec admitted w velocity flux pressure j m rateIdeal
    rateResistive load _ (work_row_spec admitted ws hu hb hp hj hm hi hr hl)
  refine ⟨work, j, m, rateIdeal, rateResistive, load, ?_, ⟨hj, hm, hi, hr, hl⟩, value,
    ledger_balanced h g u b p work value⟩
  simp only [replay, weightRun, currentRun, motionRun, idealRun, resistiveRun, lorentzRun, workRun, bind_tc_ok]

/-- info: 'Mhd.NativeCtReplay.replay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_spec

end Mhd.NativeCtReplay
