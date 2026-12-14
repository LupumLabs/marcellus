import Mhd.Replay.NativeCtReplayMechanical
import Mhd.Replay.NativeCtReplayScan
import Mhd.Replay.NativeCtReplayStencil

/-!
# Signed work at one staggered-grid anchor

The nine ledger entries come from the separately evaluated edge, face, and cell arrays.
The bounds below apply to each local contribution before the extracted reduction.
-/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.NativeCt.native_ct_replay.kernel
open Mhd.HallReplayRows (Row)
open Mhd.HallAdjoint.Periodic (Wraps)
open Mhd.NativeCt (Triple)

/-- Work at an anchor in the order used by the generated ledger. -/
def workTerms {S : Type*} (w : Wraps S) (h : Triple) (u b : NativeCt.Field S) (p : S → ℤ)
    (j m ideal resistive lorentz : NativeCt.Field S) (q : S) : WorkVector :=
  ![NativeCt.dot (j q) (m q), NativeCt.dot (NativeCt.hodge h b q) (ideal q),
    NativeCt.dot (u q) (lorentz q), NativeCt.dot (j q) (NativeCt.hodge h j q),
    NativeCt.dot (NativeCt.hodge h b q) (resistive q), p q * NativeCt.velocityDivergence w h u q,
    NativeCt.dot (u q) (NativeCt.pressureForce w h p q), NativeCt.viscousLossAt w h u q,
    NativeCt.dot (u q) (NativeCt.viscousForce w h u q)]

/-- Summation over Cartesian anchors gives the same pairings as the universal work laws. -/
theorem sum_workTerms {S : Type*} [Fintype S] (w : Wraps S) (h : Triple) (u b : NativeCt.Field S)
    (p : S → ℤ) (j m ideal resistive lorentz : NativeCt.Field S) (k : Fin 9) :
    (∑ q, workTerms w h u b p j m ideal resistive lorentz q k) =
      ![NativeCt.pair j m, NativeCt.pair (NativeCt.hodge h b) ideal, NativeCt.pair u lorentz,
        NativeCt.pair j (NativeCt.hodge h j), NativeCt.pair (NativeCt.hodge h b) resistive,
        NativeCt.scalarPair p (NativeCt.velocityDivergence w h u), NativeCt.pair u (NativeCt.pressureForce w h p),
        NativeCt.viscousLoss w h u, NativeCt.pair u (NativeCt.viscousForce w h u)] k := by
  fin_cases k <;> first | rfl | exact NativeCt.sum_viscousLossAt w h u

private theorem pressure_product (p : I16) (d : I64) (hd : |d.val| ≤ 2 ^ 34) :
    ∃ term : I128, IScalar.cast .I128 p * IScalar.cast .I128 d = ok term ∧
      term.val = p.val * d.val ∧ |term.val| ≤ 2 ^ 49 := by
  have wp : (IScalar.cast .I128 p).val = p.val := IScalar.val_mod_pow_greater_numBits .I128 p (by decide)
  have bound := product_bound (HallReplayArithmetic.input_bound p) hd
  have range := i128_fits (bound.trans (by norm_num))
  rw [← wp, ← widen128 d] at range
  obtain ⟨term, run, value⟩ := spec_imp_exists (I128.mul_spec range.1 range.2)
  rw [wp, widen128] at value
  exact ⟨term, run, value, by rw [value]; exact bound⟩

theorem work_row_spec {layout : Layout} {weights : Weights} {h guide : Triple}
    {velocity flux : Slice (Row I16)} {pressure : Slice I16}
    {current motionalVoltage idealRate resistiveRate load : Slice (Row I64)}
    {u b j m ideal resistive lorentz : NativeCt.Field (Site layout)} {p : Site layout → ℤ}
    (admitted : Admitted layout) (encoded : EncodedWeights weights h guide)
    (hu : RowsAt velocity decode16 (fun _ ↦ True) u) (hb : RowsAt flux decode16 (fun _ ↦ True) b)
    (hp : RowsAt pressure (fun x : I16 ↦ x.val) (fun _ ↦ True) p)
    (hj : RowsAt current decode64 (WordBound (2 ^ 33)) j)
    (hm : RowsAt motionalVoltage decode64 (WordBound (2 ^ 40)) m)
    (hi : RowsAt idealRate decode64 (WordBound (2 ^ 42)) ideal)
    (hr : RowsAt resistiveRate decode64 (WordBound (2 ^ 51)) resistive)
    (hl : RowsAt load decode64 (WordBound (2 ^ 58)) lorentz)
    (q : Site layout) (site : Usize) (address : site.val = (index layout q).val) :
    ∃ out, work_row layout weights velocity flux pressure current motionalVoltage idealRate
        resistiveRate load site = ok out ∧
      ledgerValues out = workTerms (wraps layout) h u b p j m ideal resistive lorentz q ∧
      ∀ k, |ledgerValues out k| ≤ 2 ^ 85 := by
  obtain ⟨minus, plus, neighborsRun, back, ahead⟩ := site_neighbors_spec admitted q site address
  obtain ⟨u16, ur, uv, _⟩ := hu.read address
  obtain ⟨b16, br, bv, _⟩ := hb.read address
  obtain ⟨pw, pr, pv, _⟩ := hp.read address
  obtain ⟨jw, jr, jv, jb⟩ := hj.read address
  obtain ⟨mw, mr, mv, mb⟩ := hm.read address
  obtain ⟨iw, ir, iv, ib⟩ := hi.read address
  obtain ⟨rw', rr, rv, rb⟩ := hr.read address
  obtain ⟨lw, lr, lv, lb⟩ := hl.read address
  obtain ⟨mag, magRun, magVal, magBound⟩ := scale_spec _ _ (widen_bound b16) encoded.hodgeBound
  obtain ⟨ohm, ohmRun, ohmVal, ohmBound⟩ := scale_spec _ _ jb encoded.hodgeBound
  have magField : decode64 mag = NativeCt.hodge h b q := by
    rw [magVal, encoded.hodgeVal, widen_decode, bv]
    rfl
  have ohmField : decode64 ohm = NativeCt.hodge h j q := by
    rw [ohmVal, encoded.hodgeVal, jv]
    rfl
  obtain ⟨div, divRun, divVal, divBound⟩ :=
    pressure_divergence_spec hu encoded.areaVal encoded.areaBound address ahead
  obtain ⟨press, pressRun, pressVal, pressBound⟩ :=
    pressure_force_spec hp encoded.areaVal encoded.areaBound address back
  obtain ⟨visc, viscRun, viscVal, viscBound⟩ :=
    viscous_force_spec hu encoded.viscousVal encoded.viscousBound address back ahead
  obtain ⟨a, ar, av, ab⟩ := dot_spec jw mw jb mb
  obtain ⟨b', b'r, b'v, b'b⟩ := dot_spec mag iw magBound ib
  obtain ⟨c, cr, cv, cb⟩ := dot_spec _ lw (widen_bound u16) lb
  obtain ⟨d, dr, dv, db⟩ := dot_spec jw ohm jb ohmBound
  obtain ⟨e, er, ev, eb⟩ := dot_spec mag rw' magBound rb
  obtain ⟨f, fr, fv, fb⟩ := pressure_product pw div divBound
  obtain ⟨g, gr, gv, gb⟩ := dot_spec _ press (widen_bound u16) pressBound
  obtain ⟨v, vr, vv, vb⟩ := viscous_loss_spec hu encoded.viscousVal encoded.viscousBound address ahead
  obtain ⟨z, zr, zv, zb⟩ := dot_spec _ visc (widen_bound u16) viscBound
  refine ⟨⟨a, b', c, d, e, f, g, v, z⟩, ?_, ?_, ?_⟩
  · simp only [work_row, neighborsRun, uncurry_apply_pair, ur, br, pr, jr, mr, ir, rr, lr,
      widen_run, magRun, ohmRun, divRun, pressRun, viscRun, ar, b'r, cr, dr, er, lift, fr, gr,
      vr, zr, bind_tc_ok]
  · funext k
    fin_cases k
    · change a.val = rowDot (j q) (m q)
      simpa only [jv, mv] using av
    · change b'.val = rowDot (NativeCt.hodge h b q) (ideal q)
      simpa only [magField, iv] using b'v
    · change c.val = rowDot (u q) (lorentz q)
      simpa only [widen_decode, uv, lv] using cv
    · change d.val = rowDot (j q) (NativeCt.hodge h j q)
      simpa only [jv, ohmField] using dv
    · change e.val = rowDot (NativeCt.hodge h b q) (resistive q)
      simpa only [magField, rv] using ev
    · change f.val = p q * NativeCt.velocityDivergence (wraps layout) h u q
      simpa only [pv, divVal] using fv
    · change g.val = rowDot (u q) (NativeCt.pressureForce (wraps layout) h p q)
      simpa only [widen_decode, uv, pressVal] using gv
    · exact vv
    · change z.val = rowDot (u q) (NativeCt.viscousForce (wraps layout) h u q)
      simpa only [widen_decode, uv, viscVal] using zv
  · intro k
    fin_cases k
    · exact ab.trans (by norm_num)
    · exact b'b.trans (by norm_num)
    · exact cb.trans (by norm_num)
    · exact db.trans (by norm_num)
    · exact eb.trans (by norm_num)
    · exact fb.trans (by norm_num)
    · exact gb.trans (by norm_num)
    · exact vb.trans (by norm_num)
    · exact zb.trans (by norm_num)

end Mhd.NativeCtReplay
