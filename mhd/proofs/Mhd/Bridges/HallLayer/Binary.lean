import Mhd.Bridges.HallCtExactBalanceScalar
import Mhd.Bridges.HallLayer.Number

/-! The layer checker widens each decoded coefficient and normalizes grid inputs. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallBinding
open Mhd.Generated.HallCtExactBalance.hall_ct_energy_replay
open HallCtExactBalanceScalar (binary64ExponentField binary64Value decode_spec represented)

def readWord (w : U64) : Result (Option number.Number) := do
  let decoded ← scalar.decode w
  match decoded with
  | none => ok none
  | some d => ok (some ⟨core.convert.num.FromI128I64.from d.coefficient, d.exponent⟩)

def readScale (w : U64) : Result (Option number.Number) := do
  let word ← readWord w
  match word with
  | none => ok none
  | some x =>
    let y ← number.normalize x
    ok (some y)

theorem readWord_spec {w : U64} {n : number.Number} (h : readWord w = ok (some n)) :
    binary64ExponentField w < 2047 ∧ value n = binary64Value w := by
  cases hd : scalar.decode w with
  | fail _ | div => simp [readWord, hd] at h
  | ok d =>
    cases d with
    | none => simp [readWord, hd] at h
    | some d =>
      simp only [readWord, hd, bind_tc_ok] at h
      cases h
      simpa only [value, represented, core.convert.num.FromI128I64.from_val_eq] using decode_spec hd

theorem readScale_spec {w : U64} {n : number.Number} (h : readScale w = ok (some n)) :
    binary64ExponentField w < 2047 ∧ value n = binary64Value w := by
  cases hw : readWord w with
  | fail _ | div => simp [readScale, hw] at h
  | ok x =>
    cases x with
    | none => simp [readScale, hw] at h
    | some x =>
      cases hn : number.normalize x with
      | fail _ | div => simp [readScale, hw, hn] at h
      | ok y =>
        simp only [readScale, hw, hn, bind_tc_ok] at h
        cases h
        obtain ⟨hf, hv⟩ := readWord_spec hw
        exact ⟨hf, (normalize_spec hn).trans hv⟩

end Mhd.LayerCertificate
