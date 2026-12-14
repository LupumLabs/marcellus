import Mhd.Bridges.HallLayer.Period
import Mhd.Bridges.HallLayer.Radius

/-! Total decision and upward rounding of the correction radius. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallLayer

def Valid (p : Parameters) (x : Slice Layer) : Prop :=
  0 < x.length ∧ 0 < p.denominator.val ∧ 0 < p.aspect.val

def Decision (p : Parameters) (x : Slice Layer) :
    core.result.Result Bounds Rejection → Prop
  | .Err .Domain => ¬ Valid p x
  | .Err .Range => Valid p x ∧ ∃ s, Rows p (values x) s ∧ U64.max ^ 2 < ∑ i, energy (s i)
  | .Err .Margin => Valid p x ∧ ∃ s a r, Rows p (values x) s ∧ Measured s a ∧
      Mhd.Generated.HallLayer.measure p x = ok (some a) ∧ ceiling a.sum = ok (some r) ∧
      2 * p.denominator.val ^ 2 ≤ finishLoss p a r x.length
  | .Ok b => Evidence p (values x) b ∧
      ∀ t : ℕ, b.residual_sq.val ≤ t ^ 2 → b.radius.val ≤ t

/-- Slice coverage, both range checks, the least enclosing radius and strict margin. -/
theorem produce_spec (p : Parameters) (x : Slice Layer) :
    ∃ out, produce p x = ok out ∧ Decision p x out := by
  simp only [produce, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq, UScalar.eq_equiv,
    show (0#u32).val = 0 by rfl, show (0#u8).val = 0 by rfl]
  split
  · exact ⟨_, rfl, by rw [Decision, Valid]; omega⟩
  split
  · exact ⟨_, rfl, by rw [Decision, Valid]; omega⟩
  split
  · exact ⟨_, rfl, by rw [Decision, Valid]; omega⟩
  have hd : Valid p x := by unfold Valid; omega
  obtain ⟨s, out, rows, hm, hv⟩ := measure_spec p x
  simp only [hm, bind_tc_ok]
  cases out with
  | none =>
    exact ⟨_, rfl, hd, s, rows, lt_of_le_of_lt (by rw [U64.max_eq, U128.max_eq]; decide) hv⟩
  | some a =>
    have measured : Measured s a := hv
    obtain ⟨r, hr, cover⟩ := ceiling_spec a.sum
    simp only [hr, bind_tc_ok]
    cases r with
    | none => exact ⟨_, rfl, hd, s, rows, by rw [← measured.sum]; exact cover⟩
    | some r =>
      obtain ⟨out, hf, checked⟩ := finish_spec p a r x.len
      simp only [hf, bind_tc_ok]
      cases out with
      | none =>
        have hl : 2 * p.denominator.val ^ 2 ≤ finishLoss p a r x.length :=
          Or.resolve_left checked (not_lt_of_ge cover.1)
        exact ⟨_, rfl, hd, s, a, r, rows, measured, hm, hr, hl⟩
      | some b =>
        have result : Finished p a r b x.length := checked
        refine ⟨_, rfl, ⟨hd.1, hd.2.1, hd.2.2, s, a, rows, measured, ?_⟩, ?_⟩
        · rw [result.radius]
          exact result
        · rw [result.radius, result.sum]
          exact cover.2

theorem accepted {p : Parameters} {x : Slice Layer} {b : Bounds}
    (run : produce p x = ok (.Ok b)) : Evidence p (values x) b := by
  obtain ⟨out, h, hd⟩ := produce_spec p x
  have he := ok.inj (h.symm.trans run)
  subst out
  exact hd.1

end Mhd.LayerCertificate
