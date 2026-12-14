import Mhd.Bridges.HallLayer.Wide
import Mhd.Generated.HallReversal
import Mhd.Hall.Reversal.Gram

/-! Exact replay of the joint lift check and its physical norm consequence. -/

namespace Mhd.HallReversal.Check

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallReversal
open Mhd.LayerCertificate Wide

/-- All machine inputs, including singular budgets and rejected enclosures. -/
theorem certify_spec (g : LiftGram) (l : U32) :
    if g.scale.val = 0 then certify g l = ok (.Err .ZeroScale)
    else if (l.val : ℤ) - g.visible.val < 0 then certify g l = ok (.Err .Column)
    else if (l.val : ℤ) - g.companion.val < 0 then certify g l = ok (.Err .Column)
    else if ((l.val : ℤ) - g.visible.val) * ((l.val : ℤ) - g.companion.val) <
        (g.cross_re.val : ℤ) ^ 2 + (g.cross_im.val : ℤ) ^ 2 then
      certify g l = ok (.Err .Correlation)
    else certify g l = ok (.Ok ⟨g, l⟩) := by
  have hl := u32_bound l
  have hr := u32_bound g.cross_re
  have hi := u32_bound g.cross_im
  obtain ⟨a, ea, va, ha⟩ := difference _ _ hl (u32_bound g.visible) (by decide)
  obtain ⟨b, eb, vb, hb⟩ := difference _ _ hl (u32_bound g.companion) (by decide)
  obtain ⟨p, ep, vp, _⟩ := product _ _ ha hb (by decide)
  obtain ⟨r, er, vr, ar⟩ := product _ _ hr hr (by decide)
  obtain ⟨i, ei, vi, ai⟩ := product _ _ hi hi (by decide)
  obtain ⟨c, ec, vc, _⟩ := Wide.sum _ _ ar ai (by decide)
  simp only [certify, lift, bind_tc_ok, ea, eb, ep, er, ei, ec, UScalar.eq_equiv,
    IScalar.lt_equiv, va, vb, vp, vr, vi, vc, widen_u32, pow_two,
    show (0#u32).val = 0 by rfl, show (0#i128).val = 0 by rfl]
  split_ifs <;> rfl

theorem accepted {g : LiftGram} {l : U32} {b : LiftBound}
    (run : certify g l = ok (.Ok b)) :
    b = ⟨g, l⟩ ∧ 0 < (g.scale.val : ℝ) ∧
    (g.visible.val : ℝ) ≤ l.val ∧ (g.companion.val : ℝ) ≤ l.val ∧
    (g.cross_re.val : ℝ) ^ 2 + (g.cross_im.val : ℝ) ^ 2 ≤
      ((l.val : ℝ) - g.visible.val) * ((l.val : ℝ) - g.companion.val) := by
  have h := certify_spec g l
  split_ifs at h with hs hp hq hc <;> simp [run] at h
  refine ⟨h, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast (sub_nonneg.mp (le_of_not_gt hp))
  · exact_mod_cast (sub_nonneg.mp (le_of_not_gt hq))
  · exact_mod_cast (le_of_not_gt hc)

end Mhd.HallReversal.Check
