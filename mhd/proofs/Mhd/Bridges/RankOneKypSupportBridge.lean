import Mhd.Generated.RankOneKypSupport
import Mhd.Bridges.Arithmetic.Word
import Mhd.Frontiers.RankOneKypSupport

/-! Total replay of strict support on the closed remote cylinder. -/

namespace Mhd.RankOneKypSupportBridge

open Mhd.Certificates.Arithmetic (Word)
open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypSupport.trace_support.kernel
open RankOneKypTagged RankOneKypSparseLift RankOneKypCompetitor RankOneKypCostSaturation

noncomputable section

def decode (f : Supply) : Form := ⟨f.constant.val, f.x.val, f.z.val, f.v.val, f.t.val⟩

def radius (r : RadiusSquared) := (r.numerator.val : ℝ) / r.denominator.val

private theorem square_eq (x : I32) :
    ∃ y, square x = ok y ∧ Word y ((x.val : ℝ)^2) (2147483648 * 2147483648) := by
  have hw := Word.ofI32 x
  simpa only [square, lift, bind_tc_ok, sq] using hw.mul hw (by decide)

variable {f : Supply} {r : RadiusSquared}

/-- Rejection is also total, including on the most negative signed word. -/
theorem replay (f : Supply) (r : RadiusSquared) :
    ∃ out, verify_support f r = ok out ∧
      (out = .Ok () ↔ 0 < r.denominator.val ∧ (decode f).Separates (radius r)) := by
  unfold verify_support
  by_cases hd : r.denominator = 0#u32
  · simp [hd]
  have hd' : 0 < r.denominator.val := by scalar_tac
  have hdR : (0 : ℝ) < r.denominator.val := by exact_mod_cast hd'
  have hx : (f.x != 0#i32) = true ↔ (decode f).x ≠ 0 := by
    simp only [decode, Int.cast_ne_zero, bne_iff_ne]
    scalar_tac
  have hc : f.constant ≥ 0#i32 ↔ 0 ≤ (decode f).constant := by
    change 0 ≤ f.constant.val ↔ 0 ≤ (f.constant.val : ℝ)
    exact_mod_cast Iff.rfl
  rw [if_neg hd]
  by_cases h : (decode f).x ≠ 0
  · rw [if_pos (hx.mpr h)]
    simp [Form.Separates, h]
  rw [if_neg (mt hx.mp h)]
  by_cases hg : 0 ≤ (decode f).constant
  · rw [if_pos (hc.mpr hg)]
    simp [Form.Separates, hg.not_gt]
  rw [if_neg (mt hc.mp hg)]
  have two : Word 2#i128 2 2 := ⟨by norm_num, by decide⟩
  obtain ⟨_, hz, wz⟩ := square_eq f.z
  obtain ⟨_, hv, wv⟩ := square_eq f.v
  obtain ⟨_, ha, wa⟩ := wz.add wv (by decide)
  obtain ⟨_, hb, wb⟩ := two.mul wa (by decide)
  obtain ⟨_, ht, wt⟩ := square_eq f.t
  obtain ⟨_, hu, wu⟩ := wb.add wt (by decide)
  obtain ⟨_, he, we⟩ := square_eq f.constant
  obtain ⟨_, hk, wk⟩ := two.mul we (by decide)
  obtain ⟨m, hm, wm⟩ := wk.mul (Word.ofU32 r.denominator) (by decide)
  obtain ⟨p, hp, wp⟩ := wu.mul (Word.ofU32 r.numerator) (by decide)
  have cmp : p < m ↔ radius r * (decode f).dual < 2 * (decode f).constant^2 := by
    change p.val < m.val ↔ _
    rw [← Int.cast_lt (R := ℝ), wp.value, wm.value, radius, div_mul_eq_mul_div,
      div_lt_iff₀ hdR, mul_comm (r.numerator.val : ℝ)]
    rfl
  simp only [hz, hv, ha, hb, ht, hu, he, hk, lift, hm, hp, bind_tc_ok]
  split <;> rename_i hcmp
  · exact ⟨_, rfl, iff_of_true rfl ⟨hd', not_ne_iff.mp h, lt_of_not_ge hg, cmp.mp hcmp⟩⟩
  · exact ⟨_, rfl, iff_of_false (by simp) (fun hs => hcmp (cmp.mpr hs.2.2.2))⟩

/-- Exact decision for the supplied form. A zero denominator never certifies. -/
theorem accepts_iff :
    verify_support f r = ok (.Ok ()) ↔ 0 < r.denominator.val ∧
      ∀ s, sizeSq s ≤ radius r → (decode f).eval s < 0 := by
  obtain ⟨out, ho, he⟩ := replay f r
  rw [ho, Result.ok.injEq, he, Form.separates_iff (by unfold radius; positivity)]

/-- Rational directions may majorize an algebraic dual norm. The free
coordinate must still vanish exactly. Scale the PSD tags into the same units. -/
structure Bounds (f : Supply) (g : Form) : Prop where
  free : g.x = 0
  intercept : g.constant ≤ (decode f).constant
  norm : g.dual ≤ (decode f).dual

theorem excludes_remote {u v : Tag} {a b ρ q : ℝ} (hu : u.PSD) (hv : v.PSD)
    (hb : Bounds f (paired u v a b ρ q)) (hr : radiusSq q ≤ radius r)
    (h : verify_support f r = ok (.Ok ())) :
    ¬ ∃ s, Feasible s a b ρ q ∧ sizeSq s ≤ radiusSq q := by
  rintro ⟨s, hs, hsize⟩
  obtain ⟨_, ho, he⟩ := replay f r
  rw [h, Result.ok.injEq] at ho
  obtain ⟨_, _, hc, hd⟩ := he.mp ho.symm
  have hn := mul_le_mul_of_nonneg_left hb.norm (show 0 ≤ radius r by unfold radius; positivity)
  have hi := mul_self_le_mul_self (neg_nonneg.mpr hc.le) (neg_le_neg hb.intercept)
  have hsep : (paired u v a b ρ q).Separates (radius r) :=
    ⟨hb.free, hb.intercept.trans_lt hc, by linarith only [hn, hd, hi]⟩
  exact (hsep.negative (hsize.trans hr)).not_ge (paired_nonneg hs hu hv)

/-- Witnesses may use rational majorants for the tagged form. -/
def CheckedCut (a b ρ q : ℝ) : Prop :=
  ∃ (u v : Tag) (f : Supply) (r : RadiusSquared), u.PSD ∧ v.PSD ∧
    Bounds f (paired u v a b ρ q) ∧ radiusSq q ≤ radius r ∧
    verify_support f r = ok (.Ok ())

/-- A local argument may discharge some rotations before support replay.
The ratio must transfer to the same storage recovered from the window. -/
theorem no_competitor_of_cover_or_region (c : RankOneKypCollisionBase.Root) (ρ : ℝ)
    (region : ℝ → Prop)
    (exclude : ∀ g : RankOneKypRotation.Fiber, g.Valid → 1 ≤ ρ → ρ < 7/5 →
      let q := (229268907503/10^9) / coefficient ρ
      region (g.V/g.Z) → g.passes ρ q → ¬ Remote g q)
    (cover : ∀ a b : ℝ, 0 < a → 0 < b →
      let q := (229268907503/10^9) / coefficient ρ
      (∀ s, Feasible s a b ρ q → sizeSq s ≤ radiusSq q → region (s.V/s.Z)) ∨
        CheckedCut a b ρ q) : ¬ Competitor c ρ := by
  intro hc
  obtain ⟨hl, hu, g, hg, _, _, hr, hp⟩ := hc.at_ceiling
  have hu' : ρ < 7/5 := by linarith only [hu]
  have hq := div_pos (show (0 : ℝ) < 229268907503/10^9 by norm_num) (coefficient_pos hl hu')
  obtain ⟨s, a, b, ha, hb, hs, hh, he⟩ := remote_storage_at_ratio hl hu' hq hg hr hp
  rcases cover a b ha hb with h | ⟨_, _, _, _, h₁, h₂, hb', ht, hv⟩
  · exact exclude g hg hl hu' (he ▸ h s hs hh) hp hr
  · exact excludes_remote h₁ h₂ hb' ht hv ⟨s, hs, hh⟩

/-- A cover may choose different tags and rational bounds at each rotation pair. -/
theorem no_competitor_of_cover (c : RankOneKypCollisionBase.Root) (ρ : ℝ)
    (cover : ∀ a b : ℝ, 0 < a → 0 < b →
      CheckedCut a b ρ ((229268907503/10^9) / coefficient ρ)) : ¬ Competitor c ρ :=
  no_competitor_of_cover_or_region c ρ (fun _ => False)
    (fun _ _ _ _ h => h.elim) (fun a b ha hb => Or.inr (cover a b ha hb))

end
end Mhd.RankOneKypSupportBridge
