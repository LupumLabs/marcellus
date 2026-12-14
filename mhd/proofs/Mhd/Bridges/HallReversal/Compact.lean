import Mhd.Bridges.HallReversal.Check
import Mhd.Bridges.HallReversal.Quarter

/-!
# Compact quarter-turn witnesses

These are exact integer replays. The physical interpretation of each row
still requires the corresponding cell enclosure and evolution hypotheses.
-/

namespace Mhd.HallReversal.Check

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallReversal

private theorem joint_run (g : LiftGram) (l : U32) (hs : g.scale.val ≠ 0)
    (hp : ¬(l.val : ℤ) - g.visible.val < 0)
    (hq : ¬(l.val : ℤ) - g.companion.val < 0)
    (hc : ¬((l.val : ℤ) - g.visible.val) * ((l.val : ℤ) - g.companion.val) <
      (g.cross_re.val : ℤ) ^ 2 + (g.cross_im.val : ℤ) ^ 2) :
    certify g l = ok (.Ok ⟨g, l⟩) := by
  simpa only [if_neg hs, if_neg hp, if_neg hq, if_neg hc] using certify_spec g l

/-- A proposed integer ceiling covers the square but its predecessor does not. -/
private theorem radius_at {p s : U32} {r : U64} {n : ℕ} (hs : 0 < s.val)
    (run : column_radius p s = ok r)
    (test : (n - 1) ^ 2 * s.val < p.val * 1000000000000 ∧
      p.val * 1000000000000 ≤ n ^ 2 * s.val) : r.val = n := by
  obtain ⟨x, hx, _, cover, least⟩ := column_radius_spec p s hs
  have he := Result.ok.inj (hx.symm.trans run)
  subst x
  refine le_antisymm (least n test.2) (le_of_not_gt fun h => ?_)
  exact test.1.not_ge (cover.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show r.val ≤ n - 1 by omega) 2)))

private theorem compact_run (o : IncidentOrbit) (c : ColumnSquares) (a d : ℕ)
    (hs : 0 < c.scale.val)
    (ha : (a - 1) ^ 2 * c.scale.val < c.visible.val * 1000000000000 ∧
      c.visible.val * 1000000000000 ≤ a ^ 2 * c.scale.val)
    (hd : (d - 1) ^ 2 * c.scale.val < c.companion.val * 1000000000000 ∧
      c.companion.val * 1000000000000 ≤ d ^ 2 * c.scale.val) :
    ∃ b, quarter_turn o c = ok (.Ok b) ∧
      b.field.val = 2 * (1000 * a + weight o * d) ∧
      b.lower.val = 1000000000000000000 -
        min 1000000000 (normHi o + 2 * (1000 * a + weight o * d)) ^ 2 ∧
      b.upper.val = 1000000000000000000 -
        (normLo o - 2 * (1000 * a + weight o * d)) ^ 2 := by
  have spec := quarter_turn_spec o c
  rw [if_neg hs.ne'] at spec
  obtain ⟨b, run, hb⟩ := spec
  obtain ⟨u, v, hu, hv, field⟩ := hb.charge
  rw [radius_at hs hu ha, radius_at hs hv hd] at field
  exact ⟨b, run, field, by rw [hb.lower, field], by rw [hb.upper, field]⟩

theorem compact_abrupt_64 :
    let g : LiftGram := ⟨100000#u32, 2#u32, 54#u32, 1#u32, 0#u32⟩
    let c : ColumnSquares := ⟨g.scale, g.visible, g.companion⟩
    certify g 55#u32 = ok (.Ok ⟨g, 55#u32⟩) ∧
    ∃ b, quarter_turn .Abrupt c = ok (.Ok b) ∧
      b.field.val = 55422000 ∧ b.lower.val = 0 ∧
      b.upper.val = 107772401916000000 ∧ b.upper.val * 100 < 12 * 1000000000000000000 := by
  intro g c
  refine ⟨joint_run g _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  obtain ⟨b, run, field, lower, upper⟩ :=
    compact_run .Abrupt c 4473 23238 (by decide) (by decide) (by decide)
  exact ⟨b, run, field, lower, upper, by rw [upper]; decide⟩

theorem compact_critical_64 :
    let g : LiftGram := ⟨100000#u32, 2#u32, 166#u32, 10#u32, 0#u32⟩
    let c : ColumnSquares := ⟨g.scale, g.visible, g.companion⟩
    certify g 167#u32 = ok (.Ok ⟨g, 167#u32⟩) ∧
    ∃ b, quarter_turn .Critical c = ok (.Ok b) ∧
      b.field.val = 38933584 ∧ b.lower.val = 556532461700914944 ∧
      b.upper.val = 655353023204914944 ∧ 54 * 1000000000000000000 < b.lower.val * 100 := by
  intro g c
  refine ⟨joint_run g _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  obtain ⟨b, run, field, lower, upper⟩ :=
    compact_run .Critical c 4473 40744 (by decide) (by decide) (by decide)
  exact ⟨b, run, field, lower, upper, by rw [lower]; decide⟩

theorem compact_abrupt_32 :
    let g : LiftGram := ⟨100000#u32, 5#u32, 216#u32, 4#u32, 0#u32⟩
    let c : ColumnSquares := ⟨g.scale, g.visible, g.companion⟩
    certify g 217#u32 = ok (.Ok ⟨g, 217#u32⟩) ∧
    ∃ b, quarter_turn .Abrupt c = ok (.Ok b) ∧
      b.field.val = 107096000 ∧ b.lower.val = 0 ∧
      b.upper.val = 202722446784000000 ∧ b.upper.val * 100 < 22 * 1000000000000000000 := by
  intro g c
  refine ⟨joint_run g _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  obtain ⟨b, run, field, lower, upper⟩ :=
    compact_run .Abrupt c 7072 46476 (by decide) (by decide) (by decide)
  exact ⟨b, run, field, lower, upper, by rw [upper]; decide⟩

theorem compact_critical_32 :
    let g : LiftGram := ⟨100000#u32, 6#u32, 646#u32, 34#u32, 0#u32⟩
    let c : ColumnSquares := ⟨g.scale, g.visible, g.companion⟩
    certify g 648#u32 = ok (.Ok ⟨g, 648#u32⟩) ∧
    ∃ b, quarter_turn .Critical c = ok (.Ok b) ∧
      b.field.val = 74648000 ∧ b.lower.val = 507690084096000000 ∧
      b.upper.val = 696010972096000000 ∧ 48 * 1000000000000000000 < b.lower.val * 100 := by
  intro g c
  refine ⟨joint_run g _ (by decide) (by decide) (by decide) (by decide), ?_⟩
  obtain ⟨b, run, field, lower, upper⟩ :=
    compact_run .Critical c 7746 80375 (by decide) (by decide) (by decide)
  exact ⟨b, run, field, lower, upper, by rw [lower]; decide⟩

end Mhd.HallReversal.Check
