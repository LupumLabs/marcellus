import Mhd.Bridges.HallLayer.Values

/-!
# Exact arithmetic of the layered Hall certificate

The radius check uses a full-width square. The two inflated jumps each
fit in 97 bits, even for arbitrary input peaks. This leaves room for
multiplication by the signed numerator's magnitude and the aspect factor.
-/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result WP
open Aeneas.Std.core.convert.num
open Mhd.Generated.HallLayer

/-- Integer upper bound for the jump operator on a periodic line.
On three cells two of the four positions coincide. -/
def factor (n : ℕ) : ℕ := if n = 3 then 3 else 2

/-- Loss in units of the final margin, evaluated in unbounded naturals. -/
def finishLoss (p : Parameters) (a : Peaks) (r : U64) (n : ℕ) : ℕ :=
  let inflation := factor n * a.k.val * r.val
  p.numerator.val.natAbs * (2 + p.aspect.val) *
    (p.denominator.val * a.y.val + inflation + (p.denominator.val * a.z.val + inflation))

/-- Exact values and both successful comparisons in the captured finalizer. -/
structure Finished (p : Parameters) (a : Peaks) (r : U64) (b : Bounds) (n : ℕ) : Prop where
  sum : b.residual_sq.val = a.sum.val
  radius : b.radius = r
  covers : a.sum.val ≤ r.val ^ 2
  jump_y : b.jump_y.val = p.denominator.val * a.y.val + factor n * a.k.val * r.val
  jump_z : b.jump_z.val = p.denominator.val * a.z.val + factor n * a.k.val * r.val
  margin : b.margin.val + p.numerator.val.natAbs * (2 + p.aspect.val) *
    (b.jump_y.val + b.jump_z.val) = 2 * p.denominator.val ^ 2
  positive : 0 < b.margin.val

private theorem mul_word (x y : U128) {a b : ℕ}
    (hx : x.val < a) (hy : y.val < b) (h : a * b ≤ 2 ^ 128) :
    ∃ z : U128, x * y = ok z ∧ z.val = x.val * y.val ∧ z.val < a * b := by
  have hxy := Nat.mul_lt_mul_of_lt_of_lt hx hy
  obtain ⟨z, ez, vz⟩ := spec_imp_exists (U128.mul_spec (x := x) (y := y)
    (by rw [U128.max_eq]; omega))
  exact ⟨z, ez, vz, vz.symm ▸ hxy⟩

private theorem add_word (x y : U128) (h : x.val + y.val < 2 ^ 128) :
    ∃ z : U128, x + y = ok z ∧ z.val = x.val + y.val :=
  spec_imp_exists (U128.add_spec (x := x) (y := y) (by rw [U128.max_eq]; omega))

private theorem jump_word (q : U32) (v : U64) (inflation : U128) (hi : inflation.val < 2 ^ 82) :
    ∃ x j : U128, FromU128U32.from q * FromU128U64.from v = ok x ∧ x + inflation = ok j ∧
      j.val = q.val * v.val + inflation.val ∧ j.val < 2 ^ 97 := by
  obtain ⟨x, ex, vx, hx⟩ := mul_word (FromU128U32.from q) (FromU128U64.from v)
    (show _ < 2 ^ 32 by simp; exact q.hmax) (show _ < 2 ^ 64 by simp; exact v.hmax) (by decide)
  obtain ⟨j, ej, vj⟩ := add_word x inflation (by omega)
  simp at vx
  exact ⟨x, j, ex, ej, by rw [vj, vx], by omega⟩

private theorem magnitude_word (n : I16) :
    ∃ z, magnitude (FromI128I16.from n) = ok z ∧ z.val = n.val.natAbs ∧ z.val ≤ 2 ^ 15 := by
  have hlo : -(2 ^ 15) ≤ n.val := n.hmin
  have hhi : n.val < 2 ^ 15 := n.hmax
  obtain ⟨z, ez, vz⟩ := magnitude_spec (FromI128I16.from n) (by simp; omega)
  simp at vz
  rw [← Int.natCast_natAbs, Int.ofNat_inj] at vz
  exact ⟨z, ez, vz, by omega⟩

private theorem factor_word (n : Usize) :
    ∃ f : U128, (if n = 3#usize then ok 3#u128 else ok 2#u128) = ok f ∧
      f.val = factor n.val ∧ f.val < 4 := by
  simp only [UScalar.eq_equiv, show (3#usize).val = 3 by rfl, factor]
  split
  · exact ⟨3#u128, rfl, rfl, by decide⟩
  · exact ⟨2#u128, rfl, rfl, by decide⟩

/-- Every input returns normally. Rejection means that the radius is too
small or that the proposed margin is nonpositive. -/
theorem finish_spec (p : Parameters) (a : Peaks) (radius : U64) (n : Usize) :
    ∃ out, finish p a radius n = ok out ∧
      match out with
      | none => radius.val ^ 2 < a.sum.val ∨ 2 * p.denominator.val ^ 2 ≤ finishLoss p a radius n.val
      | some b => Finished p a radius b n.val := by
  have hr : (FromU128U64.from radius).val < 2 ^ 64 := by simp; exact radius.hmax
  obtain ⟨r2, er2, vr2, _⟩ := mul_word _ _ hr hr (by decide)
  simp [← pow_two] at vr2
  simp only [finish, lift, bind_tc_ok, er2, gt_iff_lt, UScalar.lt_equiv, vr2]
  split
  · rename_i h
    exact ⟨none, rfl, Or.inl h⟩
  rename_i hcover
  obtain ⟨f, ef, vf, hf⟩ := factor_word n
  have hk : (FromU128U16.from a.k).val < 2 ^ 16 := by simp; exact a.k.hmax
  obtain ⟨fk, efk, vfk, hfk⟩ := mul_word f _ hf hk (by decide)
  obtain ⟨inf, einf, vinf, hinf⟩ := mul_word _ _ hfk hr (by decide)
  simp [vfk, vf] at vinf
  obtain ⟨y, jy, ey, ejy, vjy, hjy⟩ := jump_word p.denominator a.y inf hinf
  obtain ⟨z, jz, ez, ejz, vjz, hjz⟩ := jump_word p.denominator a.z inf hinf
  have hq : (FromU128U32.from p.denominator).val < 2 ^ 32 := by simp; exact p.denominator.hmax
  obtain ⟨q2, eq2, vq2, hq2⟩ := mul_word 2#u128 _ (show (2#u128).val < 3 by decide) hq (by decide)
  obtain ⟨scale, escale, vscale, _⟩ := mul_word _ _ hq2 hq (by decide)
  simp [vq2, mul_assoc, ← pow_two] at vscale
  obtain ⟨num, en, vn, hn⟩ := magnitude_word p.numerator
  have ha : p.aspect.val < 2 ^ 8 := p.aspect.hmax
  obtain ⟨t, et, vt⟩ := add_word 2#u128 (FromU128U8.from p.aspect) (by simp; omega)
  simp at vt
  obtain ⟨w, ew, vw, hw⟩ := mul_word num t (show num.val < 2 ^ 15 + 1 by omega)
    (show t.val < 258 by omega) (by decide)
  obtain ⟨s, es, vs⟩ := add_word jy jz (by omega)
  obtain ⟨loss, eloss, vloss, _⟩ := mul_word w s hw (show s.val < 2 ^ 98 by omega) (by decide)
  rw [vw, vn, vt, vs] at vloss
  simp only [ef, efk, einf, ey, ejy, ez, ejz, eq2, escale, en, et, ew, es, eloss, bind_tc_ok,
    ge_iff_le, UScalar.le_equiv]
  split
  · rename_i h
    refine ⟨none, rfl, Or.inr ?_⟩
    rw [vscale, vloss, vjy, vjz, vinf] at h
    exact h
  rename_i h
  obtain ⟨margin, emargin, vmargin, _⟩ := spec_imp_exists
    (U128.sub_spec (x := scale) (y := loss) (le_of_not_ge h))
  rw [emargin, bind_tc_ok]
  refine ⟨_, rfl, rfl, rfl, le_of_not_gt hcover, ?_, ?_, ?_, ?_⟩
  · exact vjy.trans (by rw [vinf])
  · exact vjz.trans (by rw [vinf])
  · rw [← vscale]
    change margin.val + _ = _
    rw [← vloss, vmargin, Nat.sub_add_cancel (le_of_not_ge h)]
  · exact vmargin.symm ▸ Nat.sub_pos_of_lt (lt_of_not_ge h)

theorem finish_sound {p : Parameters} {a : Peaks} {r : U64} {b : Bounds} {n : Usize}
    (run : finish p a r n = ok (some b)) : Finished p a r b n.val := by
  obtain ⟨out, h, spec⟩ := finish_spec p a r n
  rw [run] at h
  cases h
  exact spec

/-- The square test accepts equality. The margin test requires strict slack. -/
theorem finish_accept_iff (p : Parameters) (a : Peaks) (r : U64) (n : Usize) :
    (∃ b, finish p a r n = ok (some b)) ↔
      a.sum.val ≤ r.val ^ 2 ∧ finishLoss p a r n.val < 2 * p.denominator.val ^ 2 := by
  constructor
  · rintro ⟨b, run⟩
    have h := finish_sound run
    refine ⟨h.covers, ?_⟩
    rw [← h.margin, h.jump_y, h.jump_z]
    exact Nat.lt_add_of_pos_left h.positive
  · rintro ⟨hc, hl⟩
    obtain ⟨out, run, spec⟩ := finish_spec p a r n
    cases out with
    | none => exact (spec.elim (not_lt_of_ge hc) (not_le_of_gt hl)).elim
    | some b => exact ⟨b, run⟩

/-- These are the only two reasons for returning no bounds. -/
theorem finish_reject_iff (p : Parameters) (a : Peaks) (r : U64) (n : Usize) :
    finish p a r n = ok none ↔
      r.val ^ 2 < a.sum.val ∨ 2 * p.denominator.val ^ 2 ≤ finishLoss p a r n.val := by
  obtain ⟨out, run, spec⟩ := finish_spec p a r n
  cases out with
  | none => exact iff_of_true run spec
  | some b =>
    have h := (finish_accept_iff p a r n).mp ⟨b, run⟩
    rw [run]
    simp only [ok.injEq, reduceCtorEq, false_iff]
    omega

end Mhd.LayerCertificate
