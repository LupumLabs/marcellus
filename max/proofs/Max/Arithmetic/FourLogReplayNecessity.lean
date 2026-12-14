import Max.Arithmetic.FourLogReplay

/-!. Necessary arithmetic bounds for the extracted six-minor verifier. -/

namespace Max.Arithmetic.FourLogReplay

open Aeneas Aeneas.Std Result MaxArithClosureSource CertVerdict
open FourLogMinors FourLogDescentRefinement MaxArithClosureRefinement FourLogWidth

set_option autoImplicit false

private lemma some_step {α β : Type} {op : Result (Option α)} {k : Option α → Result β} {y : β}
    (h : (op >>= k) = ok y) (hn : k none ≠ ok y) :
    ∃ x, op = ok (some x) ∧ k (some x) = ok y := by
  cases op with
  | ok o =>
    cases o with
    | none => exact (hn h).elim
    | some x => exact ⟨x, rfl, h⟩
  | fail _ | div => cases h

private lemma checked (n : ℤ) {z : I128}
    (h : Option.ofResult (IScalar.tryMk .I128 n) = some z) : z.val = n ∧ fits n := by
  have spec := IScalar.tryMk_eq .I128 n
  cases he : IScalar.tryMk .I128 n <;> rw [he] at h spec <;> cases h
  exact spec

private lemma index (z : Array I128 4#usize) (i : Usize) (hi : i.val < 4) :
    Array.index_usize z i = ok (z.val[i.val]?.getD 0#i128) := by
  have hlen : i.val < z.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private lemma pair_fits {x u y v z : I128} (h : four_log.pair x u y v = ok (some z)) :
    fits (x.val * u.val) ∧ fits (y.val * v.val) := by
  unfold four_log.pair at h
  obtain ⟨a, ha, h⟩ := some_step h (by simp)
  obtain ⟨b, hb, _⟩ := some_step h (by simp)
  exact ⟨(checked _ (z := a) (Result.ok.inj ha)).2, (checked _ (z := b) (Result.ok.inj hb)).2⟩

section

variable {c : Array I128 4#usize} {w : four_log.FourLogTerms} {budget : four_log.FourLogBudget}
    {plane : four_log.VerifiedFourLogPlane}

private lemma reconstruction_fits (h : four_log.reconstructs w c = ok (some true)) :
    ∀ i, fits (w.x.val * vector w.u i) ∧ fits (w.y.val * vector w.v i) := by
  simp only [four_log.reconstructs, index _ 0#usize (by decide), index _ 1#usize (by decide),
    index _ 2#usize (by decide), index _ 3#usize (by decide), bind_tc_ok] at h
  obtain ⟨_, h₀, h⟩ := some_step h (by simp)
  obtain ⟨_, h⟩ := (ite_eq_iff.mp h).resolve_left (by simp)
  obtain ⟨_, h₁, h⟩ := some_step h (by simp)
  obtain ⟨_, h⟩ := (ite_eq_iff.mp h).resolve_left (by simp)
  obtain ⟨_, h₂, h⟩ := some_step h (by simp)
  obtain ⟨_, h⟩ := (ite_eq_iff.mp h).resolve_left (by simp)
  obtain ⟨_, h₃, _⟩ := some_step h (by simp)
  intro i
  fin_cases i
  · exact pair_fits h₀
  · exact pair_fits h₁
  · exact pair_fits h₂
  · exact pair_fits h₃

private def MinorFits (w : four_log.FourLogTerms) (i j : Fin 4) : Prop :=
  fits (vector w.u i * vector w.v j) ∧ fits (vector w.u j * vector w.v i) ∧
    fits (minor (vector w.u) (vector w.v) i j)

private lemma minor_fits {i j : Usize} {d : U128} (h : four_log.minor w i j = ok (some d))
    (hi : i.val < 4) (hj : j.val < 4) : MinorFits w ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp only [four_log.minor, index _ i hi, index _ j hj, bind_tc_ok] at h
  obtain ⟨a, ha, h⟩ := some_step h (by simp)
  obtain ⟨b, hb, h⟩ := some_step h (by simp)
  obtain ⟨z, hz, _⟩ := some_step h (by simp)
  have h₁ := checked _ (z := a) (Result.ok.inj ha)
  have h₂ := checked _ (z := b) (Result.ok.inj hb)
  have h₃ := checked (a.val - b.val) (z := z) (Result.ok.inj hz)
  rw [h₁.1, h₂.1] at h₃
  exact ⟨h₁.2, h₂.2, h₃.2⟩

private lemma minors_fit (h : four_log.primitive_minors w = ok (some true)) :
    ∀ i j, i < j → MinorFits w i j := by
  unfold four_log.primitive_minors at h
  obtain ⟨_, h01, h⟩ := some_step h (by simp)
  obtain ⟨_, h02, h⟩ := some_step h (by simp)
  obtain ⟨_, h03, h⟩ := some_step h (by simp)
  obtain ⟨_, h12, h⟩ := some_step h (by simp)
  obtain ⟨_, h13, h⟩ := some_step h (by simp)
  obtain ⟨_, h23, _⟩ := some_step h (by simp)
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact minor_fits h01 (by decide) (by decide)
  · exact minor_fits h02 (by decide) (by decide)
  · exact minor_fits h03 (by decide) (by decide)
  · exact minor_fits h12 (by decide) (by decide)
  · exact minor_fits h13 (by decide) (by decide)
  · exact minor_fits h23 (by decide) (by decide)

private lemma checks_passed {out : four_log.VerifiedFourLogIdentity}
    (h : four_log.check c w budget .Minors = ok (Accept out)) :
    four_log.reconstructs w c = ok (some true) ∧ four_log.primitive_minors w = ok (some true) := by
  obtain ⟨x, hx, _⟩ := diophantine_abs_i128_u128_spec w.x
  obtain ⟨y, hy, _⟩ := diophantine_abs_i128_u128_spec w.y
  obtain ⟨_, hg, _⟩ := gcd_u128_spec x y
  simp only [four_log.check, hx, hy, hg, bind_tc_ok] at h
  split_ifs at h <;> try cases h
  obtain ⟨b, hb, h⟩ := some_step h (by simp)
  cases b with
  | false => cases h
  | true =>
    obtain ⟨v, hv, h⟩ := some_step h (by simp)
    cases v with
    | false => cases h
    | true => exact ⟨hb, hv⟩

/-- The minors verifier checks both products for each pair but only the
ordered subtraction. A dual certificate need not evaluate these minors. -/
theorem verify_four_log_plane_safe
    (h : four_log.verify_four_log_plane c w budget = ok (Accept plane)) :
    Safe (caps budget.base_heights) (exactTerms w) := by
  have hp := verify_four_log_plane_sound h
  unfold four_log.verify_four_log_plane at h
  cases hc : four_log.check c w budget .Minors with
  | fail _ | div => simp [hc] at h
  | ok v =>
    cases v <;> simp [hc] at h
    obtain ⟨hr, hm⟩ := checks_passed hc
    have hr' := reconstruction_fits hr
    have hm' := minors_fit hm
    refine ⟨hp.first ▸ plane.identity.u_height.hBounds, hp.second ▸ plane.identity.v_height.hBounds,
      fun i => (hr' i).1, fun i => (hr' i).2, ?_, fun i j hij => (hm' i j hij).2.2⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hm' i j hlt).1
    · exact (hm' j i hgt).2.1

/-- Characterize acceptance on the supplied words, including every signed
intermediate checked before taking absolute values. -/
theorem verify_four_log_plane_iff :
    (∃ plane, four_log.verify_four_log_plane c w budget = ok (Accept plane)) ↔
      vector c = (exactTerms w).relation ∧
      (exactTerms w).x ≠ 0 ∧ (exactTerms w).y ≠ 0 ∧
      Int.gcd (exactTerms w).x (exactTerms w).y = 1 ∧
      max (exactTerms w).x.natAbs (exactTerms w).y.natAbs ≤ budget.max_exponent.val ∧
      content (exactTerms w).u (exactTerms w).v = 1 ∧
      (exactTerms w).product (caps budget.base_heights) ≤ budget.max_height_product.val ∧
      Safe (caps budget.base_heights) (exactTerms w) := by
  constructor
  · rintro ⟨plane, h⟩
    have hp := verify_four_log_plane_sound h
    refine ⟨hp.reconstruct, Int.natAbs_pos.mp hp.x_pos, Int.natAbs_pos.mp hp.y_pos, hp.primitive,
      max_le hp.x_le hp.y_le, content_eq_one_iff.mpr hp.inverse, ?_, verify_four_log_plane_safe h⟩
    have hj := hp.product
    rw [hp.first, hp.second] at hj
    exact hj
  · rintro ⟨hc, hx, hy, hg, he, hs, hp, safe⟩
    exact verify_four_log_plane_complete hc hx hy hg he hs hp safe

end

/-! The first minor is a unit and all cross-products lie strictly inside the
signed range. Swapping the columns sends the last minor from `i128::MIN` to `2^127`. -/
namespace Orientation

def terms : four_log.FourLogTerms :=
  ⟨⟨[1#i128, 0#i128, IScalar.ofInt (-(2 ^ 63)), 1#i128], rfl⟩,
   ⟨[0#i128, 1#i128, IScalar.ofInt (2 ^ 63), IScalar.ofInt (2 ^ 64 - 1)], rfl⟩,
   1#i128, 1#i128⟩

def swapped : four_log.FourLogTerms := ⟨terms.v, terms.u, terms.y, terms.x⟩

def relation : Array I128 4#usize := ⟨[1#i128, 1#i128, 0#i128, IScalar.ofInt (2 ^ 64)], rfl⟩

def budget : four_log.FourLogBudget :=
  ⟨⟨[1#u128, 1#u128, 1#u128, 1#u128], rfl⟩, 1#u128, UScalar.ofNat (2 ^ 128 - 1)⟩

def plane : four_log.VerifiedFourLogPlane :=
  ⟨⟨relation, terms, budget, UScalar.ofNat (2 ^ 63 + 2), UScalar.ofNat (2 ^ 63 + 2 ^ 64)⟩⟩

theorem products : ∀ i j, |vector terms.u i * vector terms.v j| < 2 ^ 127 := by decide

theorem minors :
    minor (vector terms.u) (vector terms.v) 0 1 = 1 ∧
    minor (vector terms.u) (vector terms.v) 2 3 = -(2 ^ 127) ∧
    minor (vector swapped.u) (vector swapped.v) 2 3 = 2 ^ 127 := by decide

private theorem gcd_exact (a b : U128) :
    diophantine_reduce.gcd_u128 a b =
      ok (UScalar.ofNatCore (ty := .U128) (Nat.gcd a.val b.val) (by
        obtain ⟨g, _, hg⟩ := gcd_u128_spec a b
        rw [← hg]
        exact g.hBounds)) := by
  obtain ⟨g, hg, he⟩ := gcd_u128_spec a b
  exact hg.trans (congrArg ok (UScalar.eq_of_val_eq he))

theorem accepts :
    four_log.verify_four_log_plane relation terms budget = ok (Accept plane) := by
  simp only [four_log.verify_four_log_plane, four_log.check, four_log.check_rank,
    four_log.primitive_minors, gcd_exact]
  rfl

theorem overflows :
    four_log.verify_four_log_plane relation swapped budget = ok Overflow := by
  simp only [four_log.verify_four_log_plane, four_log.check, gcd_exact]
  rfl

end Orientation

end Max.Arithmetic.FourLogReplay
