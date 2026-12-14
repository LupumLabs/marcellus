import Mhd.Generated.HallTerminalReplay
import Mhd.Replay.HelicityLedgerReplay

/-!
# Signed native Hall interval arithmetic

An accepted execution forms the fine increment minus the coarse increment
and widens by all ten radii. Producer coverage connects this exact integer
decision to the signed physical output on the matched window.
-/

namespace Mhd.HallTerminalReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallTerminal.hall_terminal.kernel

private theorem widen (x : U64) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have upper : x.val < 2 ^ 64 := x.bv.isLt
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 x
    (by rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]; omega)

private theorem widen_range (x : U64) : 0 ≤ (UScalar.hcast .I128 x).val ∧
    (UScalar.hcast .I128 x).val ≤ 2 ^ 64 := by
  have upper : x.val < 2 ^ 64 := x.bv.isLt
  rw [widen]
  omega

private theorem add_word (x y : I128) {p q : ℤ}
    (hx : 0 ≤ x.val ∧ x.val ≤ p) (hy : 0 ≤ y.val ∧ y.val ≤ q)
    (fit : p + q ≤ I128.max := by norm_num [I128.max_eq]) :
    ∃ out : I128, x + y = ok out ∧ out.val = x.val + y.val ∧
      (0 ≤ out.val ∧ out.val ≤ p + q) := by
  have lo : IScalar.min .I128 ≤ x.val + y.val := by
    rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    omega
  have hi : x.val + y.val ≤ IScalar.max .I128 := by
    rw [IScalar.max_IScalarTy_I128_eq]
    omega
  obtain ⟨out, run, value⟩ := spec_imp_exists (IScalar.add_spec lo hi)
  exact ⟨out, run, value, value ▸ ⟨by omega, by omega⟩⟩

private theorem checked_sub_value (x y z : I128) (h : I128.checked_sub x y = some z) :
    z.val = x.val - y.val := by
  have spec := I128.checked_sub_bv_spec x y
  change (match I128.checked_sub x y with | some _ => _ | none => _) at spec
  rw [h] at spec
  exact spec.2.2.1

private theorem checked_add_value (x y z : I128) (h : I128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have spec := I128.checked_add_bv_spec x y
  change (match I128.checked_add x y with | some _ => _ | none => _) at spec
  rw [h] at spec
  exact spec.2.2.1

/-- Sum of the endpoint, omitted-mode and temporal allowances on one grid. -/
def totalRadius (b : Bounds) : ℤ :=
  (b.initial_endpoint.val : ℤ) + b.terminal_endpoint.val + b.time_discretization.val +
    b.initial_omitted_modes.val + b.terminal_omitted_modes.val

private theorem radius_spec (b : Bounds) : ∃ r : I128, radius b = ok r ∧
    r.val = totalRadius b ∧ (0 ≤ r.val ∧ r.val ≤ 5 * 2 ^ 64) := by
  obtain ⟨p, hp, vp, bp⟩ := add_word _ _ (widen_range b.initial_endpoint)
    (widen_range b.terminal_endpoint)
  obtain ⟨q, hq, vq, bq⟩ := add_word _ _ bp (widen_range b.time_discretization)
  obtain ⟨s, hs, vs, bs⟩ := add_word _ _ bq (widen_range b.initial_omitted_modes)
  obtain ⟨r, hr, vr, br⟩ := add_word _ _ bs (widen_range b.terminal_omitted_modes)
  refine ⟨r, ?_, ?_, br.1, ?_⟩
  · simp only [radius, lift, bind_tc_ok, hp, hq, hs, hr]
  · simp only [totalRadius, vr, vs, vq, vp, widen]
  · omega

/-- A contained interval can touch either band edge. Disjointness is strict. -/
def verdictFor {α : Type*} [LinearOrder α] [Neg α] (lo hi tol : α) : Verdict :=
  if -tol ≤ lo ∧ hi ≤ tol then .Contained
  else if hi < -tol ∨ tol < lo then .Disjoint
  else .Unresolved

private theorem negative_tolerance (t : U64) :
    ∃ n : I128, (-. UScalar.hcast .I128 t) = ok n ∧ n.val = -(t.val : ℤ) := by
  have h : (UScalar.hcast .I128 t).val ≠ IScalar.min .I128 := by
    rw [widen, IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    omega
  obtain ⟨out, run, value⟩ := spec_imp_exists (HNeg.hNeg.step (UScalar.hcast .I128 t) h)
  exact ⟨out, run, by simpa only [widen] using value⟩

/-- Extraction implements the three-way closed-interval decision exactly. -/
theorem classify_spec (lo hi : I128) (tol : U64) :
    classify lo hi tol = ok (verdictFor lo.val hi.val (tol.val : ℤ)) := by
  obtain ⟨neg, run, value⟩ := negative_tolerance tol
  simp only [classify, lift, bind_tc_ok, run, IScalar.le_equiv, IScalar.lt_equiv,
    value, widen, verdictFor, ite_and, ite_or, apply_ite (Result.ok : Verdict → Result Verdict)]

/-- A successful call to the shared kernel preserves the sign and widens by
the supplied radius before applying the closed-band decision. -/
private theorem enclose_increments_spec (fine coarse radius : I128) (tol : U64)
    (out : SignedInterval) (run : enclose_increments fine coarse radius tol = ok (some out)) :
    out.center.val = fine.val - coarse.val ∧
    out.lower.val = out.center.val - radius.val ∧
    out.upper.val = out.center.val + radius.val ∧
    out.verdict = verdictFor out.lower.val out.upper.val (tol.val : ℤ) := by
  simp only [enclose_increments, bind_tc_ok, lift, classify_spec] at run
  split at run <;> try (solve | simp at run)
  rename_i center hcenter
  split at run <;> try (solve | simp at run)
  rename_i lower hlower
  split at run <;> try (solve | simp at run)
  rename_i upper hupper
  simp only [Result.ok.injEq, Option.some.injEq] at run
  subst out
  exact ⟨checked_sub_value _ _ _ hcenter, checked_sub_value _ _ _ hlower,
    checked_add_value _ _ _ hupper, rfl⟩

/-- Successful endpoint arithmetic returns all four signs and both widened endpoints. -/
theorem enclose_spec (f₀ f₁ c₀ c₁ : I128) (f c : Bounds) (tol : U64) (out : SignedInterval)
    (run : enclose f₀ f₁ c₀ c₁ f c tol = ok (some out)) :
    out.center.val = (f₁.val - f₀.val) - (c₁.val - c₀.val) ∧
    out.lower.val = out.center.val - (totalRadius f + totalRadius c) ∧
    out.upper.val = out.center.val + (totalRadius f + totalRadius c) ∧
    out.verdict = verdictFor out.lower.val out.upper.val (tol.val : ℤ) := by
  obtain ⟨fr, hf, vf, bf⟩ := radius_spec f
  obtain ⟨cr, hc, vc, bc⟩ := radius_spec c
  obtain ⟨r, hr, vr, _⟩ := add_word _ _ bf bc
  simp only [enclose, hf, hc, bind_tc_ok, lift, hr] at run
  split at run <;> try (solve | simp at run)
  rename_i fine hfWord
  split at run <;> try (solve | simp at run)
  rename_i coarse hcWord
  simpa only [checked_sub_value _ _ _ hfWord, checked_sub_value _ _ _ hcWord, vr, vf, vc] using
    enclose_increments_spec fine coarse r tol out run

/-- Each accepted slab adds exactly one signed word and one unsigned radius. -/
theorem accumulate_stream_spec (sum : StreamSum) (word : I128) (quad : U64)
    (out : StreamSum) (run : accumulate_stream sum word quad = ok (some out)) :
    out.center.val = sum.center.val + word.val ∧
    out.quadrature.val = sum.quadrature.val + quad.val := by
  simp only [accumulate_stream, lift, bind_tc_ok] at run
  split at run <;> try (solve | simp at run)
  rename_i center hc
  split at run <;> try (solve | simp at run)
  rename_i radius hr
  simp only [Result.ok.injEq, Option.some.injEq] at run
  subst out
  have hqr := U64.checked_add_bv_spec sum.quadrature quad
  change (match U64.checked_add sum.quadrature quad with | some _ => _ | none => _) at hqr
  rw [hr] at hqr
  exact ⟨checked_add_value _ _ _ hc, hqr.2.1⟩

/-- The streaming decision shares the endpoint kernel and widens by the two
quadrature sums and the two whole-window omitted-mode bounds. -/
theorem enclose_stream_spec (fine coarse : StreamSum) (fineOmitted coarseOmitted tol : U64)
    (out : SignedInterval) (run : enclose_stream fine coarse fineOmitted coarseOmitted tol =
      ok (some out)) :
    let radius := (fine.quadrature.val : ℤ) + coarse.quadrature.val +
      fineOmitted.val + coarseOmitted.val
    out.center.val = fine.center.val - coarse.center.val ∧
    out.lower.val = out.center.val - radius ∧ out.upper.val = out.center.val + radius ∧
    out.verdict = verdictFor out.lower.val out.upper.val (tol.val : ℤ) := by
  obtain ⟨q, hq, vq, bq⟩ := add_word _ _ (widen_range fine.quadrature)
    (widen_range coarse.quadrature)
  obtain ⟨p, hp, vp, bp⟩ := add_word _ _ bq (widen_range fineOmitted)
  obtain ⟨r, hr, vr, _⟩ := add_word _ _ bp (widen_range coarseOmitted)
  simp only [enclose_stream, lift, bind_tc_ok, hq, hp, hr] at run
  simpa only [vr, vp, vq, widen] using enclose_increments_spec fine.center coarse.center r tol out run

/-- Positive fixed-point scaling preserves the closed-band verdict. -/
theorem verdictFor_div (lo hi : ℤ) (tol : ℕ) {den : ℝ} (hden : 0 < den) :
    verdictFor lo hi (tol : ℤ) = verdictFor ((lo : ℝ) / den) ((hi : ℝ) / den) ((tol : ℝ) / den) := by
  simp only [verdictFor, ← neg_div, div_le_div_iff_of_pos_right hden,
    div_lt_div_iff_of_pos_right hden, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg,
    Int.cast_le, Int.cast_lt]

open Mhd.HelicityLedgerReplay (Endpoint FluctuationChecks wordRows)
open Mhd.NativeHelicityReceipt (edgeDensity helicity8_eq)
open Mhd.NativeHallGuide (Grid helicity helicity_smul)

/-- The verified native word decodes in `8 * scale²` units because both
integrated cochains have denominator `scale`. -/
theorem native_endpoint_value {Site : Type*} [Fintype Site] {m : Grid Site} {g}
    {b : Endpoint Site} (checks : FluctuationChecks m g b) {scale : ℝ} (hscale : 0 < scale) :
    (b.h8.val : ℝ) / (8 * scale ^ 2) =
      helicity m (scale⁻¹ • edgeDensity m (wordRows b.potential)) := by
  rw [checks.h8_value, helicity8_eq, helicity_smul]
  field_simp [hscale.ne']

/-- An acquisition witness for one path. Retained and full numerical
helicities refer to the same two physical times as the target increment. -/
def Coverage (b : Bounds) (den before after targetIncrement : ℝ) : Prop :=
  ∃ retainedBefore retainedAfter fullBefore fullAfter : ℝ,
    |retainedBefore - before| ≤ b.initial_endpoint.val / den ∧
    |retainedAfter - after| ≤ b.terminal_endpoint.val / den ∧
    |fullBefore - retainedBefore| ≤ b.initial_omitted_modes.val / den ∧
    |fullAfter - retainedAfter| ≤ b.terminal_omitted_modes.val / den ∧
    |targetIncrement - (fullAfter - fullBefore)| ≤ b.time_discretization.val / den

theorem covered_increment {b : Bounds} {den before after targetIncrement : ℝ}
    (cover : Coverage b den before after targetIncrement) :
    |targetIncrement - (after - before)| ≤ (totalRadius b : ℝ) / den := by
  obtain ⟨r₀, r₁, h₀, h₁, e₀, e₁, o₀, o₁, t⟩ := cover
  have ⟨e₀l, e₀u⟩ := abs_le.mp e₀
  have ⟨e₁l, e₁u⟩ := abs_le.mp e₁
  have ⟨o₀l, o₀u⟩ := abs_le.mp o₀
  have ⟨o₁l, o₁u⟩ := abs_le.mp o₁
  have ⟨tl, tu⟩ := abs_le.mp t
  simp only [totalRadius, Int.cast_add, Int.cast_natCast, add_div]
  exact abs_le.mpr ⟨by linarith only [e₀u, e₁l, o₀u, o₁l, tl],
    by linarith only [e₀l, e₁u, o₀l, o₁u, tu]⟩

/-- The producer's covered increments imply enclosure of the signed physical
output. The returned verdict is exactly the closed-band decision in those units. -/
theorem covered_output (f₀ f₁ c₀ c₁ : I128) (f c : Bounds) (tol : U64) (out : SignedInterval)
    (run : enclose f₀ f₁ c₀ c₁ f c tol = ok (some out))
    {den fine coarse : ℝ} (denPos : 0 < den)
    (hf : Coverage f den ((f₀.val : ℝ) / den) ((f₁.val : ℝ) / den) fine)
    (hc : Coverage c den ((c₀.val : ℝ) / den) ((c₁.val : ℝ) / den) coarse) :
    (out.lower.val : ℝ) / den ≤ fine - coarse ∧ fine - coarse ≤ (out.upper.val : ℝ) / den ∧
    out.verdict = verdictFor ((out.lower.val : ℝ) / den) ((out.upper.val : ℝ) / den)
      ((tol.val : ℝ) / den) := by
  obtain ⟨center, lo, hi, verdict⟩ := enclose_spec _ _ _ _ _ _ _ _ run
  have ⟨fl, fu⟩ := abs_le.mp (covered_increment hf)
  have ⟨cl, cu⟩ := abs_le.mp (covered_increment hc)
  constructor
  · simp only [lo, center, Int.cast_sub, Int.cast_add, sub_div, add_div]
    linarith only [fl, cu]
  constructor
  · simp only [hi, center, Int.cast_sub, Int.cast_add, sub_div, add_div]
    linarith only [fu, cl]
  · exact verdict.trans (verdictFor_div _ _ _ denPos)

end Mhd.HallTerminalReplay
