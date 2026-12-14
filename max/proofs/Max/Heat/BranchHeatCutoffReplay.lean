import Max.Heat.BranchHeatCutoff
import Max.Heat.BranchHeatCutoffArithmetic

/-! Soundness of the extracted division-free cutoff on captured binary64 words. -/

namespace Max.BranchHeatCutoffReplay

open Aeneas Aeneas.Std Result WP
open Max.BranchHeatCutoffArithmetic
open Max.BranchHeatProjection (CutoffInequalities exactWord)
open Max.CompactBinary64 (valueUnits)
open MaxBranchHeatCutoffSource.heat.branch_probe

set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxRecDepth 2048

/-- Follow one checked arithmetic result and discharge its refusal branch. -/
local macro "bind_some " spec:term " as " x:ident hx:ident : tactic =>
  `(tactic| (refine spec_bind $spec ?_
             rintro (_ | $x) evidence
             · exact (spec_ok _).mpr trivial
             dsimp only [WhenSome] at evidence
             rename' evidence => $hx
             dsimp only))

private def scale : ℚ := 2 ^ 1074

private theorem scale_pos : 0 < scale := pow_pos (by decide) _

private theorem decoded {w : U64} {d : cutoff.Dyadic} (h : (units d : ℤ) = valueUnits w) :
    (units d : ℚ) = exactWord w * scale := by
  change _ = (valueUnits w : ℚ) / scale * scale
  rw [div_mul_cancel₀ _ scale_pos.ne']
  exact_mod_cast h

private structure Packed (w : cutoff.CutoffInput) (x : cutoff.NormalizedInput) : Prop where
  base : (units x.base : ℚ) = exactWord w.base_conductance * scale
  weaker : (units x.weaker : ℚ) = exactWord w.weaker_conductance * scale
  stronger : (units x.stronger : ℚ) = exactWord w.stronger_conductance * scale
  lower : (units x.weaker_lower : ℚ) = exactWord w.weaker_lower * scale
  upper : (units x.stronger_upper : ℚ) = exactWord w.stronger_upper * scale
  conductanceOrder : units x.weaker ≤ units x.stronger
  endpointOrder : units x.weaker_lower ≤ units x.stronger_upper
  voltage : (units x.voltage : ℚ) = exactWord w.voltage * scale
  limit : (units x.limit : ℚ) = exactWord w.limit * scale
  numerator : units x.numerator = w.numerator.val
  denominator : units x.denominator = w.denominator.val
  remainder : (units x.remainder : ℚ) = (w.denominator.val : ℚ) - w.numerator.val
  order : w.numerator.val ≤ w.denominator.val
  positive : 0 < w.denominator.val

private theorem pack_integer (x : U32) :
    cutoff.normalize (UScalar.cast .U128 x) 0#u32 ⦃ WhenSome (fun d => units d = x.val) ⦄ := by
  simpa only [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide), show (0#u32).val = 0 from rfl,
    pow_zero, Nat.mul_one] using normalize_spec (UScalar.cast .U128 x) 0#u32

private theorem normalized (w : cutoff.CutoffInput) :
    cutoff.normalize_input w ⦃ WhenSome (Packed w) ⦄ := by
  unfold cutoff.normalize_input
  split
  · simp [WhenSome]
  next nz =>
    split
    · simp [WhenSome]
    next order =>
      have positive : 0 < w.denominator.val :=
        Nat.pos_of_ne_zero (fun h => nz (UScalar.eq_of_val_eq h))
      have ordered : w.numerator.val ≤ w.denominator.val := by
        simpa [UScalar.lt_equiv] using order
      bind_some (decode_spec _) as base words
      obtain ⟨_, hb⟩ := words
      bind_some (decode_spec _) as weaker words
      obtain ⟨_, hw⟩ := words
      bind_some (decode_spec _) as stronger words
      obtain ⟨_, hs⟩ := words
      split
      · simp [WhenSome]
      apply spec_bind (at_most_spec _ _)
      intro comparison _
      split
      · simp [WhenSome]
      apply spec_bind (at_most_spec _ _)
      intro conductanceCheck hconductance
      split
      · simp [WhenSome]
      rename_i strict
      have spanOrder : units weaker ≤ units stronger :=
        (lt_of_not_ge (fun h => strict (hconductance.trans (decide_eq_true h)))).le
      bind_some (decode_spec _) as upper words
      obtain ⟨_, hu⟩ := words
      bind_some (decode_spec _) as lower words
      obtain ⟨_, hl⟩ := words
      apply spec_bind (at_most_spec _ _)
      intro endpointCheck hendpoint
      cases endpointCheck
      · simp [WhenSome]
      have endpointOrder : units lower ≤ units upper := of_decide_eq_true hendpoint.symm
      bind_some (decode_spec _) as voltage words
      obtain ⟨_, hv⟩ := words
      split
      · simp [WhenSome]
      bind_some (decode_spec _) as limit words
      obtain ⟨_, hlim⟩ := words
      simp only [lift, bind_tc_ok]
      bind_some (pack_integer w.numerator) as numerator hn
      bind_some (pack_integer w.denominator) as denominator hd
      step as ⟨difference, hdiff, _⟩
      bind_some (pack_integer difference) as remainder hr
      apply (spec_ok _).mpr
      refine ⟨decoded hb, decoded hw, decoded hs, decoded hl, decoded hu, spanOrder, endpointOrder,
        decoded hv, decoded hlim, hn, hd, ?_, ordered, positive⟩
      change (units remainder : ℚ) = _
      rw [hr, hdiff, Nat.cast_sub ordered]

private def gapLeft (x : cutoff.NormalizedInput) : ℕ :=
  (units x.stronger_upper - units x.weaker_lower) *
    (units x.remainder * units x.base + units x.numerator * units x.weaker) *
    (units x.remainder * units x.base + units x.numerator * units x.stronger)

private def gapRight (x : cutoff.NormalizedInput) (limit : cutoff.Dyadic) : ℕ :=
  units limit * (units x.stronger - units x.weaker) * units x.base

private theorem gap_checked (x : cutoff.NormalizedInput) (limit : cutoff.Dyadic) :
    cutoff.check_gap x limit ⦃ WhenSome (fun b => b = decide (gapLeft x ≤ gapRight x limit)) ⦄ := by
  unfold cutoff.check_gap
  bind_some (subtract_spec _ _) as gap hgap
  have gapValue : units gap = units x.stronger_upper - units x.weaker_lower := by omega
  split
  next zero => simp [WhenSome, gapLeft, ← gapValue, (units_eq_zero _).mpr zero]
  · bind_some (subtract_spec _ _) as span hspan
    have spanValue : units span = units x.stronger - units x.weaker := by omega
    bind_some (multiply_spec _ _) as base hb
    bind_some (multiply_spec _ _) as weaker hw
    bind_some (add_spec _ _) as first hf
    bind_some (multiply_spec _ _) as stronger hs
    bind_some (add_spec _ _) as second he
    bind_some (multiply_spec _ _) as left hl
    bind_some (multiply_spec _ _) as lhs hh
    bind_some (multiply_spec _ _) as right hr
    bind_some (multiply_spec _ _) as rhs h
    apply spec_bind (at_most_spec _ _)
    intro b result
    apply (spec_ok _).mpr
    change b = decide (gapLeft x ≤ gapRight x limit)
    exact result.trans (decide_eq_decide.mpr
      (by simp only [hh, hl, he, hf, hs, hw, hb, h, hr, gapValue, spanValue, gapLeft, gapRight]))

private def voltageLeft (x : cutoff.NormalizedInput) : ℕ :=
  units x.base * (units x.voltage * units x.remainder) * (units x.voltage * units x.remainder)

private theorem compare_shift (lhs rhs : cutoff.Dyadic) (delta : U32) :
    (do
      let o ← lift (U32.checked_add rhs.exponent delta)
      match o with
      | none => ok none
      | some exponent =>
        let b ← cutoff.at_most lhs {rhs with exponent}
        ok (some b)) ⦃ WhenSome (fun b => b = decide (units lhs ≤ units rhs * 2 ^ delta.val)) ⦄ := by
  have bump := checkedAdd32 rhs.exponent delta
  cases run : U32.checked_add rhs.exponent delta with
  | none => simp only [lift, bind_tc_ok, spec_ok, WhenSome]
  | some exponent =>
    rw [run] at bump
    change exponent.val = rhs.exponent.val + delta.val at bump
    simp only [lift, bind_tc_ok]
    apply spec_bind (at_most_spec _ _)
    intro b result
    have scaled : units {rhs with exponent} = units rhs * 2 ^ delta.val := by
      simp only [units, bump, pow_add, Nat.mul_assoc]
    apply (spec_ok _).mpr
    exact result.trans (decide_eq_decide.mpr (by rw [scaled]))

private theorem voltage_checked (x : cutoff.NormalizedInput) (limit : cutoff.Dyadic) :
    cutoff.check_voltage x limit ⦃
      WhenSome (fun b => b = decide (voltageLeft x ≤ units limit * 2 ^ 2148)) ⦄ := by
  unfold cutoff.check_voltage
  bind_some (multiply_spec _ _) as voltage hv
  bind_some (multiply_spec _ _) as left hl
  bind_some (multiply_spec _ _) as lhs hh
  generalize word : 2148#u32 = delta
  have shift : delta.val = 2148 := by rw [← word]; decide +kernel
  refine spec_mono (compare_shift lhs limit delta) ?_
  rintro (_ | b) result
  · trivial
  change b = decide _ at result ⊢
  exact result.trans (decide_eq_decide.mpr (by simp only [hh, hl, hv, shift, voltageLeft]))

/-- The rational checks reconstructed from the raw input words. -/
def WordInequalities (w : cutoff.CutoffInput) : Prop :=
  CutoffInequalities (exactWord w.base_conductance) (exactWord w.weaker_conductance)
    (exactWord w.stronger_conductance) (exactWord w.weaker_lower) (exactWord w.stronger_upper)
    (exactWord w.voltage) (exactWord w.limit) w.numerator.val w.denominator.val

private theorem products_iff (w : cutoff.CutoffInput) (x : cutoff.NormalizedInput)
    (packed : Packed w x) {weighted : cutoff.Dyadic}
    (weight : units weighted = units x.limit * (units x.denominator * units x.denominator)) :
    (gapLeft x ≤ gapRight x weighted ∧ voltageLeft x ≤ units weighted * 2 ^ 2148) ↔
      WordInequalities w := by
  have gapOrder : exactWord w.weaker_lower ≤ exactWord w.stronger_upper := by
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    rw [← packed.lower, ← packed.upper]
    exact_mod_cast packed.endpointOrder
  have limitNonneg : 0 ≤ exactWord w.limit := by
    have nonneg : 0 ≤ (units x.limit : ℚ) := Nat.cast_nonneg _
    rw [packed.limit] at nonneg
    exact (mul_nonneg_iff_of_pos_right scale_pos).mp nonneg
  have sqScale : (2 : ℚ) ^ 2148 = scale ^ 2 := by
    unfold scale
    rw [← pow_mul]
  have gapScale := (mul_le_mul_iff_left₀ (pow_pos scale_pos 3) (b :=
    (exactWord w.stronger_upper - exactWord w.weaker_lower) *
      (((w.denominator.val : ℚ) - w.numerator.val) * exactWord w.base_conductance +
       w.numerator.val * exactWord w.weaker_conductance) *
      (((w.denominator.val : ℚ) - w.numerator.val) * exactWord w.base_conductance +
       w.numerator.val * exactWord w.stronger_conductance)) (c :=
    exactWord w.limit * (exactWord w.stronger_conductance - exactWord w.weaker_conductance) *
      exactWord w.base_conductance * w.denominator.val ^ 2))
  have capScale := (mul_le_mul_iff_left₀ (pow_pos scale_pos 3) (b :=
    exactWord w.base_conductance * exactWord w.voltage ^ 2 *
      ((w.denominator.val : ℚ) - w.numerator.val) ^ 2) (c := exactWord w.limit * w.denominator.val ^ 2))
  unfold WordInequalities CutoffInequalities
  have ordered : (w.numerator.val : ℚ) ≤ w.denominator.val := by exact_mod_cast packed.order
  have positive : 0 < (w.denominator.val : ℚ) := by exact_mod_cast packed.positive
  simp only [Nat.cast_nonneg, ordered, positive, limitNonneg, gapOrder, true_and]
  rw [← gapScale, ← capScale, ← Nat.cast_le (α := ℚ) (m := gapLeft x),
    ← Nat.cast_le (α := ℚ) (m := voltageLeft x)]
  simp only [gapLeft, gapRight, voltageLeft, weight, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_sub packed.endpointOrder, Nat.cast_sub packed.conductanceOrder, sqScale,
    packed.lower, packed.upper, packed.base, packed.weaker, packed.stronger, packed.voltage,
    packed.limit, packed.numerator, packed.denominator, packed.remainder]
  ring_nf

/-- Every completed extracted verdict exactly classifies the two rational
products. A false comparison rules out the cutoff even when the other
comparison exceeds the arithmetic range. -/
theorem check_cutoff_spec (w : cutoff.CutoffInput) :
    cutoff.check_cutoff w ⦃ WhenSome (fun b => b = true ↔ WordInequalities w) ⦄ := by
  unfold cutoff.check_cutoff
  bind_some (normalized w) as x packed
  bind_some (multiply_spec _ _) as square hsq
  bind_some (multiply_spec _ _) as weighted hw
  have equivalent := products_iff w x packed (hw.trans (by rw [hsq]))
  apply spec_bind (gap_checked x weighted)
  intro gap hg
  apply spec_bind (voltage_checked x weighted)
  intro cap hc
  rw [← equivalent]
  clear equivalent
  rcases gap with _ | (_ | _) <;> rcases cap with _ | (_ | _) <;> simp_all [WhenSome]

/-- Once the common operands are available, either false bound decides the
cutoff. With neither bound false, a missing comparison preserves refusal. -/
theorem check_cutoff_after_preparation {w : cutoff.CutoffInput} {x : cutoff.NormalizedInput}
    {square weighted : cutoff.Dyadic} {gap voltage : Option Bool}
    (prepared : cutoff.normalize_input w = ok (some x))
    (squared : cutoff.multiply x.denominator x.denominator = ok (some square))
    (scaled : cutoff.multiply x.limit square = ok (some weighted))
    (gapRun : cutoff.check_gap x weighted = ok gap)
    (voltageRun : cutoff.check_voltage x weighted = ok voltage) :
    cutoff.check_cutoff w = ok (match gap, voltage with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none) := by
  simp only [cutoff.check_cutoff, prepared, squared, scaled, gapRun, voltageRun, bind_tc_ok]
  rcases gap with _ | (_ | _) <;> rcases voltage with _ | (_ | _) <;> rfl

theorem check_cutoff_eq_some {w : cutoff.CutoffInput} {decision : Bool}
    (checked : cutoff.check_cutoff w = ok (some decision)) :
    decision = true ↔ WordInequalities w := by
  have spec := check_cutoff_spec w
  rw [checked, spec_ok] at spec
  exact spec

end Max.BranchHeatCutoffReplay

namespace Max.BranchHeatProbe

open Aeneas Aeneas.Std Result
open Max.BranchHeatCutoffReplay
open Max.BranchHeatProjection (exactWord)
open Max.CurrentCertificate (Circuit)
open MaxBranchHeatCutoffSource.heat.branch_probe
open MaxEnclosureArithmeticSource.heat.enclosure (Bounds)

set_option autoImplicit false

/-- An accepted replay on the exact stored conductances, captured weaker
lower and stronger upper endpoints, and common drive and limit words bounds
the baseline marked heat of the original matched passive experiment. -/
theorem Experiment.marked_heat_le_of_extracted_cutoff
    {cells electrodes faces : ℕ} {base first second : Circuit cells electrodes faces}
    {marked : Fin faces} (exp : Experiment base first second marked)
    {g₀ g₁ g₂ voltage limit : U64} {p q : U32}
    (baseWord : exactWord g₀ = base.conductance marked)
    (firstWord : exactWord g₁ = first.conductance marked)
    (secondWord : exactWord g₂ = second.conductance marked)
    (hV : 0 < exactWord voltage)
    (levels : ∀ v, base.electrodePotential v = 0 ∨ base.electrodePotential v = exactWord voltage)
    (distinct : base.tail marked ≠ base.head marked)
    (freeEndpoint : ∃ v, base.tail marked = .cell v ∨ base.head marked = .cell v)
    {potential : Fin cells → ℚ} (steady : base.Steady potential)
    {P₁ P₂ : ℚ} (firstHeat : first.IsSteadyHeat P₁) (secondHeat : second.IsSteadyHeat P₂)
    {b₀ b₁ b₂ : Bounds}
    (baseTotal : Max.EnclosureArithmetic.Contains b₀ (base.heat (base.replay potential) : ℝ))
    (firstTotal : Max.EnclosureArithmetic.Contains b₁ (P₁ : ℝ))
    (secondTotal : Max.EnclosureArithmetic.Contains b₂ (P₂ : ℝ))
    (checked : cutoff.check_cutoff ⟨g₀, g₁, g₂, b₁.lower, b₂.upper, voltage, limit, p, q⟩ =
      ok (some true)) : base.faceHeat (base.replay potential) marked ≤ exactWord limit := by
  have checks := (check_cutoff_eq_some checked).mp rfl
  apply exp.marked_heat_le_of_cutoff_words hV levels distinct freeEndpoint steady firstHeat
    secondHeat baseTotal firstTotal secondTotal (p := p.val) (q := q.val)
  simpa only [WordInequalities, baseWord, firstWord, secondWord] using checks

end Max.BranchHeatProbe

/-- info: 'Max.BranchHeatProbe.Experiment.marked_heat_le_of_extracted_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbe.Experiment.marked_heat_le_of_extracted_cutoff
