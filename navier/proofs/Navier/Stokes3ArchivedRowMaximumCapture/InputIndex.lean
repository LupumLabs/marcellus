import Navier.Stokes3ArchivedRowMaximumCapture.Funs
import Navier.Stokes3MixedCoreCapture.FixtureOperands

/-! The emitted flat box index is the inverse of the X, Y, Z coordinate rank. -/

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core (HALF_WIDTHS)

set_option autoImplicit false

private theorem y_count : mixed_core.Y_COUNT = ok 19#i32 := by
  unfold mixed_core.Y_COUNT HALF_WIDTHS
  with_unfolding_all rfl

private theorem z_count : mixed_core.Z_COUNT = ok 31#i32 := by
  unfold mixed_core.Z_COUNT HALF_WIDTHS
  with_unfolding_all rfl

theorem box_points : mixed_core.BOX_POINTS = ok 7657#i32 := by
  unfold mixed_core.BOX_POINTS HALF_WIDTHS
  rw [y_count, z_count]
  with_unfolding_all rfl

private theorem sub_small (x y : I32) (lo : -10000 ≤ x.val - y.val)
    (hi : x.val - y.val ≤ 10000) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val :=
  spec_imp_exists (I32.sub_spec (by norm_num [I32.min_eq]; omega) (by norm_num [I32.max_eq]; omega))

private theorem div_nonneg_word (x y : I32) (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    ∃ z, x / y = ok z ∧ z.val = x.val / y.val := by
  obtain ⟨z, call, value⟩ := IScalar.div_spec (x := x) (y := y) hy.ne' (by omega)
  exact ⟨z, call, value.trans (Int.tdiv_eq_ediv_of_nonneg hx)⟩

private theorem rem_nonneg_word (x y : I32) (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    ∃ z, x % y = ok z ∧ z.val = x.val % y.val := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I32.rem_spec x (y := y) hy.ne')
  exact ⟨z, call, value.trans (Int.tmod_eq_emod_of_nonneg hx)⟩

/-- The actual emitted index decoder returns the signed coordinate words in the original
X-major, Z-fastest order throughout the full finite source range. -/
theorem input_at_returns (k : I32) (lower : 0 ≤ k.val) (upper : k.val < 7657) :
    ∃ a : ModeWords, mixed_core.input_at k = ok a ∧
      modeOfWords a = ![k.val / 589 - 6, k.val / 31 % 19 - 9, k.val % 31 - 15] := by
  have h0 : Array.index_usize HALF_WIDTHS 0#usize = ok 6#i32 := by
    unfold HALF_WIDTHS
    with_unfolding_all rfl
  have h1 : Array.index_usize HALF_WIDTHS 1#usize = ok 9#i32 := by
    unfold HALF_WIDTHS
    with_unfolding_all rfl
  have h2 : Array.index_usize HALF_WIDTHS 2#usize = ok 15#i32 := by
    unfold HALF_WIDTHS
    with_unfolding_all rfl
  have yz : 19#i32 * 31#i32 = ok 589#i32 := by with_unfolding_all rfl
  obtain ⟨cx, cxCall, cxValue⟩ := div_nonneg_word k 589#i32 lower (by decide)
  change cx.val = k.val / 589 at cxValue
  obtain ⟨x, xCall, xValue⟩ := sub_small cx 6#i32
    (by change -10000 ≤ cx.val - 6; omega) (by change cx.val - 6 ≤ 10000; omega)
  obtain ⟨quotient, qCall, qValue⟩ := div_nonneg_word k 31#i32 lower (by decide)
  change quotient.val = k.val / 31 at qValue
  obtain ⟨cy, cyCall, cyValue⟩ := rem_nonneg_word quotient 19#i32 (by omega) (by decide)
  change cy.val = quotient.val % 19 at cyValue
  obtain ⟨y, yCall, yValue⟩ := sub_small cy 9#i32
    (by change -10000 ≤ cy.val - 9; omega) (by change cy.val - 9 ≤ 10000; omega)
  obtain ⟨cz, czCall, czValue⟩ := rem_nonneg_word k 31#i32 lower (by decide)
  change cz.val = k.val % 31 at czValue
  obtain ⟨z, zCall, zValue⟩ := sub_small cz 15#i32
    (by change -10000 ≤ cz.val - 15; omega) (by change cz.val - 15 ≤ 10000; omega)
  refine ⟨Array.make 3#usize [x, y, z], ?_, ?_⟩
  · simp only [mixed_core.input_at, h0, h1, h2, y_count, z_count, yz, cxCall, xCall, qCall,
      cyCall, yCall, czCall, zCall, bind_tc_ok]
  · funext j
    fin_cases j
    · change x.val = k.val / 589 - 6
      exact xValue.trans (by rw [cxValue]; rfl)
    · change y.val = k.val / 31 % 19 - 9
      exact yValue.trans (by rw [cyValue, qValue]; rfl)
    · change z.val = k.val % 31 - 15
      exact zValue.trans (by rw [czValue]; rfl)

private def boxRank (j : Mode) : ℤ := 589 * (j 0 + 6) + 31 * (j 1 + 9) + (j 2 + 15)

private theorem box_rank (j : Mode) (inside : InBox SharpNormal.fixtureBox j) :
    0 ≤ boxRank j ∧ boxRank j < 7657 ∧
      ![boxRank j / 589 - 6, boxRank j / 31 % 19 - 9, boxRank j % 31 - 15] = j := by
  have ⟨xl, xu⟩ := abs_le.mp (inside 0)
  have ⟨yl, yu⟩ := abs_le.mp (inside 1)
  have ⟨zl, zu⟩ := abs_le.mp (inside 2)
  change -6 ≤ j 0 at xl
  change j 0 ≤ 6 at xu
  change -9 ≤ j 1 at yl
  change j 1 ≤ 9 at yu
  change -15 ≤ j 2 at zl
  change j 2 ≤ 15 at zu
  have xmin : 0 ≤ j 0 + 6 := by omega
  have ymin : 0 ≤ j 1 + 9 := by omega
  have zmin : 0 ≤ j 2 + 15 := by omega
  have ymax : j 1 + 9 < 19 := by omega
  have zmax : j 2 + 15 < 31 := by omega
  have tail : 0 ≤ 31 * (j 1 + 9) + (j 2 + 15) ∧
      31 * (j 1 + 9) + (j 2 + 15) < 589 := by omega
  have rankLo : 0 ≤ boxRank j := by dsimp [boxRank]; omega
  have rankHi : boxRank j < 7657 := by dsimp [boxRank]; omega
  refine ⟨rankLo, rankHi, ?_⟩
  have divX : boxRank j / 589 = j 0 + 6 := by unfold boxRank; omega
  have divY : boxRank j / 31 = (j 0 + 6) * 19 + (j 1 + 9) := by unfold boxRank; omega
  have remY : boxRank j / 31 % 19 = j 1 + 9 := by rw [divY]; omega
  have remZ : boxRank j % 31 = j 2 + 15 := by unfold boxRank; omega
  funext i
  fin_cases i
  · change boxRank j / 589 - 6 = j 0
    omega
  · change boxRank j / 31 % 19 - 9 = j 1
    omega
  · change boxRank j % 31 - 15 = j 2
    omega

/-- Every analytic near candidate is produced by the actual decoder at a visited index. -/
theorem near_has_index (j : Mode) (member : j ∈ SharpNormal.candidateInputs) :
    ∃ (k : I32) (a : ModeWords), 0 ≤ k.val ∧ k.val < 7657 ∧
      mixed_core.input_at k = ok a ∧ modeOfWords a = j := by
  have box : InBox SharpNormal.fixtureBox j :=
    SharpNormal.mem_coordinateBox.mp (List.mem_filter.mp member).1
  obtain ⟨low, high, back⟩ := box_rank j box
  have fits : -(2 : ℤ) ^ (IScalarTy.I32.numBits - 1) ≤ boxRank j ∧
      boxRank j < 2 ^ (IScalarTy.I32.numBits - 1) := by
    norm_num [IScalarTy.numBits]
    omega
  let k := I32.ofIntCore (boxRank j) fits
  have value : k.val = boxRank j := I32.ofInt_val_eq fits
  obtain ⟨row, call, words⟩ := input_at_returns k (value ▸ low) (value ▸ high)
  exact ⟨k, row, value ▸ low, value ▸ high, call, by rwa [words, value]⟩

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.input_at_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.input_at_returns

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.near_has_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.near_has_index
