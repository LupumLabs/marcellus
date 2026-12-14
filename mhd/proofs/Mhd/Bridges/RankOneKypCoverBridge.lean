import Mhd.Bridges.RankOneKypCoverLeaves

/-! A successful preorder replay covers its entire closed root, even on cut faces. -/

namespace Mhd.RankOneKypCover

open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypCover.terminal_cover kernel
open RankOneKypWitnessArithmetic (bind_eq_ok)

set_option autoImplicit false

open RankOneKypCapped
open RankOneKypSparseLift RankOneKypThreshold RankOneKypLowerCertificates
open RankOneKypOuterProjection RankOneKypTailBounds RankOneKypRecoveryArcs

variable {c : Cell} {s : ScaledStorage} {a b ρ : ℝ} {nodes : Slice Node}

private theorem span_cover {u : Span} {r : ℝ} (hi : Contains u r) (cut : I16) :
    Contains {u with hi := cut} r ∨ Contains {u with lo := cut} r := by
  rcases le_total (10000 * r) (cut.val : ℝ) with hl | hh
  · exact .inl ⟨hi.1, hl⟩
  · exact .inr ⟨hh, hi.2⟩

private theorem children {low high : Cell} {d : Axis} {u : Span} {cut : I16}
    (hi : Inside c s a b ρ) (hd : axis c d = ok u)
    (hl : kernel.replace c d {u with hi := cut} = ok low)
    (hh : kernel.replace c d {u with lo := cut} = ok high) :
    Inside low s a b ρ ∨ Inside high s a b ρ := by
  cases d <;> cases hd <;> cases hl <;> cases hh
  · exact (span_cover hi.left cut).imp (fun h => {hi with left := h}) (fun h => {hi with left := h})
  · exact (span_cover hi.right cut).imp (fun h => {hi with right := h}) (fun h => {hi with right := h})
  · exact (span_cover hi.ratio cut).imp (fun h => {hi with ratio := h}) (fun h => {hi with ratio := h})
  · exact (span_cover hi.x cut).imp (fun h => {hi with x := h}) (fun h => {hi with x := h})
  · exact (span_cover hi.z cut).imp (fun h => {hi with z := h}) (fun h => {hi with z := h})
  · exact (span_cover hi.v cut).imp (fun h => {hi with v := h}) (fun h => {hi with v := h})
  · exact (span_cover hi.t cut).imp (fun h => {hi with t := h}) (fun h => {hi with t := h})

private theorem smaller {depth rest : U8} (h : depth - 1#u8 = ok rest) :
    rest.val < depth.val := by
  have he := UScalar.sub_equiv depth 1#u8
  rw [h] at he
  have : depth.val = rest.val + 1 := he.2.1
  omega

/-- Soundness of any accepted prefix. Both recursive calls consume the same depth budget. -/
private theorem visit_sound {c : Cell} {rules : Rules} {pos last : Usize} {depth : U8}
    (hp : Candidate rules.cap.val s a b ρ) (hi : Inside c s a b ρ)
    (h : visit c nodes pos depth rules = ok (.Ok last)) : False := by
  rw [visit] at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨node, _, h⟩ := bind_eq_ok h
  cases node with
  | Open => cases h
  | Split d cut =>
    dsimp only at h
    split at h
    · cases h
    obtain ⟨_, hd, h⟩ := bind_eq_ok h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, hl, h⟩ := bind_eq_ok h
    obtain ⟨_, hh, h⟩ := bind_eq_ok h
    obtain ⟨_, hdepth, h⟩ := bind_eq_ok h
    obtain ⟨r, hlow, h⟩ := bind_eq_ok h
    cases r with
    | Err => cases h
    | Ok index =>
      rcases children hi hd hl hh with hleft | hright
      · exact visit_sound hp hleft hlow
      · exact visit_sound hp hright h
  | Block14 e =>
    obtain ⟨flag, hf, h⟩ := bind_eq_ok h
    cases flag
    · cases h
    · exact block14_sound hp hi hf
  | Block23 e =>
    obtain ⟨flag, hf, h⟩ := bind_eq_ok h
    cases flag
    · cases h
    · exact block23_sound hp hi hf
  | Budget =>
    obtain ⟨flag, hf, h⟩ := bind_eq_ok h
    cases flag
    · cases h
    · exact budget_sound hp hi hf
  | Dual =>
    obtain ⟨flag, hf, h⟩ := bind_eq_ok h
    cases flag
    · cases h
    · exact dual_sound hp hi hf
termination_by depth.val
decreasing_by all_goals exact smaller hdepth

private theorem check_sound {rules : Rules} (h : kernel.check c nodes rules = ok (.Ok ()))
    (hi : Inside c s a b ρ) :
    ¬ Candidate rules.cap.val s a b ρ := by
  intro hp
  unfold kernel.check at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · dsimp only at h
    split at h
    · cases h
    obtain ⟨r, hv, h⟩ := bind_eq_ok h
    cases r with
    | Err => cases h
    | Ok => exact visit_sound hp hi hv
  · cases h

theorem excludes_candidate (h : verify_cell c nodes = ok (.Ok ())) (hi : Inside c s a b ρ) :
    ¬ Candidate 200 s a b ρ := by
  simpa using check_sound (rules := ⟨200#i128, false⟩) h hi

variable {cap : CostCap}

/-- The extracted constructor preserves the requested threshold. -/
theorem cost_cap_valid {n : U8} (h : cost_cap n = ok (some cap)) :
    cap.units.val = n.val ∧ 0 < n.val ∧ n.val ≤ 220 := by
  unfold cost_cap at h
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  simp [lift] at h
  subst cap
  exact ⟨UScalar.hcast_inBounds_spec .I128 n (by scalar_tac), by scalar_tac, by scalar_tac⟩

theorem excludes_candidate_at (h : verify_cell_at cap c nodes = ok (.Ok ()))
    (hi : Inside c s a b ρ) : ¬ Candidate cap.units.val s a b ρ :=
  check_sound (rules := ⟨cap.units, true⟩) h hi

variable {U : Matrix (Fin 4) (Fin 4) ℝ} {W t m : ℝ}

theorem terminal_cell (h : verify_cell c nodes = ok (.Ok ()))
    (hi : Inside c (ScaledStorage.encode (ofStorage U a b W ρ)) a b ρ)
    (hf : TerminalFeasible U a b W ρ) : 200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  by_contra! hc
  exact excludes_candidate h hi (candidate_of_outer (outer_of_terminal hf) rfl rfl hc)

theorem strict_cell (h : verify_cell c nodes = ok (.Ok ()))
    (hi : Inside c (ScaledStorage.encode (ofStorage U a b W ρ)) a b ρ)
    (hf : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  by_contra! hc
  exact excludes_candidate h hi (candidate_of_outer (outer_of_strict hf) rfl rfl hc)

theorem terminal_cell_at (h : verify_cell_at cap c nodes = ok (.Ok ()))
    (hi : Inside c (ScaledStorage.encode (ofStorage U a b W ρ)) a b ρ)
    (hf : TerminalFeasible U a b W ρ) : (cap.units.val : ℝ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  by_contra! hc
  exact excludes_candidate_at h hi (candidate_of_outer (outer_of_terminal hf) rfl rfl hc)

theorem strict_cell_at (h : verify_cell_at cap c nodes = ok (.Ok ()))
    (hi : Inside c (ScaledStorage.encode (ofStorage U a b W ρ)) a b ρ)
    (hf : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    (cap.units.val : ℝ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  by_contra! hc
  exact excludes_candidate_at h hi (candidate_of_outer (outer_of_strict hf) rfl rfl hc)

open RankOneKypFiniteSearch

/-- In particular the left endpoint is rounded down and the ratio ceiling up. -/
theorem inside_search (hb : SearchBox s a b ρ) : Inside SEARCH s a b ρ := by
  obtain ⟨ha, hb, hr, hx, hz, hv, ht⟩ := hb
  have hu : ρ ≤ 7 / 5 := hr.2.trans (by norm_num [ratioCap, frequencyCap])
  constructor <;> norm_num [SEARCH, Contains] <;> constructor
  all_goals linarith only [ha.1, ha.2, hb.1, hb.2, hr.1, hu, hx.1, hx.2,
    hz.1, hz.2, hv.1, hv.2, ht.1, ht.2]

theorem outer_global {p : ReducedPoint} (h : verify_global nodes = ok (.Ok ()))
    (hf : OuterFeasible p) : 200 < p.cost := by
  by_contra! hc
  have folded := hf.fold_feasible
  have hj : (signFold p).cost ≤ 200 := hc
  have hi := inside_search (search_box folded hf.fold_A_pos hf.fold_B_pos hj)
  exact excludes_candidate h hi (candidate_of_outer folded
    (mul_div_cancel₀ _ folded.W_pos.ne').symm (mul_div_cancel₀ _ folded.W_pos.ne').symm hj)

theorem terminal_global (h : verify_global nodes = ok (.Ok ()))
    (hf : TerminalFeasible U a b W ρ) : 200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  outer_global h (outer_of_terminal hf)

theorem strict_global (h : verify_global nodes = ok (.Ok ()))
    (hf : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  outer_global h (outer_of_strict hf)

theorem inside_cap_search (hb : CapBox s a b ρ) : Inside CAP_SEARCH s a b ρ := by
  obtain ⟨ha, hb, hr, hx, hz, hv, ht⟩ := hb
  have hu : ρ ≤ 7 / 5 := hr.2.trans (by norm_num [ratioCap, frequencyCap])
  constructor <;> norm_num [CAP_SEARCH, Contains] <;> constructor
  all_goals linarith only [ha.1, ha.2, hb.1, hb.2, hr.1, hu, hx.1, hx.2,
    hz.1, hz.2, hv.1, hv.2, ht.1, ht.2]

theorem outer_global_at {p : ReducedPoint} (hmax : (cap.units.val : ℝ) ≤ 220)
    (h : verify_global_at cap nodes = ok (.Ok ()))
    (hf : OuterFeasible p) : (cap.units.val : ℝ) < p.cost := by
  by_contra! hc
  have folded := hf.fold_feasible
  have hj : (signFold p).cost ≤ (cap.units.val : ℝ) := hc
  have hi := inside_cap_search (cap_box folded hf.fold_A_pos hf.fold_B_pos (hj.trans hmax))
  exact excludes_candidate_at h hi (candidate_of_outer folded
    (mul_div_cancel₀ _ folded.W_pos.ne').symm (mul_div_cancel₀ _ folded.W_pos.ne').symm hj)

theorem terminal_global_at (hmax : (cap.units.val : ℝ) ≤ 220)
    (h : verify_global_at cap nodes = ok (.Ok ()))
    (hf : TerminalFeasible U a b W ρ) : (cap.units.val : ℝ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  outer_global_at hmax h (outer_of_terminal hf)

theorem strict_global_at (hmax : (cap.units.val : ℝ) ≤ 220)
    (h : verify_global_at cap nodes = ok (.Ok ()))
    (hf : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    (cap.units.val : ℝ) < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  outer_global_at hmax h (outer_of_strict hf)

/-- End-to-end statement in the original unsigned units, including cap validation. -/
theorem validated_global {n : U8} {p : ReducedPoint} (hc : cost_cap n = ok (some cap))
    (h : verify_global_at cap nodes = ok (.Ok ())) (hf : OuterFeasible p) :
    (n.val : ℝ) < p.cost := by
  obtain ⟨he, _, hu⟩ := cost_cap_valid hc
  have hmax : (cap.units.val : ℝ) ≤ 220 := by rw [he]; exact_mod_cast hu
  simpa only [he, Int.cast_natCast] using outer_global_at hmax h hf

end Mhd.RankOneKypCover
