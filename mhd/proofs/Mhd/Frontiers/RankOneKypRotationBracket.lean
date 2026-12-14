import Mhd.Frontiers.RankOneKypRotation
import Mhd.Frontiers.RankOneKypRotationTail
import Mhd.Frontiers.RankOneKypOpening
import Mhd.Frontiers.RankOneKypCostSaturation

/-! Bracket the compatible storage coordinate inside the affine PSD slice. -/

namespace Mhd.RankOneKypRotation

open Matrix RankOneKypSparseLift RankOneKypCostSaturation RankOneKypRecoveryArcs
open RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypOuterProjection

noncomputable section

namespace Slice

variable (s : Slice)

def block14 (y r : ℝ) : Block :=
  ⟨4 * r * (s.Z - s.P) - 1, 2 * r * s.H, 7 / 5 - 4 * r * s.B, s.Z, -y⟩

def block23 (y r : ℝ) : Block :=
  ⟨4 * r * s.P - 1, 2 * r * s.K, 7 / 5 - 4 * r * (s.Z - s.B), s.V, -y⟩

def lifted (y r q : ℝ) : Prop :=
  ((s.block14 y r).matrix q).PosSemidef ∧ ((s.block23 y r).matrix q).PosSemidef

def admissible (y ρ q : ℝ) : Prop := s.lifted y 1 q ∧ s.lifted y ρ q

/-- Endpoints can coincide, including on a singular face. -/
structure Bracket (lo hi ρ q : ℝ) : Prop where
  nonneg : 0 ≤ lo
  ordered : lo ≤ hi
  low : s.residual lo ≤ 0
  high : 0 ≤ s.residual hi
  left : s.admissible lo ρ q
  right : s.admissible hi ρ q

def storage (x y : ℝ) : ScaledStorage := ⟨x, s.Z, s.V, -y⟩

def encode (w : ScaledStorage) (a b : ℝ) : Slice :=
  ⟨w.Z, w.V, a * w.X, -(b * w.T), b * w.Z - a * w.V + w.T, a * w.Z - b * w.V - w.X⟩

variable {s} {x y lo hi ρ q r a b : ℝ} {w : ScaledStorage}

theorem encode_compatible (hx : 0 < w.X) (ht : w.T < 0) :
    (encode w a b).Compatible w.X (-w.T) := by
  refine ⟨hx, neg_pos.mpr ht, ?_, ?_⟩ <;> simp only [linear, constant, slope, det, encode] <;> ring

theorem encode_lifted : (encode w a b).lifted (-w.T) r q ↔ w.lifted a b r q := by
  simp only [lifted, block14, block23, encode, ScaledStorage.lifted,
    ScaledStorage.block14, ScaledStorage.block23, neg_neg]
  ring_nf

/-- Invert the two cross terms, then use the compatibility equations for both products. -/
theorem Compatible.recover (hc : s.Compatible x y) (h : s.Valid) :
    ∃ a b, 0 < a ∧ 0 < b ∧ encode (s.storage x y) a b = s := by
  let a := (s.Z * x + s.linear y) / s.det
  let b := (s.Z * (y + s.H) + s.V * (x + s.K)) / s.det
  have hd := h.det_pos.ne'
  have hp : a * x = s.P := by
    dsimp [a]
    field_simp
    linarith only [hc.first]
  have hb : b * y = s.B := by
    dsimp [b]
    field_simp
    have he := hc.second
    unfold constant slope at he
    linarith only [he]
  refine ⟨a, b, pos_of_mul_pos_left (hp.symm ▸ h.left : 0 < a * x) hc.x_pos.le,
    pos_of_mul_pos_left (hb.symm ▸ h.right : 0 < b * y) hc.y_pos.le, ?_⟩
  have hh : b * s.Z - a * s.V - y = s.H := by
    dsimp [a, b]
    field_simp
    unfold linear det
    ring
  have hk : a * s.Z - b * s.V - x = s.K := by
    dsimp [a, b]
    field_simp
    unfold linear det
    ring
  simp only [encode, storage, hp, mul_neg, hb, neg_neg, ← sub_eq_add_neg, hh, hk]

private theorem lifted.mix {θ : ℝ} (hl : s.lifted lo r q) (hh : s.lifted hi r q)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : s.lifted ((1 - θ) * lo + θ * hi) r q := by
  constructor
  · convert (hl.1.smul (sub_nonneg.mpr h₁)).add (hh.1.smul h₀) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Block.matrix, block14, cons_val_two] <;> ring
  · convert (hl.2.smul (sub_nonneg.mpr h₁)).add (hh.2.smul h₀) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Block.matrix, block23, cons_val_two] <;> ring

theorem Bracket.sound (hb : s.Bracket lo hi ρ q) (h : s.Valid) (hc : s.Compatible x y) :
    s.admissible y ρ q := by
  have hl : lo ≤ y := le_of_not_gt fun hlt =>
    hb.low.not_gt (h.cross hc.y_pos.le hlt (hc.zero h).ge)
  have hu : y ≤ hi := le_of_not_gt fun hgt =>
    (hc.zero h).not_gt (h.cross (hb.nonneg.trans hb.ordered) hgt hb.high)
  rcases hb.ordered.eq_or_lt with he | ht
  · rw [le_antisymm hu (he ▸ hl : hi ≤ y)]
    exact hb.right
  let θ := (y - lo) / (hi - lo)
  have hd := sub_pos.mpr ht
  have h₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h₁ : θ ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hu _)
  have he : (1 - θ) * lo + θ * hi = y := by
    dsimp [θ]
    field_simp
    ring
  rw [← he]
  exact ⟨hb.left.1.mix hb.right.1 h₀ h₁, hb.left.2.mix hb.right.2 h₀ h₁⟩

theorem bracket_iff (h : s.Valid) :
    (∃ lo hi, s.Bracket lo hi ρ q) ↔ ∃ x y, s.Compatible x y ∧ s.admissible y ρ q := by
  constructor
  · rintro ⟨lo, hi, hb⟩
    obtain ⟨y, hc⟩ := h.exists_compatible
    exact ⟨_, _, hc, hb.sound h hc⟩
  · rintro ⟨x, y, hc, ha⟩
    exact ⟨y, y, hc.y_pos.le, le_rfl, (hc.zero h).le, (hc.zero h).ge, ha, ha⟩

theorem Bracket.feasible (hb : s.Bracket lo hi ρ q) (h : s.Valid)
    (hl : 1 ≤ ρ) (hu : ρ < 7 / 5) : ∃ w a b, Feasible w a b ρ q := by
  obtain ⟨y, hc⟩ := h.exists_compatible
  have ht := hb.sound h hc
  obtain ⟨a, b, _, _, he⟩ := hc.recover h
  let w := s.storage (s.rootX y) y
  have hf : (encode w a b).admissible (-w.T) ρ q := by
    rw [he]
    simpa only [w, storage, neg_neg] using ht
  exact ⟨w, a, b, hl, hu, encode_lifted.mp hf.1, encode_lifted.mp hf.2⟩

end Slice

private theorem folded_bracket {ρ C W a₀ b₀ : ℝ} {U} (hc : C < 245)
    (hf : TerminalFeasible U a₀ b₀ W ρ) (hj : 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ C) :
    let p := signFold (ofStorage U a₀ b₀ W ρ)
    ∃ s : Slice, s.Valid ∧ 0 < s.V ∧ s.V / s.Z = P p / Z p ∧
      ∃ lo hi, s.Bracket lo hi ρ (C / coefficient ρ) := by
  have h := outer_of_terminal hf
  let p := signFold (ofStorage U a₀ b₀ W ρ)
  have hp : OuterFeasible p := h.fold_feasible
  have hj' : p.cost ≤ C := hj
  have hv := RankOneKypTransverse.ratio_pos hp h.fold_A_pos h.fold_B_pos (hj'.trans_lt hc)
  have ht := RankOneKypRotationTail.transverse_lt hp (k := 1) zero_lt_one (by linarith)
  let w := ScaledStorage.encode p
  let s := Slice.encode w (a p) (b p)
  have hx : 0 < w.X := mul_pos hp.W_pos (hp.x_pos h.fold_A_pos)
  have hy : w.T < 0 := mul_neg_of_pos_of_neg hp.W_pos (hp.y_neg h.fold_B_pos)
  have hs : s.Valid :=
    ⟨by rw [one_mul] at ht; exact ht, mul_pos (hp.a_pos h.fold_A_pos) hx,
      neg_pos.mpr (mul_neg_of_pos_of_neg (hp.b_pos h.fold_B_pos) hy)⟩
  have hv' : 0 < s.V := (div_pos_iff_of_pos_right (mul_pos hp.W_pos hp.z_pos)).mp hv
  have ho : Feasible w (a p) (b p) p.ρ (p.W ^ 2) :=
    lift_outer hp (mul_div_cancel₀ _ hp.W_pos.ne').symm (mul_div_cancel₀ _ hp.W_pos.ne').symm
  have hq := saturate (C := C) ho (by rwa [← RankOneKypCostSaturation.cost_eq])
  exact ⟨s, hs, hv', rfl, (Slice.bracket_iff hs).mpr
    ⟨w.X, -w.T, Slice.encode_compatible hx hy,
      Slice.encode_lifted.mpr hq.first, Slice.encode_lifted.mpr hq.second⟩⟩

/-- At fixed ratio, exact feasibility below the signed boundary needs only positive V.
The two closed cuts certify the PSD conditions without evaluating the storage root. -/
theorem terminal_iff_bracket {ρ C : ℝ} (hc : C < 245) :
    (∃ U a b W, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ C) ↔
      1 ≤ ρ ∧ ρ < 7 / 5 ∧ ∃ s : Slice, s.Valid ∧ 0 < s.V ∧
        (C ≤ 231 → 1 / 12 < s.V / s.Z) ∧
        ∃ lo hi, s.Bracket lo hi ρ (C / coefficient ρ) := by
  constructor
  · rintro ⟨U, a₀, b₀, W, hf, hj⟩
    have h := outer_of_terminal hf
    obtain ⟨s, hs, hv, he, hb⟩ := folded_bracket hc hf hj
    refine ⟨hf.rho_lower, hf.rho_upper, s, hs, hv, ?_, hb⟩
    intro hcap
    rw [he]
    exact RankOneKypTransverse.ratio_lower h.fold_feasible h.fold_A_pos h.fold_B_pos (hj.trans hcap)
  · rintro ⟨hl, hu, s, hs, _, _, lo, hi, hb⟩
    obtain ⟨w, a, b, hf⟩ := hb.feasible hs hl hu
    refine ⟨_, _, _, _, hf.reconstruct, ?_⟩
    rw [RankOneKypCostSaturation.cost_eq, Real.sq_sqrt hf.scale_pos.le,
      mul_div_cancel₀ _ (coefficient_pos hl hu).ne']

/-- At the strict witness benchmark, both open ratio intervals are lossless. -/
theorem terminal_iff_localized {ρ C : ℝ} (hc : C ≤ 2293 / 10) :
    (∃ U a b W, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ C) ↔
      1 ≤ ρ ∧ ρ < 11 / 10 ∧ ∃ s : Slice, s.Valid ∧ 1 / 5 < s.V / s.Z ∧ s.V / s.Z < 7 / 15 ∧
        ∃ lo hi, s.Bracket lo hi ρ (C / coefficient ρ) := by
  have hlt : C < 245 := by linarith
  constructor
  · rintro ⟨U, a, b, W, hf, hj⟩
    have h := outer_of_terminal hf
    obtain ⟨s, hs, _, he, hb⟩ := folded_bracket hlt hf hj
    have hr := RankOneKypOpening.rho_lt_of_cost_le_229_3 h (hj.trans hc)
    have hv := RankOneKypOpening.ratio_bounds_of_cost_le_229_3 h.fold_feasible
      h.fold_A_pos h.fold_B_pos (hj.trans hc)
    exact ⟨hf.rho_lower, hr, s, hs, he.symm ▸ hv.1, he.symm ▸ hv.2, hb⟩
  · rintro ⟨hl, hu, s, hs, hv, _, hb⟩
    have hv' : 0 < s.V := (div_pos_iff_of_pos_right hs.z).mp (by linarith)
    exact (terminal_iff_bracket hlt).mpr ⟨hl, by linarith, s, hs, hv', fun _ => by linarith, hb⟩

end
end Mhd.RankOneKypRotation
