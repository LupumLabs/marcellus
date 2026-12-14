import Navier.CyclicTail.Capture.Funs
import Navier.CyclicTail.PeakObligations

/-! Strict interpolation budgets for the squared weighted gain. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture
open hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

private theorem peak_mul (x y : U128) (hx : x.val ≤ 2 ^ 45) (hy : y.val ≤ 2 ^ 64) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  spec_imp_exists (U128.mul_spec (x := x) (y := y)
    ((Nat.mul_le_mul hx hy).trans (by rw [U128.max_eq]; decide)))

private theorem scale_floor {n : ℕ} (hn : 4 ≤ n) : 103849 ≤ 7500 * n * n :=
  (by decide : 103849 ≤ 7500 * 4 * 4).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn)

theorem check_peak_cell_exact (n : U16) (e b : U64) :
    check_peak_cell n e b = ok
      (if n.val < 4 then HomStatus.InvalidScale
       else if 7500 * n.val * n.val * e.val < (7500 * n.val * n.val - 103849) * b.val
         then HomStatus.Ok else HomStatus.BracketFailed) := by
  unfold check_peak_cell
  simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq]
  by_cases hn : n.val < 4
  · simp [hn]
  have upper : n.val ≤ 65535 := by have := U16.lt_succ_max n; omega
  have small : (UScalar.cast .U128 n).val ≤ 2 ^ 64 := by rw [U16.cast_U128_val_eq]; omega
  obtain ⟨i, hi, iv⟩ := peak_mul 7500#u128 _ (by decide) small
  rw [UScalar.ofNatCore_val_eq, U16.cast_U128_val_eq] at iv
  obtain ⟨s, hs, sv⟩ := peak_mul i _ (by omega) small
  rw [iv, U16.cast_U128_val_eq] at sv
  have bound : s.val ≤ 2 ^ 45 := by
    rw [sv]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 7500 upper) upper).trans (by decide)
  obtain ⟨p, hp, pv⟩ := peak_mul s (UScalar.cast .U128 e) bound
    (by rw [U64.cast_U128_val_eq]; have := U64.lt_succ_max e; omega)
  obtain ⟨d, hd, dv, _⟩ := spec_imp_exists (U128.sub_spec (x := s) (y := 103849#u128)
    (by rw [UScalar.ofNatCore_val_eq, sv]; exact scale_floor (le_of_not_gt hn)))
  rw [UScalar.ofNatCore_val_eq] at dv
  obtain ⟨q, hq, qv⟩ := peak_mul d (UScalar.cast .U128 b) (by omega)
    (by rw [U64.cast_U128_val_eq]; have := U64.lt_succ_max b; omega)
  simp only [hn, if_false, lift, bind_tc_ok, hi, hs, hp, hd, hq, pv, qv,
    dv, sv, U64.cast_U128_val_eq]
  split <;> rfl

theorem check_peak_cell_iff (n : U16) (e b : U64) :
    check_peak_cell n e b = ok HomStatus.Ok ↔
      4 ≤ n.val ∧ 7500 * n.val * n.val * e.val < (7500 * n.val * n.val - 103849) * b.val := by
  rw [check_peak_cell_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

namespace Lattice.Relaxation.Transient

theorem peak_cell_sound (n : U16) (e b : U64) (run : check_peak_cell n e b = ok HomStatus.Ok)
    {l r t c u : ℝ} (hu : 0 < u) (width : r - l ≤ 1 / (n.val : ℝ))
    (left : ‖weightedFlow l‖ ≤ c) (right : ‖weightedFlow r‖ ≤ c)
    (cap : c ^ 2 ≤ e.val * u) (ht : t ∈ Set.Icc l r) :
    ‖weightedFlow t‖ ^ 2 < b.val * u := by
  obtain ⟨hn, strict⟩ := (check_peak_cell_iff n e b).mp run
  have n4 : (4 : ℝ) ≤ n.val := by exact_mod_cast hn
  have pos : (0 : ℝ) < n.val := by linarith
  have sep : 7500 * (n.val : ℝ) * n.val * e.val <
      (7500 * (n.val : ℝ) * n.val - 103849) * b.val := by
    have cast := Nat.cast_lt (α := ℝ) |>.mpr strict
    rw [Nat.cast_mul _ b.val, Nat.cast_sub (scale_floor hn)] at cast
    push_cast at cast
    exact cast
  have lr := ht.1.trans ht.2
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr lr) width 2
  have small : (207698 / 1875 : ℝ) * (r - l) ^ 2 < 8 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (n.val : ℝ))
      (one_div_le_one_div_of_le (by norm_num) n4) 2
    linarith only [sq, h]
  refine lt_of_le_of_lt (cell_bound lr small left right ht) ?_
  rw [div_lt_iff₀ (by linarith : 0 < 1 - 207698 / 1875 * (r - l) ^ 2 / 8)]
  refine lt_of_le_of_lt cap (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (show 1 - 207698 / 1875 * (1 / (n.val : ℝ)) ^ 2 / 8 ≤ _
      by linarith only [sq]) (by positivity)))
  field_simp
  linarith only [sep]

/-- Reuse both old endpoints. Only the 71 strict interior caps are new. -/
theorem PeakNodes.refined (h : PeakNodes)
    (fine : ∀ i : ℕ, 188 < i → i < 260 → ‖weightedFlow (i / (800 : ℝ))‖ ≤ 101606 / 100000) :
    peak < 1016070992 / 1000000000 := by
  by_cases high : peakLower < peak
  case neg => exact (le_of_not_gt high).trans_lt (by norm_num [peakLower])
  obtain ⟨i, t, lo, hi, ht, eq⟩ := h.winning_cell high 4 (by decide)
  have nodes (j : ℕ) (a : 188 ≤ j) (b : j ≤ 260) :
      ‖weightedFlow (j / (800 : ℝ))‖ ≤ 101606 / 100000 := by
    rcases a.eq_or_lt with rfl | a
    · have bound := h.signed 47 (by decide) (by decide)
      norm_num at bound ⊢
      linarith
    rcases b.eq_or_lt with rfl | b
    · have bound := h.signed 65 (by decide) (by decide)
      norm_num at bound ⊢
      linarith
    exact fine j a b
  norm_num only [Nat.cast_ofNat, show (200 : ℝ) * 4 = 800 by norm_num] at ht
  have run : check_peak_cell 800#u16 1032377923600000000#u64 1032400260783864064#u64 =
      ok HomStatus.Ok := (check_peak_cell_iff _ _ _).mpr (by decide)
  have bound := peak_cell_sound _ _ _ run (u := 1 / 10 ^ 18) (by norm_num)
    (by simp only [UScalar.ofNatCore_val_eq, Nat.cast_ofNat]; push_cast; linarith)
    (nodes i (by omega) (by omega)) (nodes (i + 1) (by omega) (by omega))
    (by norm_num [UScalar.ofNatCore_val_eq]) ht
  rw [eq] at bound
  norm_num [UScalar.ofNatCore_val_eq] at bound
  by_contra! bad
  exact (pow_le_pow_left₀ (by norm_num) bad 2).not_gt (by norm_num; linarith)

/-- Combine independent upper and lower replays. -/
theorem cyclic_tail_round (h : PeakNodes) {d : ForwardData} (w : ForwardWitness d)
    (fine : ∀ i : ℕ, 188 < i → i < 260 → ‖weightedFlow (i / (800 : ℝ))‖ ≤ 101606 / 100000) :
    peakLower < peak ∧ peak < 1016070992 / 1000000000 ∧
      peak - peakLower < 98192 / 1000000000 ∧
      ∀ t a : ℝ, 0 ≤ t → |a| ≤ 20 →
        ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ = peak →
        |a| = 20 ∧ t ∈ Set.Ioo (47 / 200) (13 / 40) := by
  obtain ⟨lo, _, _, loc⟩ := h.enclosure w.lower
  have hi := h.refined fine
  exact ⟨lo, hi, by unfold peakLower; linarith only [hi], loc⟩

/-- The 71 interior observations serve both the refined cap and the missing
coarse nodes. The lower witness is independent of the mesh. -/
theorem cyclic_tail_reduced {d : ForwardData} (w : ForwardWitness d)
    (outer : ∀ i : ℕ, 36 ≤ i → i ≤ 109 → (i ≤ 47 ∨ 65 ≤ i) →
      ‖weightedFlow (i / (200 : ℝ))‖ ≤ 10157 / 10000)
    (late : ∀ i : ℕ, 22 ≤ i → i ≤ 27 → ‖weightedFlow (i / (40 : ℝ))‖ ≤ 2027 / 2000)
    (terminal : ‖weightedFlow (7 / 10)‖ ≤ 993 / 1000)
    (fine : ∀ i : ℕ, 188 < i → i < 260 → ‖weightedFlow (i / (800 : ℝ))‖ ≤ 101606 / 100000) :
    peakLower < peak ∧ peak < 1016070992 / 1000000000 ∧
      peak - peakLower < 98192 / 1000000000 ∧
      ∀ t a : ℝ, 0 ≤ t → |a| ≤ 20 →
        ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ = peak →
        |a| = 20 ∧ t ∈ Set.Ioo (47 / 200) (13 / 40) :=
  cyclic_tail_round (PeakNodes.of_refined_grid outer late terminal fine) w fine

end Lattice.Relaxation.Transient
end Navier.CyclicTail
