import Navier.CheckpointCapture.Size

/-! The integer gate runs before the file reader allocates grid storage. -/

namespace Navier.CheckpointCapture

open Aeneas Aeneas.Std Result WP NavierCheckpointCapture framing

set_option autoImplicit false

theorem prefix_spec (magic version dim expected : U64) :
    framing.prefix magic version dim expected ⦃ r => r = .Ok () ↔
      magic = 743733069751602825#u64 ∧ version = 1#u64 ∧ dim = expected ⦄ := by
  simp only [framing.prefix, MAGIC, VERSION]
  split_ifs <;> simp_all
  exact ⟨UScalar.eq_of_val_eq (by assumption), UScalar.eq_of_val_eq (by assumption),
    UScalar.eq_of_val_eq (by assumption)⟩

private theorem low_bits (x : U64) (h : x &&& ~~~7#u64 = 0#u64) : x.val < 8 := by
  have mask : x.bv &&& ~~~(7 : BitVec 64) = 0 := congrArg UScalar.bv h
  have same : x.bv = x.bv &&& (7 : BitVec 64) := by
    calc
      x.bv = x.bv &&& ((7 : BitVec 64) ||| ~~~7) := by
        rw [BitVec.or_not_self, BitVec.and_allOnes]
      _ = _ := by rw [BitVec.and_or_distrib_left, mask]; exact BitVec.or_zero
  have eq := congrArg BitVec.toNat same
  rw [BitVec.toNat_and] at eq
  change x.val = x.val &&& (2 ^ 3 - 1) at eq
  rw [Nat.and_two_pow_sub_one_eq_mod] at eq
  exact eq.trans_lt (Nat.mod_lt _ (by decide))

/-- Only the low three bits are assigned. A source always has a scalar. -/
theorem fields_spec (fields : U64) :
    valid_fields fields = ok (decide (fields.val ∈ [0, 1, 2, 3, 5, 7])) := by
  by_cases small : fields.val < 8
  · have choices : fields = 0#u64 ∨ fields = 1#u64 ∨ fields = 2#u64 ∨ fields = 3#u64 ∨
        fields = 4#u64 ∨ fields = 5#u64 ∨ fields = 6#u64 ∨ fields = 7#u64 := by scalar_tac
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold valid_fields SCALAR BODY SOURCE <;> rfl
  · have reserved : fields &&& ~~~(SCALAR ||| BODY ||| SOURCE) ≠ 0#u64 := by
      unfold SCALAR BODY SOURCE
      exact fun h => small (low_bits fields h)
    have outside : fields.val ∉ [0, 1, 2, 3, 5, 7] := by simp; omega
    simp only [valid_fields, lift, bind_tc_ok, if_neg reserved, decide_eq_false outside]

/-- The size check uses the mathematical product, even on overflowing declarations. -/
theorem admission (f : Frame) (x y z maxCells maxHeld length : U64) :
    (do let n ← count x y z
        f.admit n maxCells maxHeld length) ⦃ r =>
      let n := x.val * y.val * z.val
      r = .Ok () ↔ n ≤ maxCells.val ∧ f.held.val ≤ maxHeld.val ∧
        byteCount f n = length.val ⦄ := by
  obtain ⟨c, call, hc⟩ := spec_imp_exists (count_spec x y z)
  rw [call]
  cases c with
  | none =>
    have lt : maxCells.val < x.val * y.val * z.val :=
      lt_of_le_of_lt (by show maxCells.val ≤ U128.max; scalar_tac) hc
    simp [Frame.admit, not_le.mpr lt]
  | some n =>
    change n.val = x.val * y.val * z.val at hc
    simp only [bind_tc_ok, Frame.admit, lift, ← hc]
    by_cases over : n > UScalar.cast .U128 maxCells
    · have tooMany : maxCells.val < n.val := by
        rw [← U64.cast_U128_val_eq maxCells]
        exact over
      simp [over, not_le.mpr tooMany]
    have fits : n.val ≤ maxCells.val := by
      rw [← U64.cast_U128_val_eq maxCells]
      exact le_of_not_gt over
    by_cases crowded : f.held > maxHeld
    · have tooMany : maxHeld.val < f.held.val := crowded
      simp [over, crowded, not_le.mpr tooMany]
    have held : f.held.val ≤ maxHeld.val := le_of_not_gt crowded
    have narrow : (UScalar.cast .U64 n).val = n.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt fits (by scalar_tac)
    obtain ⟨b, bytes, hb⟩ := spec_imp_exists (bytes_spec f (UScalar.cast .U64 n))
    rw [narrow] at hb
    simp only [if_neg over, if_neg crowded, bytes, bind_tc_ok, fits, held, true_and, ← hb]
    split_ifs with h
    · simp only [bne_iff_ne] at h
      have ne : b.val ≠ length.val := fun eq => h (UScalar.eq_of_val_eq
        (eq.trans (U64.cast_U128_val_eq length).symm))
      simp [ne]
    · simp only [bne_iff_ne, not_not] at h
      simp [h]

end Navier.CheckpointCapture
