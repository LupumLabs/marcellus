import Navier.StepSignificandCapture.Funs
import Navier.StepReciprocalCapture.Floor

/-! A normalized integer ceiling, including a carry across a power of two. -/

namespace Navier.StepSignificandCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false

theorem one : significand.ONE = ok 4503599627370496#u64 := by unfold significand.ONE; rfl
theorem bias : significand.BIAS = ok 4602678819172646912#u64 := by unfold significand.BIAS significand.ONE; rfl

/-- The spacing just below a power of two is half that just above it. -/
noncomputable def preceding (m : ℕ) (e : ℤ) : ℝ :=
  rate m e - 2 ^ (e - if m = bit then 53 else 52)

def Ceiling (x : ℝ) (s : U64) (e : ℤ) : Prop :=
  ∃ m, Normal s m ∧ preceding m e < x ∧ x ≤ rate m e

theorem Ceiling.bound {x : ℝ} {s : U64} {e : ℤ} (h : Ceiling x s e) :
    x ≤ seconds s * 2 ^ e := by
  obtain ⟨m, norm, _, le⟩ := h
  rwa [← normal_value s m norm]

private theorem rounded (n d : ℕ) (pos : 0 < d)
    (lo : bit * d ≤ n) (hi : n < 2 * bit * d) :
    let q := (n - 1) / d + 1
    bit ≤ q ∧ q ≤ 2 * bit ∧ (q - 1) * d < n ∧ n ≤ q * d := by
  have nz : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by decide) pos) lo
  have lower := Nat.div_mul_le_self (n - 1) d
  have upper := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((n - 1) / d))
  change n - 1 < ((n - 1) / d + 1) * d at upper
  have lim := (Nat.div_lt_iff_lt_mul pos).mpr (show n - 1 < 2 * bit * d by omega)
  have enough : bit ≤ (n - 1) / d + 1 :=
    Nat.le_of_mul_le_mul_right (lo.trans (by omega)) pos
  dsimp only
  rw [Nat.add_sub_cancel]
  omega

private theorem execute (n d : U128) (pos : 0 < d.val)
    (lo : bit * d.val ≤ n.val) (hi : n.val < 2 * bit * d.val) :
    ∃ a b c, n - 1#u128 = ok a ∧ a / d = ok b ∧ b + 1#u128 = ok c ∧
      (UScalar.cast .U64 c).val = (n.val - 1) / d.val + 1 := by
  have nz : 0 < n.val := lt_of_lt_of_le (Nat.mul_pos (by decide) pos) lo
  obtain ⟨a, sub, ha, _⟩ := spec_imp_exists
    (U128.sub_spec (x := n) (y := 1#u128) nz)
  change a.val = n.val - 1 at ha
  obtain ⟨b, divide, hb⟩ := spec_imp_exists (U128.div_spec a (y := d) pos.ne')
  rw [ha] at hb
  have bound := (rounded n.val d.val pos lo hi).2.1
  obtain ⟨c, add, hc⟩ := spec_imp_exists
    (U128.add_spec (x := b) (y := 1#u128) (by unfold bit at bound; scalar_tac))
  change c.val = b.val + 1 at hc
  have cast := UScalar.cast_inBounds_spec .U64 c (by unfold bit at bound; scalar_tac)
  exact ⟨a, b, c, sub, divide, add, by simpa only [lift, spec_ok, hc, hb] using cast⟩

private theorem bracket (n d q : ℕ) (pos : 0 < d)
    (lo : bit * d ≤ n) (prev : (q - 1) * d < n) (top : n ≤ q * d) :
    (bit : ℝ) ≤ (n : ℝ) / d ∧ (q : ℝ) - 1 < (n : ℝ) / d ∧ (n : ℝ) / d ≤ q := by
  have h : 0 < (d : ℝ) := by exact_mod_cast pos
  have low : ((q - 1 : ℕ) : ℝ) < (n : ℝ) / d :=
    (lt_div_iff₀ h).mpr (by exact_mod_cast prev)
  refine ⟨(le_div_iff₀ h).mpr (by exact_mod_cast lo), ?_,
    (div_le_iff₀ h).mpr (by exact_mod_cast top)⟩
  have qpos : 1 ≤ q := by
    have := Nat.le_of_mul_le_mul_right (lo.trans top) pos
    unfold bit at this
    omega
  rwa [Nat.cast_sub qpos, Nat.cast_one] at low

private theorem no_carry (s : U64) (q : ℕ) (norm : Normal s q)
    (x : ℝ) (lo : (bit : ℝ) ≤ x) (bot : (q : ℝ) - 1 < x) (top : x ≤ q) (e : ℤ) :
    Ceiling (x * 2 ^ (e - 52)) s e := by
  have pow : (0:ℝ) < 2 ^ (e - 52) := zpow_pos (by norm_num) _
  refine ⟨q, norm, ?_, mul_le_mul_of_nonneg_right top pow.le⟩
  unfold preceding rate
  split
  · rename_i h
    rw [h]
    exact lt_of_lt_of_le (sub_lt_self _ (zpow_pos (by norm_num) _)) (mul_le_mul_of_nonneg_right lo pow.le)
  · simpa only [sub_mul, one_mul] using mul_lt_mul_of_pos_right bot pow

private theorem carry (s : U64) (norm : Normal s bit)
    (x : ℝ) (bot : ((2 * bit : ℕ) : ℝ) - 1 < x) (top : x ≤ ((2 * bit : ℕ) : ℝ)) (e : ℤ) :
    Ceiling (x * 2 ^ (e - 52)) s (e + 1) := by
  have pow : (0:ℝ) < 2 ^ (e - 52) := zpow_pos (by norm_num) _
  have eq : rate bit (e + 1) = ((2 * bit : ℕ) : ℝ) * 2 ^ (e - 52) := by
    rw [rate, show e + 1 - 52 = e - 52 + 1 by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  refine ⟨bit, norm, ?_, eq ▸ mul_le_mul_of_nonneg_right top pow.le⟩
  rw [preceding, if_pos rfl, eq, show e + 1 - 53 = e - 52 by omega]
  simpa only [sub_mul, one_mul] using mul_lt_mul_of_pos_right bot pow
theorem upper_spec (n d : U128) (shift : I32) (small : shift.val ≤ 1)
    (pos : 0 < d.val) (lo : bit * d.val ≤ n.val) (hi : n.val < 2 * bit * d.val) :
    significand.upper n d shift ⦃ p =>
      shift.val ≤ p.2.val ∧ p.2.val ≤ shift.val + 1 ∧
      ∀ e : ℤ, Ceiling (((n.val : ℝ) / d.val) * 2 ^ (e + shift.val - 52))
        p.1 (e + p.2.val) ⦄ := by
  obtain ⟨a, b, c, sub, divide, add, cast⟩ := execute n d pos lo hi
  let q := UScalar.cast .U64 c
  have bounds := rounded n.val d.val pos lo hi
  dsimp only at bounds
  rw [← cast] at bounds
  obtain ⟨min, max, prev, top⟩ := bounds
  obtain ⟨left, bot, upper⟩ := bracket n.val d.val q.val pos lo prev top
  have twice : 2#u64 * 4503599627370496#u64 = ok 9007199254740992#u64 := by rfl
  simp only [significand.upper, sub, divide, add, lift, one, twice, bias, bind_tc_ok]
  by_cases endpt : q = 9007199254740992#u64
  · have norm : Normal 4607182418800017408#u64 bit := by constructor <;> decide
    have single : 4602678819172646912#u64 + 4503599627370496#u64 =
        ok 4607182418800017408#u64 := by rfl
    obtain ⟨u, plus, hu⟩ := spec_imp_exists
      (I32.add_spec (x := shift) (y := 1#i32) (by scalar_tac) (by scalar_tac))
    change u.val = shift.val + 1 at hu
    rw [if_pos endpt]
    simp only [single, plus, bind_tc_ok, spec_ok, hu]
    refine ⟨by omega, le_rfl, fun e => ?_⟩
    rw [← add_assoc]
    rw [show q.val = 2 * bit by rw [endpt]; rfl] at bot upper
    exact carry _ norm _ bot upper _
  · have strict : q.val < 2 * bit := by
      change q.val ≤ 2 * bit at max
      unfold bit at *
      scalar_tac
    obtain ⟨s, plus, hs⟩ := spec_imp_exists (U64.add_spec
      (x := 4602678819172646912#u64) (y := q) (by unfold bit at strict; scalar_tac))
    have norm : Normal s q.val := ⟨min, strict, hs⟩
    rw [if_neg endpt, plus]
    simp only [bind_tc_ok, spec_ok]
    exact ⟨le_rfl, by omega, fun _ => no_carry s _ norm _ left bot upper _⟩
end Navier.StepSignificandCapture
