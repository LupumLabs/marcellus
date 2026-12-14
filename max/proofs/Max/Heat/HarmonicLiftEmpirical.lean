import Max.Heat.HarmonicLiftTomography
import Mathlib.Data.Sym.Card

/-!
# Finite precision for empirical ladder laws

A histogram of d draws has atom masses on a grid of spacing 1/d. One linear
rational field can store it. Below half a grid step of uniform error, even
an arbitrary finite encoder needs a distinct state for each histogram.
At half a step two neighboring histograms can share their midpoint law.
-/

namespace Max.HarmonicLiftEmpirical

open Finset HarmonicLiftTomography
open ConditionalOutageReceipt (Law)

set_option autoImplicit false

abbrev Histogram (n d : ℕ) := Sym (Word n) d

variable {n d : ℕ}

/-- Samples are unordered and may repeat. -/
def empirical (hd : 0 < d) (x : Histogram n d) : Law (Word n) where
  mass w := ((x : Multiset (Word n)).count w : ℚ) / d
  nonneg _ := by positivity
  normalized := by
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum,
      Multiset.sum_count_eq_card (fun w _ => mem_univ w), Sym.card_coe]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr hd).ne'

theorem card_histogram (n d : ℕ) :
    Fintype.card (Histogram n d) = (2^n + d - 1).choose d := by
  rw [Sym.card_sym_eq_choose, card_word]

/-- The coefficients and field have unrestricted bit length. -/
theorem one_field (n : ℕ) (hd : 0 < d) :
    ∃ (L : (Word n → ℚ) →ₗ[ℚ] ℚ) (decode : ℚ → ℤ → ℤ → ℚ),
      ∀ (x : Histogram n d) g h, decode (L (empirical hd x).mass) g h =
        probability (empirical hd x) g h := by
  let S := (range (d + 1)).image fun i : ℕ => (i : ℚ) / d
  obtain ⟨L, decode, correct⟩ := finite_alphabet n S
  refine ⟨L, decode, fun x => correct _ fun w => ?_⟩
  have bound := Multiset.count_le_card w (x : Multiset (Word n))
  rw [Sym.card_coe] at bound
  exact mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le bound), rfl⟩

/-- The encoder sees the histogram before the two exterior edges are chosen. -/
def Achievable (n : ℕ) (hd : 0 < d) (S : Type*) (ε : ℚ) : Prop :=
  ∃ (encode : Histogram n d → S) (decode : S → ℤ → ℤ → ℚ),
    ∀ (x : Histogram n d) g h, Admissible n g h →
      |decode (encode x) g h - probability (empirical hd x) g h| ≤ ε

private theorem round_unique (hd : 0 < d) {a b : ℕ} {r ε : ℚ} (small : ε < 1 / (2 * d))
    (ha : |r - (a : ℚ) / d| ≤ ε) (hb : |r - (b : ℚ) / d| ≤ ε) : a = b := by
  have dp : 0 < (d : ℚ) := Nat.cast_pos.mpr hd
  have step : 2 * ε < 1 / d := by
    rw [lt_div_iff₀ dp]
    rw [lt_div_iff₀ (by positivity)] at small
    linarith
  have order (i j : ℕ) (gap : (i : ℚ) / d - (j : ℚ) / d ≤ 2 * ε) : i ≤ j := by
    have lt := gap.trans_lt step
    rw [← sub_div, div_lt_div_iff_of_pos_right dp] at lt
    have up : (i : ℚ) < ↑(j + 1) := by rw [Nat.cast_succ]; linarith
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp up)
  rw [abs_sub_le_iff] at ha hb
  exact le_antisymm (order a b (by linarith)) (order b a (by linarith))

/-- An arbitrary decoder accurate below the half step reveals every count. -/
theorem histogram_injective {S : Type*} (hd : 0 < d) {ε : ℚ} (small : ε < 1 / (2 * d))
    (encode : Histogram n d → S) (decode : S → ℤ → ℤ → ℚ)
    (accurate : ∀ (x : Histogram n d) g h, Admissible n g h →
      |decode (encode x) g h - probability (empirical hd x) g h| ≤ ε) :
    Function.Injective encode := by
  intro x y same
  apply Sym.ext
  apply Multiset.ext.mpr
  intro w
  obtain ⟨g, h, ok, read⟩ := probe w
  have hx := accurate x g h ok
  have hy := accurate y g h ok
  rw [same, read] at hx
  rw [read] at hy
  exact round_unique hd small hx hy

/-- Sharp finite-state budget for every error below half a grid step. -/
theorem state_count_iff (n : ℕ) (hd : 0 < d) (S : Type*) [Fintype S]
    {ε : ℚ} (lo : 0 ≤ ε) (small : ε < 1 / (2 * d)) :
    Achievable n hd S ε ↔ (2^n + d - 1).choose d ≤ Fintype.card S := by
  rw [← card_histogram]
  constructor
  · rintro ⟨encode, decode, accurate⟩
    exact Fintype.card_le_of_injective encode
      (histogram_injective hd small encode decode accurate)
  · intro enough
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enough
    let answer := fun x : Histogram n d => probability (empirical hd x)
    refine ⟨f, Function.extend f answer 0, fun x g h _ => ?_⟩
    rw [f.injective.extend_apply]
    simpa [answer] using lo

/-- Exact budget for a fixed number of bits, with arbitrary encoding. -/
theorem bits_iff (n bits : ℕ) (hd : 0 < d) {ε : ℚ}
    (lo : 0 ≤ ε) (small : ε < 1 / (2 * d)) :
    Achievable n hd (Fin bits → Bool) ε ↔ (2^n + d - 1).choose d ≤ 2^bits := by
  rw [state_count_iff n hd _ lo small, Fintype.card_pi_const, Fintype.card_bool]

private def midpoint (μ ν : Law (Word n)) : Law (Word n) where
  mass w := (μ.mass w + ν.mass w) / 2
  nonneg w := div_nonneg (add_nonneg (μ.nonneg w) (ν.nonneg w)) (by norm_num)
  normalized := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, μ.normalized, ν.normalized]
    norm_num

/-- Moving a single sample gives two different histograms within half a
grid step of a common reconstructed law. -/
private theorem neighbors (hn : 0 < n) (hd : 0 < d) :
    ∃ (x y : Histogram n d) (ρ : Law (Word n)), x ≠ y ∧
      (∀ w, |ρ.mass w - (empirical hd x).mass w| ≤ 1 / (2 * d)) ∧
      (∀ w, |ρ.mass w - (empirical hd y).mass w| ≤ 1 / (2 * d)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let a : Word n := fun _ => false
  let b : Word n := fun _ => true
  let s := Sym.replicate d a
  let x := Sym.cons a s
  let y := Sym.cons b s
  have ne : x ≠ y := by
    intro eq
    have same := (Sym.cons_inj_left _ _ _).mp eq
    exact Bool.false_ne_true (congrFun same ⟨0, hn⟩)
  have gap (w : Word n) :
      |(empirical hd x).mass w - (empirical hd y).mass w| ≤ 1 / ↑d.succ := by
    simp only [empirical, x, y, Sym.coe_cons, Multiset.count_cons, Nat.cast_add,
      ← sub_div, abs_div]
    rw [abs_of_pos (by positivity : 0 < (d.succ : ℚ)), div_le_div_iff_of_pos_right (by positivity)]
    split_ifs <;> norm_num
  refine ⟨x, y, midpoint (empirical hd x) (empirical hd y), ne, ?_, ?_⟩
  all_goals
    intro w
    have h := abs_le.mp (gap w)
    change |(_ + _) / 2 - _| ≤ _
    rw [abs_le, mul_comm (2 : ℚ), ← div_div]
    constructor <;> linarith

/-- With one state fewer than histograms, the half step is attainable by
decoding a single law for all attachments. -/
theorem merge_neighbors (hn : 0 < n) (hd : 0 < d) :
    ∃ (encode : Histogram n d → Fin ((2^n + d - 1).choose d - 1))
      (recover : Fin ((2^n + d - 1).choose d - 1) → Law (Word n)),
      ∀ (x : Histogram n d) g h, Admissible n g h →
        |probability (recover (encode x)) g h - probability (empirical hd x) g h| ≤
          1 / (2 * d) := by
  obtain ⟨x, y, ρ, ne, hx, hy⟩ := neighbors hn hd
  let A := {z : Histogram n d // z ≠ x}
  have size : Fintype.card A = (2^n + d - 1).choose d - 1 := by
    unfold A
    rw [Fintype.card_subtype_compl (fun z => z = x), card_histogram, Fintype.card_subtype_eq]
  let e := Fintype.equivFinOfCardEq size
  let pack (z : Histogram n d) : A := if h : z = x then ⟨y, ne.symm⟩ else ⟨z, h⟩
  let unpack (z : A) := if z.val = y then ρ else empirical hd z.val
  refine ⟨fun z => e (pack z), fun i => unpack (e.symm i), fun z => ?_⟩
  apply (probability_error_iff _ _ _).mpr
  intro w
  by_cases hz : z = x
  · subst z
    simpa [pack, unpack] using hx w
  · by_cases h : z = y
    · subst z
      simpa [pack, unpack, ne.symm] using hy w
    · simp [pack, unpack, hz, h]

/-- Exactly half a grid step is lost at the first missing state. -/
theorem minimax_error_iff (hn : 0 < n) (hd : 0 < d) (ε : ℚ) :
    Achievable n hd (Fin ((2^n + d - 1).choose d - 1)) ε ↔ 1 / (2 * d) ≤ ε := by
  constructor
  · rintro ⟨encode, decode, good⟩
    by_contra! small
    have le := Fintype.card_le_of_injective encode
      (histogram_injective hd small encode decode good)
    have pos : 0 < (2^n + d - 1).choose d := by
      rw [← card_histogram]
      exact Fintype.card_pos_iff.mpr ⟨Sym.replicate d (fun _ => false)⟩
    rw [card_histogram, Fintype.card_fin] at le
    omega
  · intro enough
    obtain ⟨encode, recover, good⟩ := merge_neighbors hn hd
    exact ⟨encode, fun u => probability (recover u), fun x g h ok => (good x g h ok).trans enough⟩

end Max.HarmonicLiftEmpirical
