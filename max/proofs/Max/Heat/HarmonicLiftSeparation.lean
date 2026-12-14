import Max.Heat.TerminalLiftLattice
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Terminal response and the arithmetic of harmonic extension

A word of length n describes a passive ladder with terminals X, Y, Z and n free
potentials. Each step inserts a new node U, and the rest of the ladder is attached
to U, Y, Z. Conductances of parallel edges add. A zero conductance omits the edge.

Eliminating the free nodes gives the same response triangle for every word of a
given length. Even the least common denominator of the free potentials for each
binary drive is independent of the word. A mixed drive distinguishes any two
words by existence of a dyadic harmonic lift. The model below defines the original
edge sums recursively, without assuming the result of elimination.

For a step with digit b in {1, 3}, attach X to U with conductance 5. On the
Y side add conductances 3 − b from X and 5b − 3 from U. On the Z side use
4 − b in place of b. The empty word connects X to each rail with conductance 3.
The reduced equation gives U = (X + bY + (4 − b)Z) / 5. Thus the digits encode
one congruence modulo 5^n, even though they disappear from the response.

The two positive edges in `exterior_selects` make a single binary drive enough
to distinguish words. The resulting `exterior_summary_card` concerns exact
summaries reused across all such attachments at a fixed length. The one-step
`Control` also checks the original circuit and its row-bound replay.
-/

namespace Max.HarmonicLiftSeparation

set_option autoImplicit false

/-- A digit and the digit for the complementary rail sum to four. -/
def digit (t : Bool) : ℤ := if t then 3 else 1

theorem conductances (t : Bool) :
    0 ≤ 3 - digit t ∧ 0 < 5 * digit t - 3 ∧ digit t + digit (!t) = 4 := by
  cases t <;> decide

/-- The free voltages, one per step in the given order. -/
def State : List Bool → Type
  | [] => Unit
  | _ :: w => ℚ × State w

/-- The contribution of one rail to the step's dissipated power. -/
def railHeat (t : Bool) (x u y : ℚ) : ℚ :=
  (3 - digit t) * (x - y)^2 + (5 * digit t - 3) * (u - y)^2

/-- Sum of conductance times squared drop on every edge. -/
def heat : (w : List Bool) → ℚ → ℚ → ℚ → State w → ℚ
  | [], x, y, z, _ => 3 * (x - y)^2 + 3 * (x - z)^2
  | t :: w, x, y, z, s =>
    5 * (x - s.1)^2 + railHeat t x s.1 y + railHeat (!t) x s.1 z +
      heat w s.1 y z s.2

/-- Current entering the two new edges at a rail. -/
def railCurrent (t : Bool) (x u y : ℚ) : ℚ :=
  (3 - digit t) * (y - x) + (5 * digit t - 3) * (y - u)

/-- The three terminal outflows evaluated on the original edges. -/
def current : (w : List Bool) → ℚ → ℚ → ℚ → State w → ℚ × ℚ × ℚ
  | [], x, y, z, _ => (3 * (x - y) + 3 * (x - z), 3 * (y - x), 3 * (z - x))
  | t :: w, x, y, z, s =>
    (5 * (x - s.1) + (3 - digit t) * (x - y) + (3 - digit (!t)) * (x - z),
      railCurrent t x s.1 y + (current w s.1 y z s.2).2.1,
      railCurrent (!t) x s.1 z + (current w s.1 y z s.2).2.2)

/-- Kirchhoff balance at each new node uses the actual first port of its child. -/
def Balanced : (w : List Bool) → ℚ → ℚ → ℚ → State w → Prop
  | [], _, _, _, _ => True
  | t :: w, x, y, z, s =>
    Balanced w s.1 y z s.2 ∧
      5 * (s.1 - x) + (5 * digit t - 3) * (s.1 - y) +
        (5 * digit (!t) - 3) * (s.1 - z) + (current w s.1 y z s.2).1 = 0

def next (t : Bool) (x y z : ℚ) : ℚ :=
  (x + digit t * y + digit (!t) * z) / 5

def harmonic : (w : List Bool) → ℚ → ℚ → ℚ → State w
  | [], _, _, _ => ()
  | t :: w, x, y, z => (next t x y z, harmonic w (next t x y z) y z)

/-- The response triangle has conductances 3, 3, and 3n. -/
def response (n : ℕ) (x y z : ℚ) : ℚ × ℚ × ℚ :=
  (3 * (x - y) + 3 * (x - z), 3 * (y - x) + 3 * n * (y - z),
    3 * (z - x) + 3 * n * (z - y))

theorem current_harmonic (w : List Bool) (x y z : ℚ) :
    current w x y z (harmonic w x y z) = response w.length x y z := by
  induction w generalizing x with
  | nil => simp [current, response]
  | cons t w ih =>
    simp only [harmonic, current, ih, response, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases t <;> simp [next, digit, railCurrent] <;> constructor
    all_goals (try constructor) <;> ring

theorem balanced_iff (w : List Bool) (x y z : ℚ) (s : State w) :
    Balanced w x y z s ↔ s = harmonic w x y z := by
  induction w generalizing x with
  | nil => exact iff_of_true trivial (Subsingleton.elim (α := Unit) _ _)
  | cons t w ih =>
    obtain ⟨u, r⟩ := (s : ℚ × State w)
    rw [Balanced, ih, harmonic]
    change (r = harmonic w u y z ∧
      5 * (u - x) + (5 * digit t - 3) * (u - y) +
        (5 * digit (!t) - 3) * (u - z) + (current w u y z r).1 = 0) ↔
      (u, r) = (next t x y z, harmonic w (next t x y z) y z)
    constructor
    · rintro ⟨rfl, h⟩
      rw [current_harmonic, response] at h
      have hu : u = next t x y z := by
        cases t <;> simp [digit, next] at h ⊢ <;> linarith
      rw [hu]
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨rfl, ?_⟩
      rw [current_harmonic, response]
      cases t <;> simp [next, digit] <;> ring

def reducedHeat (n : ℕ) (x y z : ℚ) : ℚ :=
  3 * (x - y)^2 + 3 * (x - z)^2 + 3 * n * (y - z)^2

/-- Elimination leaves a nonnegative square at the current node and all the
remaining losses at their actual input voltage. -/
theorem heat_step (t : Bool) (w : List Bool) (x y z u : ℚ) (r : State w) :
    heat (t :: w) x y z (u, r) - reducedHeat (t :: w).length x y z =
      25 * (u - next t x y z)^2 + (heat w u y z r - reducedHeat w.length u y z) := by
  cases t <;> simp [heat, reducedHeat, railHeat, next, digit] <;> ring

theorem heat_minimum (w : List Bool) (x y z : ℚ) (s : State w) :
    reducedHeat w.length x y z ≤ heat w x y z s ∧
    (heat w x y z s = reducedHeat w.length x y z ↔ Balanced w x y z s) := by
  rw [balanced_iff]
  induction w generalizing x with
  | nil =>
    obtain ⟨⟩ := (s : Unit)
    simp [heat, reducedHeat, harmonic]
  | cons t w ih =>
    obtain ⟨u, r⟩ := (s : ℚ × State w)
    obtain ⟨hl, he⟩ := ih u r
    rw [← sub_nonneg, ← sub_eq_zero, heat_step]
    have h₁ : 0 ≤ 25 * (u - next t x y z)^2 := by nlinarith [sq_nonneg (u - next t x y z)]
    refine ⟨add_nonneg h₁ (sub_nonneg.mpr hl), ?_⟩
    rw [add_eq_zero_iff_of_nonneg h₁ (sub_nonneg.mpr hl), sub_eq_zero, he, harmonic]
    change _ ↔ (u, r) = (next t x y z, harmonic w (next t x y z) y z)
    simp [sub_eq_zero]
    intro hu
    rw [hu]

/-- In base five the digit nearest the driving terminal comes first. -/
def code : List Bool → ℤ
  | [] => 0
  | t :: w => digit t + 5 * code w

def modulus (w : List Bool) : ℤ := 5 ^ w.length

def numerator (w : List Bool) (a b c : ℤ) : ℤ :=
  a + code w * b + code (w.map Bool.not) * c

/-- All free voltages are integral after multiplication by the same scale. -/
def OnGrid (d : ℤ) : (w : List Bool) → State w → Prop
  | [], _ => True
  | _ :: w, s => (∃ a : ℤ, (d : ℚ) * s.1 = a) ∧ OnGrid d w s.2

private lemma modulus_cons (t : Bool) (w : List Bool) :
    modulus (t :: w) = 5 * modulus w := by
  simp [modulus, pow_succ, mul_comm]

private lemma split_digit (t : Bool) (w : List Bool) (a b c : ℤ) :
    modulus (t :: w) ∣ numerator (t :: w) a b c ↔
      ∃ v : ℤ, a + digit t * b + digit (!t) * c = 5 * v ∧ modulus w ∣ numerator w v b c := by
  rw [modulus_cons]
  simp only [numerator, List.map_cons, code]
  constructor
  · rintro ⟨q, h⟩
    refine ⟨modulus w * q - code w * b - code (w.map Bool.not) * c, ?_, q, ?_⟩
    · linarith
    · ring
  · rintro ⟨v, hv, q, h⟩
    exact ⟨q, by linarith⟩

private lemma next_grid (t : Bool) (x y z : ℚ) (d a b c v : ℤ)
    (hx : (d : ℚ) * x = a) (hy : (d : ℚ) * y = b) (hz : (d : ℚ) * z = c) :
    (d : ℚ) * next t x y z = v ↔ a + digit t * b + digit (!t) * c = 5 * v := by
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← hx, ← hy, ← hz, next]
  constructor <;> intro h <;> linarith

/-- One congruence detects the whole lift, including all intermediate nodes. -/
theorem grid_iff (w : List Bool) (x y z : ℚ) (d a b c : ℤ)
    (hx : (d : ℚ) * x = a) (hy : (d : ℚ) * y = b) (hz : (d : ℚ) * z = c) :
    OnGrid d w (harmonic w x y z) ↔ modulus w ∣ numerator w a b c := by
  induction w generalizing x a with
  | nil => simp [OnGrid, modulus]
  | cons t w ih =>
    rw [split_digit, harmonic, OnGrid]
    constructor
    · rintro ⟨⟨v, hv⟩, hr⟩
      exact ⟨v, (next_grid t x y z d a b c v hx hy hz).mp hv, (ih _ v hv).mp hr⟩
    · rintro ⟨v, hv, hr⟩
      have hv' := (next_grid t x y z d a b c v hx hy hz).mpr hv
      exact ⟨⟨v, hv'⟩, (ih _ v hv').mpr hr⟩

/-- The grid test applies to an actual solution of the free-node equations. -/
theorem balanced_grid_iff (w : List Bool) (a b c d : ℤ) :
    (∃ s : State w, Balanced w a b c s ∧ OnGrid d w s) ↔
      modulus w ∣ d * numerator w a b c := by
  simp only [balanced_iff, exists_eq_left]
  rw [grid_iff w a b c d (d * a) (d * b) (d * c) (by simp) (by simp) (by simp)]
  unfold numerator
  ring_nf

private theorem coprime_two_pow (w : List Bool) (k : ℕ) : IsCoprime (modulus w) (2^k) :=
  (show IsCoprime (5 : ℤ) 2 from Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).pow

def DyadicLift (w : List Bool) (a b c : ℤ) : Prop :=
  ∃ k : ℕ, ∃ s : State w, Balanced w a b c s ∧ OnGrid (2^k) w s

/-- On integer drives, powers of two cannot remove the ladder's obstruction.
An accepted drive already lifts integrally. -/
theorem dyadic_iff (w : List Bool) (a b c : ℤ) :
    DyadicLift w a b c ↔ modulus w ∣ numerator w a b c := by
  simp only [DyadicLift, balanced_grid_iff]
  constructor
  · rintro ⟨k, h⟩
    exact (coprime_two_pow w k).dvd_of_dvd_mul_left h
  · intro h
    exact ⟨0, by simpa⟩

def bit (t : Bool) : ℤ := if t then 1 else 0

private theorem binary_digit_unit :
    ∀ t a b c : Bool, ¬(a = b ∧ b = c) →
      Int.gcd 5 (bit a + digit t * bit b + digit (!t) * bit c) = 1 := by
  decide

private theorem binary_coprime (w : List Bool) (a b c : Bool) (h : ¬(a = b ∧ b = c)) :
    IsCoprime (modulus w) (numerator w (bit a) (bit b) (bit c)) := by
  cases w with
  | nil => exact ⟨1, 0, by simp [modulus]⟩
  | cons t w =>
    have hc := Int.isCoprime_iff_gcd_eq_one.mpr (binary_digit_unit t a b c h)
    have hu := hc.add_mul_left_right (code w * bit b + code (w.map Bool.not) * bit c)
    have hn : numerator (t :: w) (bit a) (bit b) (bit c) =
        bit a + digit t * bit b + digit (!t) * bit c +
          5 * (code w * bit b + code (w.map Bool.not) * bit c) := by
      simp only [numerator, code, List.map_cons]
      ring
    rw [hn, modulus]
    exact hu.pow_left

/-- Every nonconstant binary drive needs exactly 5^n as common denominator.
This quantifies over all scales and all balanced states. -/
theorem binary_grid_iff (w : List Bool) (a b c : Bool) (h : ¬(a = b ∧ b = c)) (d : ℤ) :
    (∃ s : State w, Balanced w (bit a) (bit b) (bit c) s ∧ OnGrid d w s) ↔
      modulus w ∣ d := by
  rw [balanced_grid_iff]
  exact ⟨(binary_coprime w a b c h).dvd_of_dvd_mul_right,
    fun hd => dvd_mul_of_dvd_left hd _⟩

/-- The two constant binary drives have no denominator cost. -/
theorem constant_grid (w : List Bool) (a d : ℤ) :
    ∃ s : State w, Balanced w a a a s ∧ OnGrid d w s := by
  have hn : numerator w a a a = modulus w * a := by
    induction w with
    | nil => simp [numerator, modulus, code]
    | cons t w ih =>
      rw [modulus_cons]
      simp only [numerator, List.map_cons, code] at ih ⊢
      cases t <;> simp [digit] <;> linarith
  rw [balanced_grid_iff, hn]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem code_separates {v w : List Bool} (h : v.length = w.length) :
    modulus v ∣ code v - code w ↔ v = w := by
  constructor
  · induction v generalizing w with
    | nil =>
      cases w with
      | nil => exact fun _ => rfl
      | cons => simp at h
    | cons t v ih =>
      cases w with
      | nil => simp at h
      | cons u w =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        rw [modulus_cons, code, code]
        intro hd
        have hdigit : (5 : ℤ) ∣ digit t - digit u := by
          have h5 := dvd_trans (dvd_mul_right (5 : ℤ) (modulus v)) hd
          omega
        have eqdigit : ∀ i j : Bool, (5 : ℤ) ∣ digit i - digit j → i = j := by decide
        have same := eqdigit t u hdigit
        subst u
        rw [show digit t + 5 * code v - (digit t + 5 * code w) =
          5 * (code v - code w) by ring, mul_dvd_mul_iff_left (by decide : (5 : ℤ) ≠ 0)] at hd
        rw [ih h hd]
  · rintro rfl
    simp

/-- One integer drive per word. The response is unchanged, but only the
selected word among those of the same length has a dyadic harmonic lift. -/
theorem mixed_drive_iff {v w : List Bool} (h : v.length = w.length) :
    DyadicLift v (-code w) 1 0 ↔ v = w := by
  rw [dyadic_iff, numerator, mul_one, mul_zero, add_zero, add_comm, ← sub_eq_add_neg,
    code_separates h]

/-- Even at a known length, any summary sufficient to answer all integer
drives must have at least one possible value for each word. -/
theorem summary_card {S : Type*} [Fintype S] (n : ℕ)
    (encode : List Bool → S) (query : S → ℤ → ℤ → ℤ → Prop)
    (exactQuery : ∀ w : List Bool, w.length = n → ∀ a b c : ℤ,
      query (encode w) a b c ↔ DyadicLift w a b c) :
    2 ^ n ≤ Fintype.card S := by
  let f : (Fin n → Bool) → S := fun w => encode (List.ofFn w)
  have inj : Function.Injective f := by
    intro v w same
    change encode (List.ofFn v) = encode (List.ofFn w) at same
    have good := (mixed_drive_iff (v := List.ofFn w) rfl).mpr rfl
    rw [← exactQuery _ List.length_ofFn, ← same, exactQuery _ List.length_ofFn,
      mixed_drive_iff (List.length_ofFn.trans List.length_ofFn.symm)] at good
    exact List.ofFn_injective good
  simpa [Fintype.card_pi_const] using Fintype.card_le_of_injective f inj

/-! ## A passive exterior with a fixed binary drive -/

/-- Add edges XY and YZ with conductances g and h. Only X and Z stay fixed, at
one and zero. The Y terminal becomes a free node and must share the grid. -/
def ExteriorLift (w : List Bool) (g h : ℤ) : Prop :=
  ∃ (y : ℚ) (s : State w), Balanced w 1 y 0 s ∧
    (current w 1 y 0 s).2.1 + g * (y - 1) + h * y = 0 ∧
    ∃ (k : ℕ) (a : ℤ), ((2^k : ℤ) : ℚ) * y = a ∧ OnGrid (2^k) w s

/-- The free terminal equation is identical for all words of this length. -/
theorem exterior_balance (w : List Bool) (g h : ℤ) (y : ℚ) :
    (current w 1 y 0 (harmonic w 1 y 0)).2.1 + g * (y - 1) + h * y = 0 ↔
      ((3 + 3 * (w.length : ℤ) + g + h : ℤ) : ℚ) * y = ((3 + g : ℤ) : ℚ) := by
  rw [current_harmonic, response]
  push_cast
  constructor <;> intro he <;> linarith

/-- For a power-of-two total conductance at Y, one congruence decides
existence of a common dyadic grid throughout the attached network. -/
theorem exterior_iff (w : List Bool) (g h : ℤ) (k : ℕ)
    (total : 3 + 3 * (w.length : ℤ) + g + h = 2^k) :
    ExteriorLift w g h ↔ modulus w ∣ 2^k + code w * (3 + g) := by
  simp only [ExteriorLift, balanced_iff, exists_eq_left, exterior_balance, total]
  constructor
  · rintro ⟨y, hy, l, a, ha, hg⟩
    have hma : (2^k : ℤ) * a = 2^l * (3 + g) := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_mul, ← ha, ← hy]
      ring
    have hd := (grid_iff w 1 y 0 (2^l) (2^l) a 0 (by simp) ha (by simp)).mp hg
    simp only [numerator, mul_zero, add_zero] at hd
    apply (coprime_two_pow w l).dvd_of_dvd_mul_left
    rw [show (2^l : ℤ) * (2^k + code w * (3 + g)) = 2^k * (2^l + code w * a) by
      linear_combination -code w * hma]
    exact dvd_mul_of_dvd_right hd _
  · intro hd
    let y : ℚ := ((3 + g : ℤ) : ℚ) / ((2^k : ℤ) : ℚ)
    have hy : ((2^k : ℤ) : ℚ) * y = ((3 + g : ℤ) : ℚ) :=
      mul_div_cancel₀ _ (by simp)
    refine ⟨y, hy, k, 3 + g, hy, ?_⟩
    rw [grid_iff w 1 y 0 (2^k) (2^k) (3 + g) 0 (by simp) hy (by simp)]
    simpa [numerator] using hd

private theorem power_bound (n : ℕ) : 5^n + 3 * (n : ℤ) + 3 < 2^(3 * n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 3 * (n + 1) + 3 = 3 * n + 3 + 3 by omega, pow_add (2 : ℤ) (3 * n + 3) 3,
      pow_succ (5 : ℤ) n, Int.natCast_succ]
    linarith [show 0 ≤ (5 : ℤ)^n from pow_nonneg (by decide) n, Int.natCast_nonneg n]

private theorem select_residue (w : List Bool) (k : ℕ) :
    ∃ m : ℤ, 4 ≤ m ∧ m ≤ modulus w + 3 ∧ modulus w ∣ 2^k + code w * m ∧
      IsCoprime (modulus w) m := by
  have pos : 0 < modulus w := pow_pos (by decide) _
  have unit : IsCoprime (modulus w) (code w) := by
    simpa [numerator, bit] using binary_coprime w false true false (by decide)
  obtain ⟨u, v, huv⟩ := unit
  let a := -(2^k : ℤ) * v - 4
  let m := 4 + a % modulus w
  have hd : modulus w ∣ 2^k + code w * m := by
    refine ⟨2^k * u - code w * (a / modulus w), ?_⟩
    unfold m
    rw [Int.emod_def]
    unfold a
    linear_combination -(2^k : ℤ) * huv
  refine ⟨m, ?_, ?_, hd, ?_⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg _ pos.ne')
  · unfold m
    have := Int.emod_lt_of_pos a pos
    omega
  · obtain ⟨s, t, hst⟩ := coprime_two_pow w k
    obtain ⟨r, hr⟩ := hd
    refine ⟨s + t * r, -t * code w, ?_⟩
    linear_combination hst - t * hr

/-- Two positive conductances, each under 2^(3n+3), select exactly the chosen
ladder at length n under the same fixed unit drive. -/
theorem exterior_selects (w : List Bool) :
    ∃ g h : ℤ, 0 < g ∧ 0 < h ∧ 3 + 3 * (w.length : ℤ) + g + h = 2^(3 * w.length + 3) ∧
      ∀ v : List Bool, v.length = w.length → (ExteriorLift v g h ↔ v = w) := by
  let k := 3 * w.length + 3
  obtain ⟨m, hm, hm', hdiv, hc⟩ := select_residue w k
  have hb : modulus w + 3 * w.length + 3 < (2^k : ℤ) := power_bound _
  let g := m - 3
  let h := (2^k : ℤ) - m - 3 * w.length
  have total : 3 + 3 * (w.length : ℤ) + g + h = 2^k := by unfold g h; ring
  refine ⟨g, h, by unfold g; omega, by unfold h; omega, total, ?_⟩
  intro v hv
  rw [exterior_iff v g h k (by rw [hv]; exact total), show 3 + g = m by unfold g; ring,
    ← code_separates hv, show modulus v = modulus w by rw [modulus, modulus, hv]]
  rw [show (2^k : ℤ) + code v * m = 2^k + code w * m + (code v - code w) * m by ring,
    dvd_add_right hdiv]
  exact ⟨hc.dvd_of_dvd_mul_right, fun hq => dvd_mul_of_dvd_left hq _⟩

/-- A summary for the single unit drive must still distinguish all words if
it is reusable under these positive two-edge attachments. -/
theorem exterior_summary_card {S : Type*} [Fintype S] (n : ℕ)
    (encode : List Bool → S) (query : S → ℤ → ℤ → Prop)
    (exactQuery : ∀ w : List Bool, w.length = n → ∀ g h : ℤ, 0 < g → 0 < h →
      3 + 3 * (n : ℤ) + g + h = 2^(3 * n + 3) → (query (encode w) g h ↔ ExteriorLift w g h)) :
    2 ^ n ≤ Fintype.card S := by
  let f : (Fin n → Bool) → S := fun w => encode (List.ofFn w)
  have inj : Function.Injective f := by
    intro v w same
    change encode (List.ofFn v) = encode (List.ofFn w) at same
    obtain ⟨g, h, hg, hh, total, select⟩ := exterior_selects (List.ofFn w)
    rw [List.length_ofFn] at total
    have good := (select _ rfl).mpr rfl
    rw [← exactQuery _ List.length_ofFn g h hg hh total, ← same,
      exactQuery _ List.length_ofFn g h hg hh total,
      select _ (List.length_ofFn.trans List.length_ofFn.symm)] at good
    exact List.ofFn_injective good
  simpa [Fintype.card_pi_const] using Fintype.card_le_of_injective f inj

/-- In the first pair, unit exterior edges set Y to one half in both cases.
The internal voltages are 3/10 and 1/2. Only the latter admits dyadic replay. -/
theorem one_step_control :
    harmonic [false] 1 (1/2) 0 = ((3/10 : ℚ), ()) ∧
    harmonic [true] 1 (1/2) 0 = ((1/2 : ℚ), ()) ∧
    ¬ ExteriorLift [false] 1 1 ∧ ExteriorLift [true] 1 1 := by
  rw [exterior_iff [false] 1 1 3 (by decide), exterior_iff [true] 1 1 3 (by decide)]
  refine ⟨?_, ?_, by decide, by decide⟩
  · change ((next false 1 (1/2) 0, ()) : ℚ × Unit) = (3/10, ())
    decide +kernel
  · change ((next true 1 (1/2) 0, ()) : ℚ × Unit) = (1/2, ())
    decide +kernel

namespace Control

open CurrentCertificate SteadyDyadicReplay

/-- Six actual faces for the one-step ladder with unit exterior edges.
The cells are U, Y and the electrodes are X, Z. The final 2 S face goes
to Y in the first circuit and to Z in the second. -/
def circuit (t : Bool) : Circuit 2 2 6 where
  tail := ![.electrode 0, .cell 0, .cell 0, .electrode 0, .cell 1, .electrode 0]
  head := ![.cell 0, .cell 1, .electrode 1, .cell 1, .electrode 1,
    if t then .electrode 1 else .cell 1]
  conductance := ![5, 5 * digit t, 5 * digit (!t), 1, 1, 2]
  conductance_pos := by cases t <;> decide +kernel
  electrodePotential := ![1, 0]
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

def rows (t : Bool) : ClearedRows 2 where
  factor := fun _ => 1
  matrix := if t then !![25, -15; -15, 17] else !![25, -5; -5, 9]
  rhs := if t then ![5, 1] else ![5, 3]

/-- Binding of the recursive junction equations to the two original cell
rows for arbitrary candidate voltages, before solving either system. -/
theorem steady_iff (t : Bool) (u y : ℚ) :
    (circuit t).Steady ![u, y] ↔
      Balanced [t] 1 y 0 (u, ()) ∧ (current [t] 1 y 0 (u, ())).2.1 + (y - 1) + y = 0 := by
  have bound : (rows t).ValidFor (circuit t) :=
    ((rows t).checkRows_iff _).mp (by cases t <;> decide +kernel)
  have coeff (i j : Fin 2) : coefficients (circuit t) i j = ((rows t).matrix i j : ℚ) := by
    simpa [rows] using ((bound i).2.1 j).symm
  have rhs (i : Fin 2) : target (circuit t) i = ((rows t).rhs i : ℚ) := by
    simpa [rows] using (bound i).2.2.symm
  rw [steady_iff_rows]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coeff, rhs, Fin.forall_fin_two]
  cases t <;> norm_num [Balanced, current, railCurrent, digit, rows] <;>
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The attached one-step lift and a common-precision witness for the
original circuit are equivalent. -/
theorem exterior_iff_circuit (t : Bool) :
    ExteriorLift [t] 1 1 ↔ ∃ k : ℕ, ∃ a : Fin 2 → ℤ, (circuit t).Steady (dyadicPotential k a) := by
  have grid (k : ℕ) (i : ℤ) (v : ℚ) :
      ((2^k : ℤ) : ℚ) * v = i ↔ v = (i : ℚ) / 2^k := by
    rw [eq_div_iff (by simp : (2 : ℚ)^k ≠ 0), mul_comm]
    simp
  have vec (k : ℕ) (a : Fin 2 → ℤ) :
      dyadicPotential k a = ![(a 0 : ℚ) / 2^k, (a 1 : ℚ) / 2^k] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨y, s, hb, hy, k, j, hj, hs⟩
    obtain ⟨u, ⟨⟩⟩ := (s : ℚ × Unit)
    rw [OnGrid] at hs
    obtain ⟨⟨i, hi⟩, _⟩ := hs
    refine ⟨k, ![i, j], ?_⟩
    rw [vec]
    change (circuit t).Steady ![(i : ℚ) / 2^k, (j : ℚ) / 2^k]
    rw [← (grid k i u).mp hi, ← (grid k j y).mp hj, steady_iff]
    exact ⟨hb, by simpa using hy⟩
  · rintro ⟨k, a, hs⟩
    rw [vec, steady_iff] at hs
    refine ⟨(a 1 : ℚ) / 2^k, ((a 0 : ℚ) / 2^k, ()), hs.1, ?_, k, a 1,
      (grid _ _ _).mpr rfl, ?_⟩
    · simpa using hs.2
    · rw [OnGrid]
      exact ⟨⟨a 0, (grid _ _ _).mpr rfl⟩, trivial⟩

theorem same_heat : (circuit false).IsSteadyHeat 5 ∧ (circuit true).IsSteadyHeat 5 := by
  refine ⟨⟨![3/10, 1/2], ?_, ?_⟩, ⟨![1/2, 1/2], ?_, ?_⟩⟩
  · exact ((circuit false).checkFeasible_iff _).mp (by decide +kernel)
  · decide +kernel
  · exact ((circuit true).checkFeasible_iff _).mp (by decide +kernel)
  · decide +kernel

/-- Both verdicts replay the original free rows. The negative case uses
a separating row modulo 25, the positive case a half-volt witness. -/
theorem replay :
    (rows false).checkObstruction (circuit false) 25 ![9, 5] = true ∧
    (rows true).checkWitness (circuit true) 1 ![1, 1] = true := by
  decide +kernel

theorem dyadic_separation :
    (∀ (k : ℕ) (u : Fin 2 → ℤ), ¬ (circuit false).Steady (dyadicPotential k u)) ∧
    (circuit true).Steady (dyadicPotential 1 ![1, 1]) :=
  ⟨(rows false).checkObstruction_sound (circuit false) replay.1,
   (((rows true).checkWitness_iff (circuit true) 1 _).mp replay.2).2⟩

/-- Scaling the external drive scales the right-hand side of both free rows. -/
def drive (t : Bool) : Matrix (Fin 2) (Fin 1) ℤ :=
  Matrix.of fun i _ => (rows t).rhs i

/-- The two terminal lattices are 10ℤ and 2ℤ, with respective lifts (3,5) and (1,1). -/
def basis (t : Bool) : TerminalLiftLattice.Basis 2 1 :=
  if t then ⟨!![2], !![1; 1], !![0], !![1, 0]⟩
  else ⟨!![10], !![3; 5], !![0], !![2, -1]⟩

theorem valid_basis (t : Bool) :
    TerminalLiftLattice.Valid (basis t) (rows t).matrix (drive t) := by
  constructor
  · rw [Matrix.det_fin_two]
    cases t <;> decide +kernel
  · ext i j
    revert i j
    cases t <;> decide +kernel
  · ext i j
    revert i j
    cases t <;> decide +kernel

/-- Reproduce both replay verdicts using the odd part of the terminal index. -/
theorem lattice_replay (t : Bool) :
    (∃ e : ℕ, ∃ u, (circuit t).Steady (dyadicPotential e u)) ↔ t = true := by
  have valid := ((rows t).checkRows_iff (circuit t)).mp (by cases t <;> decide +kernel)
  have hd : Odd (if t then (1 : ℤ) else 5) := by
    cases t
    · exact ⟨2, rfl⟩
    · exact odd_one
  have hf : (basis t).V.det = 2 ^ 1 * (if t then 1 else 5) := by
    rw [Matrix.det_fin_one]
    cases t <;> decide +kernel
  have he : Matrix.mulVec (drive t) ![(1 : ℤ)] = (rows t).rhs := by
    funext i
    simp [drive, Matrix.mulVec, dotProduct]
  rw [TerminalLiftLattice.Valid.steady_iff valid (valid_basis t) hd hf he,
    Matrix.adjugate_fin_one, Matrix.one_mulVec]
  cases t <;> decide +kernel

/-- Tripling a valid generator preserves the free equations but would
introduce a spurious obstruction modulo three. No left inverse can certify it. -/
theorem spurious_index :
    (rows true).matrix * !![(3 : ℤ); 3] = drive true * !![(6 : ℤ)] ∧
    ∀ L R, ¬ TerminalLiftLattice.Valid ⟨!![6], !![3; 3], L, R⟩
      (rows true).matrix (drive true) := by
  constructor
  · ext i j
    revert i j
    decide +kernel
  · intro L R h
    have hi := congrArg (fun M => M 0 0) h.inverse
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at hi
    omega

end Control

end Max.HarmonicLiftSeparation
