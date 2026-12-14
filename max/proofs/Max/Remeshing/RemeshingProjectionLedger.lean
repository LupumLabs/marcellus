import Max.Remeshing.RemeshingClosedInstrument
import Max.Remeshing.RemeshingSignedReturn

/-! # Length-free signed reads from a step ledger

The potential is the distance from the actual state to a common space
contained in every target. Each step lowers its square by the squared
residual. The ledger bounds charge each read increment to that drop. They
contain no word length and no closure premise. The closed-word corollaries add
the common-field reduction of `RemeshingClosedInstrument`.
-/

namespace Max.RemeshingProjectionLedger

open RemeshingProjectionCycle RemeshingClosedInstrument
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Steps

/-- `EachStep step w x` says that step `k` of the chronological word, with target `p`,
satisfies `step k p y` at its actual incoming state `y`. -/
def EachStep (step : ℕ → Projection H → H → Prop) : List (Projection H) → H → Prop
  | [], _ => True
  | p :: w, x => step 0 p x ∧ EachStep (fun k => step (k + 1)) w (p x)

/-- `EachStep step w x` holds exactly when `step k w[k]` holds at the image of `x` under the
first `k` targets, for every `k < w.length`. -/
theorem eachStep_iff (step : ℕ → Projection H → H → Prop) (w : List (Projection H)) (x : H) :
    EachStep step w x ↔ ∀ (k : ℕ) (hk : k < w.length), step k w[k] (wordMap (w.take k) x) := by
  induction w generalizing step x with
  | nil => simp [EachStep]
  | cons p w ih =>
    simp only [EachStep, ih]
    constructor
    · rintro ⟨first, rest⟩ k hk
      cases k with
      | zero => simpa using first
      | succ k => simpa using rest k (by simpa using hk)
    · intro all
      exact ⟨all 0 (by simp), fun k hk => all (k + 1) (by simpa using hk)⟩

theorem EachStep.of_forall {step : ℕ → Projection H → H → Prop}
    (all : ∀ k p y, step k p y) (w : List (Projection H)) (x : H) : EachStep step w x := by
  induction w generalizing step x with
  | nil => trivial
  | cons p w ih => exact ⟨all 0 p x, ih (fun k => all (k + 1)) _⟩

theorem EachStep.mono {step other : ℕ → Projection H → H → Prop}
    (weaker : ∀ k p y, step k p y → other k p y) {w : List (Projection H)} {x : H}
    (h : EachStep step w x) : EachStep other w x := by
  induction w generalizing step other x with
  | nil => trivial
  | cons p w ih => exact ⟨weaker 0 p x h.1, ih (fun k => weaker (k + 1)) h.2⟩

end Steps

section Potential

/-- If a target contains the common space, applying it leaves the common component of every
field unchanged. -/
theorem common_step (common p : Projection H) (contained : ∀ y, p (common y) = common y)
    (x : H) : common (p x) = common x := by
  apply ext_inner_right ℝ
  intro z
  rw [common.symmetric, p.symmetric, contained, ← common.symmetric]

/-- If a target contains the common space, the squared distance to that space drops by the
squared residual of the step. -/
theorem distance_step (common p : Projection H) (contained : ∀ y, p (common y) = common y)
    (x : H) : ‖x - common x‖ ^ 2 - ‖p x - common (p x)‖ ^ 2 = ‖x - p x‖ ^ 2 := by
  have shift : p x - common (p x) = p (x - common x) := by
    rw [common_step common p contained, p.toLinearMap.map_sub, contained]
  have residual : x - p x = (x - common x) - p (x - common x) := by
    rw [p.toLinearMap.map_sub, contained]
    abel
  rw [shift, residual]
  linarith [p.pythagoras (x - common x)]

/-- If every target contains the common space, the word leaves the common component of every
field unchanged. -/
theorem common_word (common : Projection H) (w : List (Projection H))
    (contained : ∀ p ∈ w, ∀ y, p (common y) = common y) (x : H) :
    common (wordMap w x) = common x := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    rw [wordMap_cons, ih (fun q hq => contained q (List.mem_cons_of_mem _ hq)),
      common_step common p (contained p List.mem_cons_self)]

/-- If every target contains the common space, the squared distance to that space drops by
twice the loss over the word. -/
theorem distance_word (common : Projection H) (w : List (Projection H))
    (contained : ∀ p ∈ w, ∀ y, p (common y) = common y) (x : H) :
    ‖x - common x‖ ^ 2 - ‖wordMap w x - common (wordMap w x)‖ ^ 2 = 2 * loss w x := by
  induction w generalizing x with
  | nil => simp [loss]
  | cons p w ih =>
    have step := distance_step common p (contained p List.mem_cons_self) x
    have tail := ih (fun q hq => contained q (List.mem_cons_of_mem _ hq)) (p x)
    simp only [wordMap_cons, loss]
    linarith

end Potential

section Ledger

/-- The sum of the absolute read increments along the actual residuals of the word. -/
noncomputable def readVariation (e : H) : List (Projection H) → H → ℝ
  | [], _ => 0
  | p :: w, x => |⟪e, x - p x⟫_ℝ| + readVariation e w (p x)

/-- For every word, the absolute signed read change is at most the sum of the absolute read
increments. -/
theorem abs_read_le_readVariation (e : H) (w : List (Projection H)) (x : H) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤ readVariation e w x := by
  induction w generalizing x with
  | nil => simp [readVariation]
  | cons p w ih =>
    have split : ⟪e, wordMap (p :: w) x - x⟫_ℝ =
        ⟪e, wordMap w (p x) - p x⟫_ℝ + -⟪e, x - p x⟫_ℝ := by
      simp only [wordMap_cons, inner_sub_right]
      ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add (ih _) le_rfl).trans_eq (add_comm _ _)

/-- The step ledger at the incoming state `y`: the absolute read increment times the distance
from `y` to the common space is at most `c` times the squared residual. -/
def LedgerStep (common : Projection H) (e : H) (c : ℝ) (p : Projection H) (y : H) : Prop :=
  |⟪e, y - p y⟫_ℝ| * ‖y - common y‖ ≤ c * ‖y - p y‖ ^ 2

private theorem step_le (common p : Projection H) (contained : ∀ y, p (common y) = common y)
    (e : H) (c : ℝ) (x : H) (ledger : LedgerStep common e c p x) :
    |⟪e, x - p x⟫_ℝ| ≤ 2 * c * (‖x - common x‖ - ‖p x - common (p x)‖) := by
  have drop := distance_step common p contained x
  unfold LedgerStep at ledger
  have hs : 0 ≤ ‖x - common x‖ := norm_nonneg _
  have ht : 0 ≤ ‖p x - common (p x)‖ := norm_nonneg _
  have ha : 0 ≤ |⟪e, x - p x⟫_ℝ| := abs_nonneg _
  have below : ‖p x - common (p x)‖ ≤ ‖x - common x‖ := by
    nlinarith [sq_nonneg ‖x - p x‖]
  rcases hs.eq_or_lt with zero | positive
  · have residual : ‖x - p x‖ = 0 := by nlinarith [sq_nonneg ‖x - p x‖]
    have fixed : x - p x = 0 := norm_eq_zero.mp residual
    rw [fixed, inner_zero_right, abs_zero, ← zero, show ‖p x - common (p x)‖ = 0 by linarith]
    ring_nf
    exact le_rfl
  · by_cases nonneg : 0 ≤ c
    · have scaled : |⟪e, x - p x⟫_ℝ| * ‖x - common x‖ ≤
          2 * c * (‖x - common x‖ - ‖p x - common (p x)‖) * ‖x - common x‖ := by
        nlinarith [mul_nonneg nonneg (sub_nonneg.mpr below)]
      exact le_of_mul_le_mul_right scaled positive
    · have residual : ‖x - p x‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖x - p x‖, mul_nonneg ha hs]
      have equal : ‖p x - common (p x)‖ = ‖x - common x‖ := by nlinarith
      have read : |⟪e, x - p x⟫_ℝ| = 0 := by
        rw [residual, mul_zero] at ledger
        nlinarith [mul_nonneg ha hs]
      rw [read, equal, sub_self, mul_zero]

/-- If every target contains the common space and every step meets the ledger with coefficient
`c` at its incoming state, the sum of the absolute read increments is at most `2 * c` times the
drop in distance to the common space. -/
theorem readVariation_le_of_ledger (common : Projection H) (w : List (Projection H)) (e x : H)
    (c : ℝ) (contained : ∀ p ∈ w, ∀ y, p (common y) = common y)
    (ledger : EachStep (fun _ => LedgerStep common e c) w x) :
    readVariation e w x ≤
      2 * c * (‖x - common x‖ - ‖wordMap w x - common (wordMap w x)‖) := by
  induction w generalizing x with
  | nil => simp [readVariation]
  | cons p w ih =>
    obtain ⟨first, rest⟩ := ledger
    have step := step_le common p (contained p List.mem_cons_self) e c x first
    have tail := ih (p x) (fun q hq => contained q (List.mem_cons_of_mem _ hq)) rest
    change |⟪e, x - p x⟫_ℝ| + readVariation e w (p x) ≤
      2 * c * (‖x - common x‖ - ‖wordMap w (p x) - common (wordMap w (p x))‖)
    linarith

/-- If every target contains the common space, `0 ≤ c`, and every step meets the ledger with
coefficient `c` at its incoming state, the absolute signed read change is at most `2 * c` times
each of the drop in distance to the common space, the root of twice the loss, and the initial
distance to the common space. -/
theorem signed_read_le_of_ledger (common : Projection H) (w : List (Projection H)) (e x : H)
    (c : ℝ) (nonneg : 0 ≤ c) (contained : ∀ p ∈ w, ∀ y, p (common y) = common y)
    (ledger : EachStep (fun _ => LedgerStep common e c) w x) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤
        2 * c * (‖x - common x‖ - ‖wordMap w x - common (wordMap w x)‖) ∧
      |⟪e, wordMap w x - x⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss w x) ∧
      |⟪e, wordMap w x - x⟫_ℝ| ≤ 2 * c * ‖x - common x‖ := by
  have potential := (abs_read_le_readVariation e w x).trans
    (readVariation_le_of_ledger common w e x c contained ledger)
  have drop := distance_word common w contained x
  have hs : 0 ≤ ‖x - common x‖ := norm_nonneg _
  have ht : 0 ≤ ‖wordMap w x - common (wordMap w x)‖ := norm_nonneg _
  have below : ‖wordMap w x - common (wordMap w x)‖ ≤ ‖x - common x‖ := by
    nlinarith [loss_nonnegative w x]
  have root : ‖x - common x‖ - ‖wordMap w x - common (wordMap w x)‖ ≤
      Real.sqrt (2 * loss w x) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  refine ⟨potential, potential.trans ?_, potential.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left root (by linarith)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end Ledger

section Pairs

/-- The static pair certificate: for every field `y` fixed by `source` and orthogonal to the
common space, the absolute read of its `target` residual times `‖y‖` is at most `c` times the
squared residual. -/
def PairCertificate (source target common : Projection H) (e : H) (c : ℝ) : Prop :=
  ∀ y, source y = y → common y = 0 →
    |⟪e, y - target y⟫_ℝ| * ‖y‖ ≤ c * ‖y - target y‖ ^ 2

/-- If the start fixes the input and contains the common space, every target contains the
common space, and every consecutive pair in `start :: w` has the static certificate with
coefficient `c`, then every step meets the ledger with coefficient `c` at its incoming state. -/
theorem ledger_of_pairs (start common : Projection H) (w : List (Projection H)) (e x : H)
    (c : ℝ) (initial : start x = x) (start_contained : ∀ y, start (common y) = common y)
    (contained : ∀ p ∈ w, ∀ y, p (common y) = common y)
    (pairs : (start :: w).IsChain (fun source target => PairCertificate source target common e c)) :
    EachStep (fun _ => LedgerStep common e c) w x := by
  induction w generalizing start x with
  | nil => trivial
  | cons p w ih =>
    rw [List.isChain_cons_cons] at pairs
    obtain ⟨pair, rest⟩ := pairs
    have current := contained p List.mem_cons_self
    refine ⟨?_, ih p (p x) (p.idempotent x) current
      (fun q hq => contained q (List.mem_cons_of_mem _ hq)) rest⟩
    have source_fixed : start (x - common x) = x - common x := by
      rw [start.toLinearMap.map_sub, initial, start_contained]
    have orthogonal : common (x - common x) = 0 := by
      rw [common.toLinearMap.map_sub, common.idempotent, sub_self]
    have residual : (x - common x) - p (x - common x) = x - p x := by
      rw [p.toLinearMap.map_sub, current]
      abel
    have bound := pair (x - common x) source_fixed orthogonal
    rw [residual] at bound
    exact bound

/-- On the fields fixed by `source` and orthogonal to the common space, a residual gap
`s * ‖y‖ ≤ ‖y - target y‖` with `0 < s` and a visibility bound
`|⟪e, y - target y⟫_ℝ| ≤ b * ‖y - target y‖` with `b ≤ c * s` give the static pair certificate
with coefficient `c`. -/
theorem PairCertificate.of_gap {source target common : Projection H} {e : H} {b s c : ℝ}
    (positive : 0 < s) (ratio : b ≤ c * s)
    (gap : ∀ y, source y = y → common y = 0 → s * ‖y‖ ≤ ‖y - target y‖)
    (visible : ∀ y, source y = y → common y = 0 →
      |⟪e, y - target y⟫_ℝ| ≤ b * ‖y - target y‖) :
    PairCertificate source target common e c := by
  intro y hy hc
  have g := mul_le_mul_of_nonneg_left (gap y hy hc) (abs_nonneg ⟪e, y - target y⟫_ℝ)
  have v := mul_le_mul_of_nonneg_right (visible y hy hc) (norm_nonneg (y - target y))
  have r := mul_le_mul_of_nonneg_right ratio (sq_nonneg ‖y - target y‖)
  have scaled : |⟪e, y - target y⟫_ℝ| * ‖y‖ * s ≤ c * ‖y - target y‖ ^ 2 * s := by
    nlinarith
  exact le_of_mul_le_mul_right scaled positive

end Pairs

section Closed

/-- If `base` fixes the input and the endpoint, every target fixes `q` and contains the common
space, `0 ≤ c`, and every step meets the ledger with coefficient `c` for the read `base g - q` at
its incoming state, then the absolute signed read of `g` is at most `2 * c` times the root of
twice the loss. -/
theorem closed_read_le_of_ledger (base common : Projection H) (w : List (Projection H))
    (g q v : H) (c : ℝ) (nonneg : 0 ≤ c)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v)
    (fixed : ∀ p ∈ w, p q = q) (contained : ∀ p ∈ w, ∀ y, p (common y) = common y)
    (ledger : EachStep (fun _ => LedgerStep common (base g - q) c) w v) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss w v) := by
  rw [closed_read_eq_sub_common base w g q v start finish fixed]
  exact (signed_read_le_of_ledger common w (base g - q) v c nonneg contained ledger).2.1

/-- If `base` fixes the input and the endpoint and contains the common space, every target fixes
`q` and contains the common space, `0 ≤ c`, and every consecutive pair in `base :: w` has the
static certificate with coefficient `c` for the read `base g - q`, then the absolute signed read
of `g` is at most `2 * c` times the root of twice the loss. -/
theorem closed_read_le_of_pairs (base common : Projection H) (w : List (Projection H))
    (g q v : H) (c : ℝ) (nonneg : 0 ≤ c)
    (start : base v = v) (finish : base (wordMap w v) = wordMap w v)
    (fixed : ∀ p ∈ w, p q = q) (base_contained : ∀ y, base (common y) = common y)
    (contained : ∀ p ∈ w, ∀ y, p (common y) = common y)
    (pairs : (base :: w).IsChain
      (fun source target => PairCertificate source target common (base g - q) c)) :
    |⟪g, wordMap w v - v⟫_ℝ| ≤ 2 * c * Real.sqrt (2 * loss w v) :=
  closed_read_le_of_ledger base common w g q v c nonneg start finish fixed contained
    (ledger_of_pairs base common w (base g - q) v c start base_contained contained pairs)

end Closed

section Coefficient

open RemeshingSignedReturn (defect lossForm defect_apply projection_lossForm witness_isLeast)

/-- Let `start` map a direction space into the fields. If every target contains the common
space, `0 ≤ c`, every step from every started field meets the ledger with coefficient `c` for the
read `e` at its incoming state, and `y` solves the witness equation of the loss form for the read
by `e`, then the defect of `y` is at most `4 * c ^ 2`. -/
theorem witness_le_of_ledger {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (start : Z →ₗ[ℝ] H) (common : Projection H) (w : List (Projection H)) (e : H) (c : ℝ)
    (nonneg : 0 ≤ c) (contained : ∀ p ∈ w, ∀ y, p (common y) = common y)
    (ledger : ∀ z, EachStep (fun _ => LedgerStep common e c) w (start z)) {y : Z}
    (solved : lossForm (innerₗ H) start ((wordMap w).comp start) y =
      defect start ((wordMap w).comp start) (innerₗ H e)) :
    defect start ((wordMap w).comp start) (innerₗ H e) y ≤ 4 * c ^ 2 := by
  have psd : (lossForm (innerₗ H) start ((wordMap w).comp start)).IsPosSemidef := by
    refine ⟨⟨fun z z' => ?_⟩, ⟨fun z => ?_⟩⟩
    · simp only [RemeshingSignedReturn.lossForm_apply, innerₗ_apply_apply]
      exact congrArg₂ Sub.sub (real_inner_comm _ _) (real_inner_comm _ _)
    · rw [projection_lossForm]
      exact mul_nonneg (by norm_num) (loss_nonnegative w (start z))
  refine (witness_isLeast psd solved).2 ⟨by positivity, fun z => ?_⟩
  rw [projection_lossForm, defect_apply, LinearMap.comp_apply, innerₗ_apply_apply,
    innerₗ_apply_apply, ← inner_sub_right]
  have bound := (signed_read_le_of_ledger common w e (start z) c nonneg contained (ledger z)).2.1
  have energy := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative w (start z))
  calc
    _ = |⟪e, wordMap w (start z) - start z⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * c * Real.sqrt (2 * loss w (start z))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) bound 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt energy]; ring

end Coefficient

section Budget

private theorem combine {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b + c * d ≤ Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2) := by
  have le : (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    nlinarith only [sq_nonneg (a * d - c * b)]
  have a2 := add_nonneg (sq_nonneg a) (sq_nonneg c)
  have b2 := add_nonneg (sq_nonneg b) (sq_nonneg d)
  have rhs : (Real.sqrt (a ^ 2 + c ^ 2) * Real.sqrt (b ^ 2 + d ^ 2)) ^ 2 =
      (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    rw [mul_pow, Real.sq_sqrt a2, Real.sq_sqrt b2]
  have l0 := add_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd)
  have r0 := mul_nonneg (Real.sqrt_nonneg (a ^ 2 + c ^ 2)) (Real.sqrt_nonneg (b ^ 2 + d ^ 2))
  nlinarith only [le, rhs, l0, r0]

/-- If every step `k` has absolute read increment at most `b k` times its residual norm at its
incoming state, the sum of the absolute read increments is at most the root of the sum of
`b k ^ 2` over the steps times the root of twice the loss. -/
theorem readVariation_le_of_budget (w : List (Projection H)) (e x : H) (b : ℕ → ℝ)
    (visible : EachStep (fun k p y => |⟪e, y - p y⟫_ℝ| ≤ b k * ‖y - p y‖) w x) :
    readVariation e w x ≤
      Real.sqrt (∑ k ∈ Finset.range w.length, b k ^ 2) * Real.sqrt (2 * loss w x) := by
  induction w generalizing b x with
  | nil => simp [readVariation]
  | cons p w ih =>
    obtain ⟨first, rest⟩ := visible
    have tail := ih (p x) (fun k => b (k + 1)) rest
    have current : |⟪e, x - p x⟫_ℝ| ≤ |b 0| * ‖x - p x‖ :=
      first.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    have main := combine (abs_nonneg (b 0)) (norm_nonneg (x - p x))
      (Real.sqrt_nonneg (∑ k ∈ Finset.range w.length, b (k + 1) ^ 2))
      (Real.sqrt_nonneg (2 * loss w (p x)))
    rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (b (k + 1))),
      Real.sq_sqrt (mul_nonneg (by norm_num) (loss_nonnegative w (p x)))] at main
    have sum : ∑ k ∈ Finset.range (w.length + 1), b k ^ 2 =
        b 0 ^ 2 + ∑ k ∈ Finset.range w.length, b (k + 1) ^ 2 := by
      rw [Finset.sum_range_succ']
      ring
    have energy : 2 * loss (p :: w) x = ‖x - p x‖ ^ 2 + 2 * loss w (p x) := by
      simp only [loss]
      ring
    change |⟪e, x - p x⟫_ℝ| + readVariation e w (p x) ≤
      Real.sqrt (∑ k ∈ Finset.range (w.length + 1), b k ^ 2) * Real.sqrt (2 * loss (p :: w) x)
    rw [sum, energy]
    linarith

/-- If every step `k` has absolute read increment at most `b k` times its residual norm at its
incoming state, the absolute signed read change is at most the root of the sum of `b k ^ 2` over
the steps times the root of twice the loss. -/
theorem signed_read_le_of_budget (w : List (Projection H)) (e x : H) (b : ℕ → ℝ)
    (visible : EachStep (fun k p y => |⟪e, y - p y⟫_ℝ| ≤ b k * ‖y - p y‖) w x) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤
      Real.sqrt (∑ k ∈ Finset.range w.length, b k ^ 2) * Real.sqrt (2 * loss w x) :=
  (abs_read_le_readVariation e w x).trans (readVariation_le_of_budget w e x b visible)

/-- If the residual of every step `k` at its incoming state is fixed by `R k` and the sum of
`‖R k e‖ ^ 2` over the steps is at most `Λ * ‖e‖ ^ 2`, the absolute signed read change is at
most `√Λ * ‖e‖` times the root of twice the loss. -/
theorem signed_read_le_of_residual_spaces (w : List (Projection H)) (e x : H)
    (R : ℕ → Projection H) (Λ : ℝ)
    (contains : EachStep (fun k p y => R k (y - p y) = y - p y) w x)
    (spread : ∑ k ∈ Finset.range w.length, ‖R k e‖ ^ 2 ≤ Λ * ‖e‖ ^ 2) :
    |⟪e, wordMap w x - x⟫_ℝ| ≤ Real.sqrt Λ * ‖e‖ * Real.sqrt (2 * loss w x) := by
  have visible : EachStep (fun k p y => |⟪e, y - p y⟫_ℝ| ≤ ‖R k e‖ * ‖y - p y‖) w x := by
    refine contains.mono fun k p y inRange => ?_
    calc
      |⟪e, y - p y⟫_ℝ| = |⟪R k e, y - p y⟫_ℝ| := by rw [(R k).symmetric, inRange]
      _ ≤ ‖R k e‖ * ‖y - p y‖ := abs_real_inner_le_norm _ _
  have root : Real.sqrt (∑ k ∈ Finset.range w.length, ‖R k e‖ ^ 2) ≤ Real.sqrt Λ * ‖e‖ := by
    rw [← Real.sqrt_sq (norm_nonneg e), ← Real.sqrt_mul' Λ (sq_nonneg _)]
    exact Real.sqrt_le_sqrt spread
  exact (signed_read_le_of_budget w e x (fun k => ‖R k e‖) visible).trans
    (mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg _))

/-- For every word, the squared displacement of the input is at most the word length times
twice the loss. -/
theorem displacement_sq_le (w : List (Projection H)) (x : H) :
    ‖wordMap w x - x‖ ^ 2 ≤ w.length * (2 * loss w x) := by
  set d := wordMap w x - x
  have visible : EachStep (fun _ p y => |⟪d, y - p y⟫_ℝ| ≤ ‖d‖ * ‖y - p y‖) w x :=
    EachStep.of_forall (fun _ _ _ => abs_real_inner_le_norm _ _) w x
  have bound := signed_read_le_of_budget w d x (fun _ => ‖d‖) visible
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at bound
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at bound
  have energy := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (loss_nonnegative w x)
  have travel : ‖d‖ ≤ Real.sqrt w.length * Real.sqrt (2 * loss w x) := by
    rcases (norm_nonneg d).eq_or_lt with zero | positive
    · rw [← zero]
      positivity
    · nlinarith
  calc
    _ ≤ (Real.sqrt w.length * Real.sqrt (2 * loss w x)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) travel 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt energy]

end Budget

end Max.RemeshingProjectionLedger

/-- info: 'Max.RemeshingProjectionLedger.distance_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedger.distance_word

/-- info: 'Max.RemeshingProjectionLedger.signed_read_le_of_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedger.signed_read_le_of_ledger

/-- info: 'Max.RemeshingProjectionLedger.closed_read_le_of_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedger.closed_read_le_of_pairs

/-- info: 'Max.RemeshingProjectionLedger.witness_le_of_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedger.witness_le_of_ledger

/-- info: 'Max.RemeshingProjectionLedger.signed_read_le_of_residual_spaces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedger.signed_read_le_of_residual_spaces

/-- info: 'Max.RemeshingProjectionLedger.displacement_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLedger.displacement_sq_le
