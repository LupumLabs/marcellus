import Mhd.Hall.Layer.Overlap
import Mhd.Hall.Layer.ResonantWord

/-! Whole-array collisions and the information recovered by adjacent signed sums. -/

namespace Mhd.HallLayer.ResonantReports

open Overlap ResonantWord Finset

noncomputable section

/-- Read the elementary cell and its forward pair. Periodic words supply the seam at N. -/
def array {E : Type*} (N : ℕ) (read : ℝ → ℝ → E) (α : ℝ) (σ : ℕ → ℝ) : Fin N → E :=
  fun i ↦ read (α * σ i.val) (α * σ (i.val + 1))

/-- At fixed elementary resistance the pair resistance is twice that value. -/
def cubic (a b : ℝ) :=
  ((LinkOrientation.moments a, LinkOrientation.compliance a), cubicData a b)

def quintic (a b : ℝ) :=
  ((QuinticOrientation.moments a, QuinticOrientation.compliance a, QuinticOrientation.z00 a),
    quinticData a b)

def Binary (σ : ℕ → ℝ) := ∀ i, σ i = 1 ∨ σ i = -1

theorem binary (N m : ℕ) : Binary (sign N m) := by
  intro i
  unfold sign
  split <;> simp

theorem Binary.neg {σ : ℕ → ℝ} (hs : Binary σ) : Binary (-σ) := by
  intro i
  rcases hs i with h | h <;> simp [h]

private theorem amplitude {σ : ℕ → ℝ} (hs : Binary σ) (α : ℝ) (i : ℕ) :
    (α * σ i) ^ 2 = α ^ 2 := by
  rcases hs i with h | h <;> simp [h]

/-- Either geometry, and even both at once, miss all independent sign choices. -/
theorem collision {σ τ : ℕ → ℝ} (hs : Binary σ) (ht : Binary τ) (N : ℕ) (α : ℝ) :
    array N cubic α σ = array N cubic α τ ∧ array N quintic α σ = array N quintic α τ := by
  constructor <;> funext i
  · simp only [array, cubic, LinkOrientation.moments_eq, LinkOrientation.compliance_eq,
      amplitude hs, amplitude ht, cubic_collision α (hs i.val) (hs (i.val + 1))
        (ht i.val) (ht (i.val + 1))]
  · simp only [array, quintic, QuinticOrientation.moments_eq, QuinticOrientation.compliance_eq,
      QuinticOrientation.z00_eq, amplitude hs, amplitude ht,
      quintic_collision α (hs i.val) (hs (i.val + 1)) (ht i.val) (ht (i.val + 1))]

def sameSums (N : ℕ) (σ τ : ℕ → ℝ) : Prop :=
  ∀ i < N, σ i + σ (i + 1) = τ i + τ (i + 1)

theorem mixed_iff {σ τ : ℕ → ℝ} (hs : Binary σ) (ht : Binary τ) (N : ℕ)
    {α : ℝ} (ha : 0 < α) :
    (array N cubicMixed α σ = array N cubicMixed α τ ↔ sameSums N σ τ) ∧
    (array N quinticMixed α σ = array N quinticMixed α τ ↔ sameSums N σ τ) := by
  have hz := (QuinticOrientation.z01_pos_iff α).mpr ha
  simp only [funext_iff, array, cubic_mixed α (hs _) (hs _), cubic_mixed α (ht _) (ht _),
    quintic_mixed α (hs _) (hs _), quintic_mixed α (ht _) (ht _), Fin.forall_iff,
    div_left_inj' (by norm_num : (3360 : ℝ) ≠ 0), div_left_inj' (by norm_num : (64 : ℝ) ≠ 0),
    mul_right_inj' hz.ne', mul_right_inj' (neg_ne_zero.mpr ha.ne'), sameSums, and_self]

/-- The only possible difference is an alternating vector. -/
theorem kernel_iff {N : ℕ} {σ τ : ℕ → ℝ} :
    sameSums N σ τ ↔ ∀ i ≤ N, σ i - τ i = (-1 : ℝ) ^ i * (σ 0 - τ 0) := by
  constructor
  · intro h i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      linarith [h i hi, ih (by omega)]
  · intro h i hi
    have step := h (i + 1) hi
    rw [pow_succ] at step
    linarith [h i hi.le]

theorem odd_injective {N : ℕ} (hn : Odd N) {σ τ : ℕ → ℝ}
    (hs : σ N = σ 0) (ht : τ N = τ 0) (h : sameSums N σ τ) :
    ∀ i ≤ N, σ i = τ i := by
  have e := kernel_iff.mp h N le_rfl
  rw [hs, ht, hn.neg_one_pow] at e
  have hz : σ 0 - τ 0 = 0 := by linarith
  intro i hi
  have f := kernel_iff.mp h i hi
  rw [hz, mul_zero] at f
  exact sub_eq_zero.mp f

/-- Among binary words any nontrivial ambiguity forces both words to alternate. -/
theorem alternating_only {N : ℕ} {σ τ : ℕ → ℝ} (hs : Binary σ) (ht : Binary τ)
    (h : sameSums N σ τ) (hne : ∃ i ≤ N, σ i ≠ τ i) :
    ∀ i ≤ N, σ i = (-1 : ℝ) ^ i * σ 0 ∧ τ i = -σ i := by
  have hz : σ 0 ≠ τ 0 := by
    obtain ⟨i, hi, ne⟩ := hne
    intro e
    have eq := kernel_iff.mp h i hi
    rw [e, sub_self, mul_zero] at eq
    exact ne (sub_eq_zero.mp eq)
  have opposite (i : ℕ) (hne : σ i - τ i ≠ 0) : τ i = -σ i := by
    have sq (x : ℕ → ℝ) (hx : Binary x) : x i ^ 2 = 1 := by
      rcases hx i with h | h <;> simp [h]
    have zero : (σ i - τ i) * (σ i + τ i) = 0 := by
      linarith [sq σ hs, sq τ ht]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (mul_eq_zero.mp zero).resolve_left hne)
  have initial := opposite 0 (sub_ne_zero.mpr hz)
  intro i hi
  have eq := kernel_iff.mp h i hi
  rw [initial] at eq
  have nonzero : σ i - τ i ≠ 0 := by
    rw [eq, ← initial]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz)
  have flip := opposite i nonzero
  rw [flip] at eq
  exact ⟨by linarith, flip⟩

/-- Even rings admit two distinct binary words with identical adjacent sums. -/
theorem even_collision {N : ℕ} (hn : Even N) :
    ∃ σ : ℕ → ℝ, Binary σ ∧ σ N = σ 0 ∧ σ 0 ≠ (-σ) 0 ∧ sameSums N σ (-σ) := by
  refine ⟨fun i ↦ (-1 : ℝ) ^ i, ?_, by simp [hn.neg_one_pow], by norm_num, ?_⟩
  · intro i
    rcases Nat.even_or_odd i with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  · intro i _
    simp [pow_succ]

/-- Since fewer than N links change sign, some adjacent sum is nonzero. -/
theorem distinguished {N m : ℕ} (h : 4 * m < N) {α : ℝ} (ha : 0 < α) :
    array N cubicMixed α (sign N m) ≠ array N cubicMixed α (-sign N m) ∧
    array N quinticMixed α (sign N m) ≠ array N quinticMixed α (-sign N m) := by
  obtain ⟨hc, hq⟩ := mixed_iff (binary N m) (binary N m).neg N ha
  rw [ne_eq, ne_eq, hc, hq, and_self]
  intro he
  have each : (range N).filter (fun i ↦ plus N m (i + 1) ≠ plus N m i) = range N := by
    refine filter_true_of_mem fun i hi heq ↦ ?_
    have eq := he i (mem_range.mp hi)
    simp only [Pi.neg_apply, sign, heq] at eq
    split at eq <;> norm_num at eq
  have count := change_count h
  rw [each, card_range] at count
  omega

end

end Mhd.HallLayer.ResonantReports
