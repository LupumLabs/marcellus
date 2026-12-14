import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite raw error boxes and recovery from a compact convex observation image. -/

namespace Max.FiniteProbeRecovery

open Matrix Set
open scoped BigOperators Pointwise

set_option autoImplicit false

abbrev Reads (n : ℕ) := Fin n → ℝ
abbrev Outcome (n : ℕ) := Reads n × ℝ

variable {n k : ℕ}

def errorBox (ε : Reads n) : Set (Reads n) :=
  {η | ∀ i, η i ∈ Set.Icc (-ε i) (ε i)}

theorem mem_errorBox {ε η : Reads n} :
    η ∈ errorBox ε ↔ ∀ i, |η i| ≤ ε i := by
  simp only [errorBox, mem_setOf_eq, mem_Icc, abs_le]

theorem errorBox_compact (ε : Reads n) : IsCompact (errorBox ε) :=
  isCompact_pi_infinite fun _ => isCompact_Icc

theorem errorBox_convex (ε : Reads n) : Convex ℝ (errorBox ε) := by
  have form : errorBox ε = Set.pi Set.univ (fun i => Set.Icc (-ε i) (ε i)) := by
    ext
    simp only [errorBox, mem_setOf_eq, Set.mem_pi, mem_univ, true_implies]
  rw [form]
  exact convex_pi fun i _ => convex_Icc (-ε i) (ε i)

def debit (ε c : Reads n) : ℝ := ∑ i, ε i * |c i|

theorem abs_dot_le_debit {ε η : Reads n} (c : Reads n) (bounded : η ∈ errorBox ε) :
    |c ⬝ᵥ η| ≤ debit ε c := by
  unfold dotProduct debit
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm (ε i)]
  exact mul_le_mul_of_nonneg_left (mem_errorBox.mp bounded i) (abs_nonneg _)

/-- Every raw error coordinate can take the adverse sign independently. -/
theorem debit_isGreatest {ε : Reads n} (nonnegative : ∀ i, 0 ≤ ε i) (c : Reads n) :
    IsGreatest ((fun η => c ⬝ᵥ η) '' errorBox ε) (debit ε c) := by
  let η (i : Fin n) := if 0 ≤ c i then ε i else -ε i
  have bounded : η ∈ errorBox ε := by
    apply mem_errorBox.mpr
    intro i
    by_cases h : 0 ≤ c i <;> simp [η, h, abs_of_nonneg (nonnegative i)]
  have reaches : c ⬝ᵥ η = debit ε c := by
    unfold dotProduct debit
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ c i
    · simp [η, h, abs_of_nonneg h, mul_comm]
    · simp [η, h, abs_of_neg (lt_of_not_ge h), mul_comm]
  refine ⟨⟨η, bounded, reaches⟩, ?_⟩
  rintro _ ⟨error, h, rfl⟩
  exact (le_abs_self _).trans (abs_dot_le_debit c h)

/-- The support function of a derived error set uses the original sensor basis. -/
theorem derived_debit_isGreatest {ε : Reads n} (nonnegative : ∀ i, 0 ≤ ε i)
    (T : Matrix (Fin k) (Fin n) ℝ) (c : Reads k) :
    IsGreatest ((fun η => c ⬝ᵥ (T *ᵥ η)) '' errorBox ε) (debit ε (Tᵀ *ᵥ c)) := by
  simp_rw [dotProduct_mulVec, ← mulVec_transpose]
  exact debit_isGreatest nonnegative _

/-- Two exact signals admit one recorded vector precisely when their raw
error intervals overlap coordinatewise. -/
theorem shared_report_iff (ε p q : Reads n) :
    (∃ η ∈ errorBox ε, ∃ ξ ∈ errorBox ε, p + η = q + ξ) ↔
      ∀ i, |p i - q i| ≤ 2 * ε i := by
  constructor
  · rintro ⟨η, hη, ξ, hξ, same⟩ i
    have eqn : p i + η i = q i + ξ i := congrFun same i
    obtain ⟨ηlo, ηhi⟩ := abs_le.mp (mem_errorBox.mp hη i)
    obtain ⟨ξlo, ξhi⟩ := abs_le.mp (mem_errorBox.mp hξ i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro overlap
    let η (i : Fin n) := (q i - p i) / 2
    let ξ (i : Fin n) := (p i - q i) / 2
    refine ⟨η, mem_errorBox.mpr ?_, ξ, mem_errorBox.mpr ?_, ?_⟩
    · intro i
      obtain ⟨lo, hi⟩ := abs_le.mp (overlap i)
      exact abs_le.mpr ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
    · intro i
      obtain ⟨lo, hi⟩ := abs_le.mp (overlap i)
      exact abs_le.mpr ⟨by dsimp [ξ]; linarith, by dsimp [ξ]; linarith⟩
    · funext i
      change p i + (q i - p i) / 2 = q i + (p i - q i) / 2
      ring

private def addError (n : ℕ) : Outcome n × Reads n →ₗ[ℝ] Outcome n where
  toFun p := (p.1.1 + p.2, p.1.2)
  map_add' p q := by
    apply Prod.ext
    · funext i
      change p.1.1 i + q.1.1 i + (p.2 i + q.2 i) =
        p.1.1 i + p.2 i + (q.1.1 i + q.2 i)
      ring
    · rfl
  map_smul' c p := by ext <;> simp [smul_add]

/-- The observed signal with its actual target and the complete raw error box. -/
def noisyImage (C : Set (Outcome n)) (ε : Reads n) : Set (Outcome n) :=
  addError n '' (C ×ˢ errorBox ε)

theorem noisyImage_compact {C : Set (Outcome n)} (compact : IsCompact C) (ε : Reads n) :
    IsCompact (noisyImage C ε) :=
  (compact.prod (errorBox_compact ε)).image (addError n).continuous_of_finiteDimensional

theorem noisyImage_convex {C : Set (Outcome n)} (convex : Convex ℝ C) (ε : Reads n) :
    Convex ℝ (noisyImage C ε) :=
  (convex.prod (errorBox_convex ε)).linear_image (addError n)

theorem noisyImage_nonempty {C : Set (Outcome n)} (nonempty : C.Nonempty)
    {ε : Reads n} (nonnegative : ∀ i, 0 ≤ ε i) :
    (noisyImage C ε).Nonempty := by
  have zero : (0 : Reads n) ∈ errorBox ε := mem_errorBox.mpr (by simpa using nonnegative)
  exact (nonempty.prod ⟨0, zero⟩).image _

/-- A target gap belongs to the slice when two outcomes share a transcript. -/
def gaps (observed : Set (Outcome n)) : Set ℝ :=
  {z | ((0 : Reads n), z) ∈ observed - observed}

private def fiber (observed : Set (Outcome n)) (y : Reads n) : Set ℝ :=
  {z | (y, z) ∈ observed}

private theorem fiber_compact {A : Set (Outcome n)} (compact : IsCompact A) (y : Reads n) :
    IsCompact (fiber A y) := by
  have closed : IsClosed {p : Outcome n | p.1 = y} :=
    isClosed_eq continuous_fst continuous_const
  have same : fiber A y = Prod.snd '' (A ∩ {p | p.1 = y}) := by
    ext t
    constructor
    · intro h
      exact ⟨(y, t), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨_, _⟩, ⟨h, rfl⟩, rfl⟩
      exact h
  rw [same]
  exact (compact.inter_right closed).image continuous_snd

private theorem compact_difference {A : Set (Outcome n)} (compact : IsCompact A) :
    IsCompact (A - A) := by
  rw [← Set.sub_image_prod]
  exact (compact.prod compact).image (continuous_fst.sub continuous_snd)

theorem gaps_greatest {A : Set (Outcome n)} (compact : IsCompact A) (nonempty : A.Nonempty) :
    ∃ w, IsGreatest (gaps A) w := by
  apply (fiber_compact (compact_difference compact) 0).exists_isGreatest
  obtain ⟨p, hp⟩ := nonempty
  refine ⟨0, ?_⟩
  change (0 : Outcome n) ∈ A - A
  simpa only [sub_self] using Set.sub_mem_sub hp hp

theorem mem_gaps {A : Set (Outcome n)} {w : ℝ} :
    w ∈ gaps A ↔ ∃ p ∈ A, ∃ q ∈ A, p.1 = q.1 ∧ w = p.2 - q.2 := by
  change ((0 : Reads n), w) ∈ A - A ↔ _
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, hp, q, hq, sub_eq_zero.mp (congrArg Prod.fst h), (congrArg Prod.snd h).symm⟩
  · rintro ⟨p, hp, q, hq, read, rfl⟩
    exact ⟨p, hp, q, hq, Prod.ext (sub_eq_zero.mpr read) rfl⟩

def riskLe (observed : Set (Outcome n)) (estimate : Reads n → ℝ) (r : ℝ) : Prop :=
  ∀ p ∈ observed, |estimate p.1 - p.2| ≤ r

/-- A common transcript forces half the target gap. The midpoint of each
attained fiber realizes this lower bound at the worst transcript. -/
theorem minimax_radius {A : Set (Outcome n)} (compact : IsCompact A) {w : ℝ}
    (width : IsGreatest (gaps A) w) :
    IsLeast {r | ∃ estimate, riskLe A estimate r} (w / 2) := by
  classical
  obtain ⟨major, hmajor, minor, hminor, agree, gap⟩ := mem_gaps.mp width.1
  have center (y : Reads n) : ∃ mid : ℝ,
      ∀ p ∈ A, p.1 = y → |mid - p.2| ≤ w / 2 := by
    by_cases h : (fiber A y).Nonempty
    · obtain ⟨lo, hlo⟩ := (fiber_compact compact y).exists_isLeast h
      obtain ⟨hi, hhi⟩ := (fiber_compact compact y).exists_isGreatest h
      have span : hi - lo ≤ w :=
        width.2 (mem_gaps.mpr ⟨(y, hi), hhi.1, (y, lo), hlo.1, rfl, rfl⟩)
      refine ⟨(lo + hi) / 2, ?_⟩
      intro p hp hy
      have target : p.2 ∈ fiber A y := by simpa [fiber, ← hy] using hp
      have low := hlo.2 target
      have high := hhi.2 target
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine ⟨0, ?_⟩
      intro p hp hy
      have target : p.2 ∈ fiber A y := by simpa [fiber, ← hy] using hp
      exact (h ⟨p.2, target⟩).elim
  choose estimate hEstimate using center
  refine ⟨⟨estimate, fun p hp => hEstimate p.1 p hp rfl⟩, ?_⟩
  rintro r ⟨f, sound⟩
  have first := neg_le_of_abs_le (sound major hmajor)
  have second := le_of_abs_le (sound minor hminor)
  rw [← agree] at second
  linarith

/-- A coefficient row bounds the signed difference with its read term removed. -/
def envelope (A : Set (Outcome n)) (c : Reads n) (w : ℝ) : Prop :=
  ∀ p ∈ A, p.2 - (c ⬝ᵥ p.1) ≤ w

private theorem linear_coordinates (f : Outcome n →L[ℝ] ℝ) (p : Outcome n) :
    f p = (∑ i, f (Pi.single i 1, 0) * p.1 i) + f (0, 1) * p.2 := by
  have split : p = (∑ i : Fin n, p.1 i • ((Pi.single i 1, 0) : Outcome n)) +
      p.2 • ((0, 1) : Outcome n) := by
    refine Prod.ext ?_ ?_
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    · simp [Prod.snd_sum]
  have eqn := congrArg f split
  simpa only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm] using eqn

/-- Exact fixed-design value. Separation supplies affine bounds arbitrarily
close to the greatest common-transcript gap, including zero-width errors. -/
theorem width_isGLB_envelopes {A : Set (Outcome n)} (compact : IsCompact A)
    (convex : Convex ℝ A) {w : ℝ} (width : IsGreatest (gaps A) w) :
    IsGLB {u | ∃ c, envelope (A - A) c u} w := by
  refine ⟨?_, ?_⟩
  · rintro u ⟨c, sound⟩
    simpa using sound (0, w) width.1
  · intro z lower
    by_contra! above
    have outside : ((0 : Reads n), z) ∉ A - A := fun h => (not_le_of_gt above) (width.2 h)
    obtain ⟨f, b, bound, separates⟩ :=
      geometric_hahn_banach_closed_point (convex.sub convex) (compact_difference compact).isClosed outside
    have vertical (t : ℝ) : f ((0 : Reads n), t) = f (0, 1) * t := by
      simpa using linear_coordinates f (0, t)
    have atWidth := bound (0, w) width.1
    rw [vertical] at atWidth separates
    have mulLt : f (0, 1) * w < f (0, 1) * z := atWidth.trans separates
    have positive : 0 < f (0, 1) := by
      by_contra! nonpos
      exact mulLt.not_ge (mul_le_mul_of_nonpos_left above.le nonpos)
    let c (i : Fin n) := -(f (Pi.single i 1, 0)) / f (0, 1)
    have identity (p : Outcome n) : f (0, 1) * (p.2 - (c ⬝ᵥ p.1)) = f p := by
      rw [linear_coordinates f p, mul_sub, dotProduct, Finset.mul_sum]
      have rows : (∑ i, f (0, 1) * (c i * p.1 i)) =
          -(∑ i, f (Pi.single i 1, 0) * p.1 i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [c]
        field_simp [positive.ne']
      rw [rows]
      ring
    have admitted : envelope (A - A) c (b / f (0, 1)) := by
      intro p hp
      apply (le_div_iff₀ positive).mpr
      rw [mul_comm, identity]
      exact (bound p hp).le
    have small : b / f (0, 1) < z :=
      (div_lt_iff₀ positive).mpr (by simpa [mul_comm] using separates)
    exact small.not_ge (lower ⟨c, admitted⟩)

private def residual (c : Reads n) (p : Outcome n) : ℝ := p.2 - (c ⬝ᵥ p.1)

private theorem residual_sub (c : Reads n) (p q : Outcome n) :
    residual c (p - q) = residual c p - residual c q := by
  simp only [residual, Prod.snd_sub, Prod.fst_sub, dotProduct_sub]
  ring

private theorem residual_addError (c : Reads n) (p : Outcome n) (η : Reads n) :
    residual c (addError n (p, η)) = residual c p - (c ⬝ᵥ η) := by
  change p.2 - (c ⬝ᵥ (p.1 + η)) = p.2 - (c ⬝ᵥ p.1) - (c ⬝ᵥ η)
  rw [dotProduct_add]
  ring

/-- A residual oscillation bound across the exact outcome set, including both
raw error contributions to a compatible pair. -/
def rawEnvelope (C : Set (Outcome n)) (ε c : Reads n) (u : ℝ) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, residual c p - residual c q + 2 * debit ε c ≤ u

theorem envelope_noisyImage_iff {C : Set (Outcome n)} {ε : Reads n}
    (nonnegative : ∀ i, 0 ≤ ε i) (c : Reads n) (u : ℝ) :
    envelope (noisyImage C ε - noisyImage C ε) c u ↔ rawEnvelope C ε c u := by
  constructor
  · intro sound p hp q hq
    obtain ⟨η, bounded, extreme⟩ := (debit_isGreatest nonnegative c).1
    change c ⬝ᵥ η = debit ε c at extreme
    have negative : -η ∈ errorBox ε :=
      mem_errorBox.mpr (by simpa only [Pi.neg_apply, abs_neg] using mem_errorBox.mp bounded)
    have lp : addError n (p, -η) ∈ noisyImage C ε := ⟨_, ⟨hp, negative⟩, rfl⟩
    have rq : addError n (q, η) ∈ noisyImage C ε := ⟨_, ⟨hq, bounded⟩, rfl⟩
    have limit := sound _ (Set.sub_mem_sub lp rq)
    change residual c (addError n (p, -η) - addError n (q, η)) ≤ u at limit
    rw [residual_sub, residual_addError, residual_addError, dotProduct_neg, extreme] at limit
    linarith
  · intro sound
    rintro _ ⟨_, ⟨⟨p, η⟩, ⟨hp, hη⟩, rfl⟩, _, ⟨⟨q, ξ⟩, ⟨hq, hξ⟩, rfl⟩, rfl⟩
    change residual c (addError n (p, η) - addError n (q, ξ)) ≤ u
    rw [residual_sub, residual_addError, residual_addError]
    have lo := neg_le_of_abs_le (abs_dot_le_debit c hη)
    have hi := le_of_abs_le (abs_dot_le_debit c hξ)
    linarith [sound p hp q hq]

/-- For a compact convex exact outcome set, half the worst noisy fiber width
is the unrestricted minimax radius. The raw envelope infimum equals that width. -/
theorem fixed_design_value {C : Set (Outcome n)} (compact : IsCompact C)
    (convex : Convex ℝ C) (nonempty : C.Nonempty) {ε : Reads n} (nonnegative : ∀ i, 0 ≤ ε i) :
    ∃ w, IsGreatest (gaps (noisyImage C ε)) w ∧
      IsLeast {r | ∃ f, riskLe (noisyImage C ε) f r} (w / 2) ∧
      IsGLB {u | ∃ c, rawEnvelope C ε c u} w := by
  have observedCompact := noisyImage_compact compact ε
  obtain ⟨w, width⟩ := gaps_greatest observedCompact (noisyImage_nonempty nonempty nonnegative)
  refine ⟨w, width, minimax_radius observedCompact width, ?_⟩
  simp_rw [← envelope_noisyImage_iff nonnegative]
  exact width_isGLB_envelopes observedCompact (noisyImage_convex convex ε) width

end Max.FiniteProbeRecovery
