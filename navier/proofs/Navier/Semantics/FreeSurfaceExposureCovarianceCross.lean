import Navier.Semantics.FreeSurfaceExposureCovarianceBall

/-! Cross-square evidence consists of bounds `m² ≤ P` on the cross moment and `t ≤ θ` on the
omitted variance. This file proves the enclosure, square-root-free acceptance and attainment,
the emptiness rule, the ball case `P = V B²`, the kernel’s joint path
on `m ∈ [-ρ, ρ]`, and the shell and tail composition with the split omitted band. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! ### A consistent zero change excludes a violation -/

/-- If the enclosure holds `0`, the rule cannot prove a violation. -/
theorem verdict_ne_violation_of_zero_mem {L U eps : ℝ} (h0 : (0 : ℝ) ∈ Icc L U) :
    verdict L U eps ≠ .violation := by
  intro h
  have hs := violation_sound h 0 h0
  rw [abs_zero] at hs
  exact absurd (verdict_violation_iff.mp h).1.2 (not_le.mpr hs)

/-! ### Cross-square enclosure -/

def crossSquareLower (V P : ℝ) : ℝ := max (-V) (-(2 * Real.sqrt P))

def crossSquareUpper (P θ : ℝ) : ℝ := 2 * Real.sqrt P + θ

/-- `m² ≤ P` and `t ≤ θ` give `max(-v, -2√P) ≤ 2 m + t ≤ 2√P + θ`. -/
theorem cross_square_enclosure {v t m P θ : ℝ} (h : Admissible v t m) (hm : m ^ 2 ≤ P)
    (ht : t ≤ θ) : 2 * m + t ∈ Icc (crossSquareLower v P) (crossSquareUpper P θ) := by
  have hb := abs_le.mp (Real.abs_le_sqrt hm)
  have ht0 := h.omitted
  exact ⟨by unfold crossSquareLower; exact max_le h.floor (by linarith [hb.1]),
    by unfold crossSquareUpper; linarith [hb.2]⟩

/-- The decision form with `v ≤ V`. -/
theorem cross_square_mem {v t m V P θ : ℝ} (h : Admissible v t m) (hv : v ≤ V) (hm : m ^ 2 ≤ P)
    (ht : t ≤ θ) : 2 * m + t ∈ Icc (crossSquareLower V P) (crossSquareUpper P θ) := by
  have hc := cross_square_enclosure h hm ht
  refine ⟨le_trans ?_ hc.1, hc.2⟩
  unfold crossSquareLower
  exact max_le_max (by linarith) le_rfl

/-- H26: `θ ≤ eps` and `4 P ≤ (eps - θ)²` give `|2 m + t| ≤ eps`, without roots. -/
theorem cross_square_accept {v t m P θ eps : ℝ} (h : Admissible v t m) (hm : m ^ 2 ≤ P)
    (ht : t ≤ θ) (hθ : θ ≤ eps) (hP : 4 * P ≤ (eps - θ) ^ 2) : |2 * m + t| ≤ eps := by
  have hsq : (2 * m) ^ 2 ≤ (eps - θ) ^ 2 := by nlinarith
  have hb := abs_le_of_sq_le_sq' hsq (by linarith)
  have ht0 := h.omitted
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

theorem crossSquareUpper_le_iff {P θ eps : ℝ} (hP : 0 ≤ P) :
    crossSquareUpper P θ ≤ eps ↔ θ ≤ eps ∧ 4 * P ≤ (eps - θ) ^ 2 := by
  unfold crossSquareUpper
  have hs := Real.sqrt_nonneg P
  have hss := Real.sq_sqrt hP
  constructor
  · intro hU
    refine ⟨by linarith, ?_⟩
    have h2 : 2 * Real.sqrt P ≤ eps - θ := by linarith
    calc 4 * P = (2 * Real.sqrt P) ^ 2 := by rw [mul_pow, hss]; norm_num
      _ ≤ (eps - θ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  · rintro ⟨h1, h2⟩
    have hsq : (2 * Real.sqrt P) ^ 2 ≤ (eps - θ) ^ 2 := by rw [mul_pow, hss]; linarith
    have := (abs_le_of_sq_le_sq' hsq (by linarith)).2
    linarith

/-- H26: the square-root-free test is exactly the acceptance of the enclosure. -/
theorem cross_square_accept_iff {V P θ eps : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (hθ : 0 ≤ θ)
    (he : 0 ≤ eps) :
    verdict (crossSquareLower V P) (crossSquareUpper P θ) eps = .accept ↔
      θ ≤ eps ∧ 4 * P ≤ (eps - θ) ^ 2 := by
  rw [verdict_accept_iff, ← crossSquareUpper_le_iff hP]
  have hs := Real.sqrt_nonneg P
  constructor
  · rintro ⟨_, _, hU⟩
    exact hU
  · intro hU
    have hU' : 2 * Real.sqrt P + θ ≤ eps := hU
    refine ⟨⟨?_, he⟩, ?_, hU⟩
    · unfold crossSquareLower crossSquareUpper
      exact max_le (by linarith) (by linarith)
    · unfold crossSquareLower
      exact le_max_of_le_right (by linarith)

/-- The zero omitted field, `(v, t, m) = (V, 0, 0)`, lies in the class with change `0`. -/
theorem crossSquare_zero_mem {V P θ : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (hθ : 0 ≤ θ) :
    (0 : ℝ) ∈ Icc (crossSquareLower V P) (crossSquareUpper P θ) := by
  have h := cross_square_mem (⟨hV, le_rfl, by simp⟩ : Admissible V 0 0) le_rfl
    (by simpa using hP) hθ
  rwa [show (2 * 0 + 0 : ℝ) = 0 by norm_num] at h

/-- H26: the cross-square rule never proves a violation, because the zero omitted field is in
the class. -/
theorem cross_square_never_violation {V P θ eps : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (hθ : 0 ≤ θ) :
    verdict (crossSquareLower V P) (crossSquareUpper P θ) eps ≠ .violation :=
  verdict_ne_violation_of_zero_mem (crossSquare_zero_mem hV hP hθ)

/-- H26: with `P ≤ V θ` the upper end is attained by `v = V`, `t = θ`, `m = √P`. -/
theorem cross_square_upper_attained {V P θ : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (hθ : 0 ≤ θ)
    (hPV : P ≤ V * θ) :
    Admissible V θ (Real.sqrt P) ∧ Real.sqrt P ^ 2 ≤ P ∧
      2 * Real.sqrt P + θ = crossSquareUpper P θ := by
  have hss := Real.sq_sqrt hP
  exact ⟨⟨hV, hθ, by rw [hss]; exact hPV⟩, hss.le, rfl⟩

/-- H26, sharp: when the test fails and `P ≤ V θ`, a source in the class exceeds `eps`. -/
theorem cross_square_accept_sharp {V P θ eps : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (hθ : 0 ≤ θ)
    (hPV : P ≤ V * θ) (hfail : ¬ (θ ≤ eps ∧ 4 * P ≤ (eps - θ) ^ 2)) :
    ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ m ^ 2 ≤ P ∧ t ≤ θ ∧ eps < |2 * m + t| := by
  obtain ⟨hadm, hm, heq⟩ := cross_square_upper_attained hV hP hθ hPV
  refine ⟨V, θ, Real.sqrt P, hadm, le_rfl, hm, le_rfl, ?_⟩
  rw [← crossSquareUpper_le_iff hP, not_le] at hfail
  rw [heq]
  exact hfail.trans_le (le_abs_self _)

/-- The ball premise is a cross-square premise: `m² ≤ V B²`. -/
theorem ball_as_cross_square {v t m V B : ℝ} (h : Admissible v t m) (hv : v ≤ V)
    (ht : t ≤ B ^ 2) : m ^ 2 ≤ V * B ^ 2 :=
  (h.cross_sq_le_retained_upper hv).trans (mul_le_mul_of_nonneg_left ht (h.retained.trans hv))

/-! ### Cross decision -/

/-- Rejects `V < 0`, `P < 0` or `θ < 0`, for which no source fits, then applies the rule to the
cross-square enclosure. -/
def crossDecision (V P θ eps : ℝ) : Verdict :=
  open Classical in
  if V < 0 ∨ P < 0 ∨ θ < 0 then .rejected
  else verdict (crossSquareLower V P) (crossSquareUpper P θ) eps

theorem crossDecision_eq {V P θ eps : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (hθ : 0 ≤ θ) :
    crossDecision V P θ eps = verdict (crossSquareLower V P) (crossSquareUpper P θ) eps := by
  unfold crossDecision
  rw [if_neg (by push Not; exact ⟨hV, hP, hθ⟩)]

theorem crossDecision_guard {V P θ eps : ℝ} (h : crossDecision V P θ eps ≠ .rejected) :
    0 ≤ V ∧ 0 ≤ P ∧ 0 ≤ θ := by
  unfold crossDecision at h
  split_ifs at h with h1
  · exact absurd rfl h
  · push Not at h1
    exact h1

theorem crossDecision_accept_sound {V P θ eps v t m : ℝ} (h : crossDecision V P θ eps = .accept)
    (src : Admissible v t m) (hv : v ≤ V) (hm : m ^ 2 ≤ P) (ht : t ≤ θ) : |2 * m + t| ≤ eps := by
  obtain ⟨hV, hP, hθ⟩ := crossDecision_guard (by rw [h]; decide)
  rw [crossDecision_eq hV hP hθ] at h
  exact accept_sound h _ (cross_square_mem src hv hm ht)

theorem crossDecision_ne_violation (V P θ eps : ℝ) : crossDecision V P θ eps ≠ .violation := by
  intro h
  obtain ⟨hV, hP, hθ⟩ := crossDecision_guard (by rw [h]; decide)
  rw [crossDecision_eq hV hP hθ] at h
  exact cross_square_never_violation hV hP hθ h

theorem crossDecision_accept_iff {V P θ eps : ℝ} (hV : 0 ≤ V) (hP : 0 ≤ P) (hθ : 0 ≤ θ)
    (he : 0 ≤ eps) : crossDecision V P θ eps = .accept ↔ θ ≤ eps ∧ 4 * P ≤ (eps - θ) ^ 2 := by
  rw [crossDecision_eq hV hP hθ]
  exact cross_square_accept_iff hV hP hθ he

/-- With `eps ≥ 0`, rejection means that no source fits. -/
theorem crossDecision_rejected {V P θ eps : ℝ} (h : crossDecision V P θ eps = .rejected)
    (he : 0 ≤ eps) : ¬ ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ m ^ 2 ≤ P ∧ t ≤ θ := by
  rintro ⟨v, t, m, src, hv, hm, ht⟩
  have hV := src.retained.trans hv
  have hP := (sq_nonneg m).trans hm
  have hθ := src.omitted.trans ht
  rw [crossDecision_eq hV hP hθ] at h
  have h0 := crossSquare_zero_mem hV hP hθ
  rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h1 | h1
  · linarith [h0.1, h0.2]
  · linarith

/-- A decision that does not reject has a source, so soundness is never vacuous. -/
theorem crossDecision_nonempty {V P θ eps : ℝ} (h : crossDecision V P θ eps ≠ .rejected) :
    ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ m ^ 2 ≤ P ∧ t ≤ θ := by
  obtain ⟨hV, hP, hθ⟩ := crossDecision_guard h
  exact ⟨V, 0, 0, ⟨hV, le_rfl, by simp⟩, le_rfl, by simpa using hP, hθ⟩

/-- The ball is the instance `P = V B²`, `θ = B²`: the two decisions accept together. -/
theorem ballDecision_accept_iff_cross {V B eps : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) (he : 0 ≤ eps) :
    ballDecision V B eps = .accept ↔ crossDecision V (V * B ^ 2) (B ^ 2) eps = .accept := by
  rw [ballDecision_accept_iff hV hB he,
    crossDecision_accept_iff hV (by positivity) (by positivity) he,
    show 4 * (V * B ^ 2) = 4 * V * B ^ 2 by ring]

/-! ### The kernel path: the joint verdict on `m ∈ [-ρ, ρ]`, `t ∈ [0, θ]` -/

theorem jointVerdict_guard {V mlo mhi tlo thi eps : ℝ}
    (h : jointVerdict V mlo mhi tlo thi eps ≠ .rejected) :
    0 ≤ eps ∧ 0 ≤ V ∧ mlo ≤ mhi ∧ tlo ≤ thi ∧ ¬ JointEmpty V mlo mhi thi := by
  unfold jointVerdict at h
  split_ifs at h with h1
  · exact absurd rfl h
  all_goals
    push Not at h1
    exact h1

/-- `ρ = min μ root` with `V θ ≤ root²` bounds `|m|` in both clamp branches. -/
theorem cross_radius_mem {v t m V θ μ root : ℝ} (h : Admissible v t m) (hv : v ≤ V)
    (ht : t ≤ θ) (hμ : |m| ≤ μ) (hr0 : 0 ≤ root) (hr : V * θ ≤ root ^ 2) :
    m ∈ Icc (-(min μ root)) (min μ root) := by
  have hmr : |m| ≤ root := abs_le_of_sq_le_sq ((h.cross_sq_le_upper hv ht).trans hr) hr0
  exact abs_le.mp (le_min hμ hmr)

/-- The root word covers the Cauchy-Schwarz bound: `0 ≤ root` and `V θ ≤ root²`. -/
def RootCovers (V θ root : ℝ) : Prop := 0 ≤ root ∧ V * θ ≤ root ^ 2

/-- The kernel's cross verdict. `root` is only a square-root-free stand-in for `√(V θ)` supplied
by the producer (the kernel's `ceil_sqrt`). The verdict checks `0 ≤ root` and `V θ ≤ root²` and
rejects an invalid root before clamping; then it is the joint verdict on `m ∈ [-ρ, ρ]`,
`t ∈ [0, θ]` with `ρ = min μ root`. -/
def crossJointVerdict (V μ root θ eps : ℝ) : Verdict :=
  open Classical in
  if ¬ RootCovers V θ root then .rejected
  else jointVerdict V (-(min μ root)) (min μ root) 0 θ eps

theorem crossJointVerdict_root {V μ root θ eps : ℝ}
    (h : crossJointVerdict V μ root θ eps ≠ .rejected) : RootCovers V θ root := by
  by_contra hc
  apply h
  unfold crossJointVerdict
  rw [if_pos hc]

theorem crossJointVerdict_eq {V μ root θ eps : ℝ} (h : RootCovers V θ root) :
    crossJointVerdict V μ root θ eps = jointVerdict V (-(min μ root)) (min μ root) 0 θ eps := by
  unfold crossJointVerdict
  rw [if_neg (not_not.mpr h)]

/-- Soundness from facts about the source alone: the verdict has checked the root. -/
theorem crossJointVerdict_accept_sound {V μ root θ eps v t m : ℝ}
    (hj : crossJointVerdict V μ root θ eps = .accept) (h : Admissible v t m) (hv : v ≤ V)
    (ht : t ≤ θ) (hμ : |m| ≤ μ) : |2 * m + t| ≤ eps := by
  have hroot := crossJointVerdict_root (by rw [hj]; decide)
  rw [crossJointVerdict_eq hroot] at hj
  exact jointVerdict_accept_sound hj h hv (cross_radius_mem h hv ht hμ hroot.1 hroot.2)
    ⟨h.omitted, ht⟩

/-- The kernel's cross verdict never proves a violation: the zero omitted field is in the box. -/
theorem crossJointVerdict_ne_violation (V μ root θ eps : ℝ) :
    crossJointVerdict V μ root θ eps ≠ .violation := by
  intro h
  have hroot := crossJointVerdict_root (by rw [h]; decide)
  rw [crossJointVerdict_eq hroot] at h
  obtain ⟨he, hV, hρ, hθ, _⟩ := jointVerdict_guard (by rw [h]; decide)
  have hs := jointVerdict_violation_sound h (⟨le_rfl, le_rfl, by simp⟩ : Admissible 0 0 0) hV
    ⟨by linarith, by linarith⟩ ⟨le_rfl, hθ⟩
  norm_num at hs
  linarith

/-- The cross-square test with `P = μ²` and a covering root implies the kernel's acceptance. -/
theorem crossJointVerdict_accept_of_cross {V μ root θ eps : ℝ} (hV : 0 ≤ V) (hμ : 0 ≤ μ)
    (hroot : RootCovers V θ root) (hθ0 : 0 ≤ θ) (hθ : θ ≤ eps)
    (hP : 4 * μ ^ 2 ≤ (eps - θ) ^ 2) : crossJointVerdict V μ root θ eps = .accept := by
  have h2μ : 2 * μ ≤ eps - θ :=
    (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  have hρ : min μ root ≤ μ := min_le_left _ _
  have hρ0 : 0 ≤ min μ root := le_min hμ hroot.1
  rw [crossJointVerdict_eq hroot]
  exact jointVerdict_eq_accept (by linarith) hV (by linarith) hθ0 hθ0 (Or.inl (by linarith))
    (Or.inl hρ0) (Or.inl (by linarith)) (Or.inl (by linarith))

/-- With `eps ≥ 0` and a covering root, rejection means that no source fits; an invalid root is
rejected as malformed. -/
theorem crossJointVerdict_rejected {V μ root θ eps : ℝ}
    (h : crossJointVerdict V μ root θ eps = .rejected) (he : 0 ≤ eps)
    (hroot : RootCovers V θ root) :
    ¬ ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ |m| ≤ μ ∧ t ≤ θ := by
  rintro ⟨v, t, m, src, hv, hm, ht⟩
  rw [crossJointVerdict_eq hroot] at h
  have hμ : 0 ≤ μ := (abs_nonneg m).trans hm
  have hρ0 : 0 ≤ min μ root := le_min hμ hroot.1
  have hV := src.retained.trans hv
  have hθ := src.omitted.trans ht
  unfold jointVerdict at h
  rw [if_neg] at h
  · split_ifs at h
  · push Not
    refine ⟨he, hV, by linarith, hθ, ?_⟩
    rintro (h1 | ⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith

theorem crossJointVerdict_nonempty {V μ root θ eps : ℝ}
    (h : crossJointVerdict V μ root θ eps ≠ .rejected) :
    ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ |m| ≤ μ ∧ t ≤ θ := by
  have hroot := crossJointVerdict_root h
  rw [crossJointVerdict_eq hroot] at h
  obtain ⟨_, hV, hρ, hθ, _⟩ := jointVerdict_guard h
  have hμ : 0 ≤ μ := by linarith [min_le_left μ root]
  exact ⟨V, 0, 0, ⟨hV, le_rfl, by simp⟩, le_rfl, by simpa using hμ, by linarith⟩

/-! ### Shell and tail -/

/-- Scalar core: shell value `S`, tail terms `x = ⟪a, b∞⟫`, `y = ⟪b₀, b∞⟫`, `τ = ‖b∞‖²` with
`y² ≤ t₀ τ`, and a root word `ν` with `T₀ θ ≤ ν²`. -/
theorem shell_tail_scalar {S x y t0 τ Ls Us T0 μ ν θ : ℝ} (hS : S ∈ Icc Ls Us) (ht0 : 0 ≤ t0)
    (hT0 : t0 ≤ T0) (hτ0 : 0 ≤ τ) (hτ : τ ≤ θ) (hy : y ^ 2 ≤ t0 * τ) (hx : |x| ≤ μ)
    (hν : 0 ≤ ν) (hνsq : T0 * θ ≤ ν ^ 2) :
    S + (2 * x + 2 * y + τ) ∈ Icc (Ls - 2 * μ - 2 * ν) (Us + 2 * μ + 2 * ν + θ) := by
  have hyν : y ^ 2 ≤ ν ^ 2 := hy.trans ((mul_le_mul hT0 hτ hτ0 (ht0.trans hT0)).trans hνsq)
  have hyb := abs_le_of_sq_le_sq' hyν hν
  have hxb := abs_le.mp hx
  exact ⟨by linarith [hS.1, hyb.1, hxb.1], by linarith [hS.2, hyb.2, hxb.2]⟩

/-- Split band, scalar: `t₀ + 2 y + τ ≤ (√t₀ + √θ)²`. -/
theorem split_band_scalar {t0 τ y θ : ℝ} (ht0 : 0 ≤ t0) (hτ : 0 ≤ τ) (hy : y ^ 2 ≤ t0 * τ)
    (hθ : τ ≤ θ) : t0 + 2 * y + τ ≤ (Real.sqrt t0 + Real.sqrt θ) ^ 2 := by
  have ha := Real.sq_sqrt ht0
  have hb := Real.sq_sqrt (hτ.trans hθ)
  have hc := Real.sq_sqrt hτ
  have hy' : y ≤ Real.sqrt t0 * Real.sqrt τ := by
    have h := Real.abs_le_sqrt hy
    rw [Real.sqrt_mul ht0] at h
    exact (le_abs_self y).trans h
  have hτθ : Real.sqrt τ ≤ Real.sqrt θ := Real.sqrt_le_sqrt hθ
  nlinarith [Real.sqrt_nonneg t0, Real.sqrt_nonneg τ,
    mul_le_mul_of_nonneg_left hτθ (Real.sqrt_nonneg t0)]

/-- Split band, root word: `t₀ ≤ T₀` and `T₀ θ ≤ ν²` give `t₀ + 2 y + τ ≤ T₀ + 2 ν + θ`. -/
theorem split_band_word {t0 τ y θ T0 ν : ℝ} (ht0 : 0 ≤ t0) (hτ : 0 ≤ τ) (hy : y ^ 2 ≤ t0 * τ)
    (hθ : τ ≤ θ) (hT0 : t0 ≤ T0) (hν : 0 ≤ ν) (hνsq : T0 * θ ≤ ν ^ 2) :
    t0 + 2 * y + τ ≤ T0 + 2 * ν + θ := by
  have hyν : y ^ 2 ≤ ν ^ 2 := hy.trans ((mul_le_mul hT0 hθ hτ (ht0.trans hT0)).trans hνsq)
  linarith [(abs_le_of_sq_le_sq' hyν hν).2]

section ShellTail

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem shell_tail_split (a b0 binf : F) :
    ‖a + b0 + binf‖ ^ 2 - ‖a‖ ^ 2 =
      (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2) + (2 * ⟪a, binf⟫_ℝ + 2 * ⟪b0, binf⟫_ℝ + ‖binf‖ ^ 2) := by
  rw [add_assoc, exposure_change, inner_add_right, norm_add_sq_real]
  ring

/-- Around the shell part `2⟪a, b₀⟫ + ‖b₀‖²`, the tail moves the
change by at most `2 μ + 2 ‖b₀‖ √θ` down and `2 μ + 2 ‖b₀‖ √θ + θ` up. -/
theorem shell_tail_change (a b0 binf : F) {μ θ : ℝ} (hμ : |⟪a, binf⟫_ℝ| ≤ μ)
    (hθ : ‖binf‖ ^ 2 ≤ θ) :
    ‖a + b0 + binf‖ ^ 2 - ‖a‖ ^ 2 - (2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2) ∈
      Icc (-(2 * μ) - 2 * ‖b0‖ * Real.sqrt θ) (2 * μ + 2 * ‖b0‖ * Real.sqrt θ + θ) := by
  have hsplit := shell_tail_split a b0 binf
  have hn : ‖binf‖ ≤ Real.sqrt θ := by
    have h := Real.abs_le_sqrt hθ
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hy : |⟪b0, binf⟫_ℝ| ≤ ‖b0‖ * Real.sqrt θ :=
    (abs_real_inner_le_norm b0 binf).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hyb := abs_le.mp hy
  have hxb := abs_le.mp hμ
  have hτ := sq_nonneg ‖binf‖
  constructor <;> linarith

/-- Composition: a shell enclosure `[Ls, Us]` with `‖b₀‖² ≤ T₀` and a cross bound for the tail
give an enclosure of the total change. -/
theorem shell_tail_mem {a b0 binf : F} {Ls Us T0 μ ν θ : ℝ}
    (hs : 2 * ⟪a, b0⟫_ℝ + ‖b0‖ ^ 2 ∈ Icc Ls Us) (h0 : ‖b0‖ ^ 2 ≤ T0)
    (hμ : |⟪a, binf⟫_ℝ| ≤ μ) (hθ : ‖binf‖ ^ 2 ≤ θ) (hν : 0 ≤ ν) (hνsq : T0 * θ ≤ ν ^ 2) :
    ‖a + b0 + binf‖ ^ 2 - ‖a‖ ^ 2 ∈ Icc (Ls - 2 * μ - 2 * ν) (Us + 2 * μ + 2 * ν + θ) := by
  rw [shell_tail_split]
  exact shell_tail_scalar hs (sq_nonneg _) h0 (sq_nonneg _) hθ (cross_sq_le b0 binf) hμ hν hνsq

/-- Split omitted band: `V(s₀ + s∞) ≤ (√V(s₀) + √θ∞)²`. -/
theorem split_omitted_variance (b0 binf : F) {θ : ℝ} (hθ : ‖binf‖ ^ 2 ≤ θ) :
    ‖b0 + binf‖ ^ 2 ≤ (Real.sqrt (‖b0‖ ^ 2) + Real.sqrt θ) ^ 2 := by
  rw [norm_add_sq_real]
  exact split_band_scalar (sq_nonneg _) (sq_nonneg _) (cross_sq_le b0 binf) hθ

end ShellTail

/-! ### Shell-tail decision on a moment box -/

/-- The shell interval: `0` on the pinned stratum `omittedUpper = 0`, where every shell source has
`ΔV = 0`, else the interval evaluation of `MomentBox`. -/
def shellLower (w : MomentBox) : ℝ := if w.omittedUpper = 0 then 0 else w.lower

def shellUpper (w : MomentBox) : ℝ := if w.omittedUpper = 0 then 0 else w.upper

def shellTailLower (w : MomentBox) (μ ν : ℝ) : ℝ := shellLower w - 2 * μ - 2 * ν

def shellTailUpper (w : MomentBox) (μ ν θ : ℝ) : ℝ := shellUpper w + 2 * μ + 2 * ν + θ

/-- Moment-level sources: shell moments in the box with an admissible shell triple for some
retained variance `v`, so zero shell variance forces zero retained-to-shell covariance; tail terms
`x = ⟪a, b∞⟫`, `y = ⟪b₀, b∞⟫`, `τ = ‖b∞‖²` with `|x| ≤ μ`, `x² ≤ v τ`, `0 ≤ τ ≤ θ` and
`y² ≤ t₀ τ`. A conservative relaxation: only pairwise Cauchy-Schwarz bounds, not positive
semidefiniteness of the Gram of `(a, b₀, b∞)`. `Weights.shellTail_source` maps weighted fields
into it, and it admits tuples no weighted fields produce, for example unit variances with all
three covariances `-1`. -/
def ShellTailSource (w : MomentBox) (μ θ v er es ers ess x y τ : ℝ) : Prop :=
  w.Encloses er es ers ess ∧ Admissible v (ess - es ^ 2) (ers - er * es) ∧ |x| ≤ μ ∧
    x ^ 2 ≤ v * τ ∧ 0 ≤ τ ∧ τ ≤ θ ∧ y ^ 2 ≤ (ess - es ^ 2) * τ

/-- The change of a moment-level source. -/
def shellTailChange (er es ers ess x y τ : ℝ) : ℝ :=
  2 * (ers - er * es) + (ess - es ^ 2) + (2 * x + 2 * y + τ)

theorem shell_mem {w : MomentBox} {v er es ers ess : ℝ} (henc : w.Encloses er es ers ess)
    (src : Admissible v (ess - es ^ 2) (ers - er * es)) :
    2 * (ers - er * es) + (ess - es ^ 2) ∈ Icc (shellLower w) (shellUpper w) := by
  unfold shellLower shellUpper
  split_ifs with h0
  · rw [MomentBox.change_zero_of_omittedUpper_zero h0 henc src]
    exact ⟨le_rfl, le_rfl⟩
  · exact w.change_mem henc (by linarith [src.omitted])

theorem shellTail_mem {w : MomentBox} {μ ν θ v er es ers ess x y τ : ℝ}
    (src : ShellTailSource w μ θ v er es ers ess x y τ) (hν : 0 ≤ ν)
    (hνsq : w.omittedUpper * θ ≤ ν ^ 2) :
    shellTailChange er es ers ess x y τ ∈ Icc (shellTailLower w μ ν) (shellTailUpper w μ ν θ) := by
  obtain ⟨hbox, hadm, hx, -, hτ0, hτ, hy⟩ := src
  have hs : es ^ 2 ≤ ess := by linarith [hadm.omitted]
  exact shell_tail_scalar (shell_mem hbox hadm) hadm.omitted (w.omitted_mem hbox hs).2 hτ0 hτ hy
    hx hν hνsq

/-- Rejects whatever `MomentBox.decision` rejects on the shell box (malformed words, an empty
omitted interval, an empty pinned stratum, `eps < 0`, an empty interval), `μ < 0` or `θ < 0`, for
which no tail fits, and a root word with `ν < 0` or `ν² < T₀ θ`, which is malformed; `ν` is the
square-root-free stand-in for `√(T₀ θ)`. Then applies the rule to the shell-tail interval. -/
def shellTailDecision (w : MomentBox) (μ ν θ eps : ℝ) : Verdict :=
  open Classical in
  if w.decision eps = .rejected ∨ μ < 0 ∨ θ < 0 ∨ ν < 0 ∨ ν ^ 2 < w.omittedUpper * θ then
    .rejected
  else verdict (shellTailLower w μ ν) (shellTailUpper w μ ν θ) eps

theorem shellTailDecision_guard {w : MomentBox} {μ ν θ eps : ℝ}
    (h : shellTailDecision w μ ν θ eps ≠ .rejected) :
    w.decision eps ≠ .rejected ∧ 0 ≤ μ ∧ 0 ≤ θ ∧ 0 ≤ ν ∧ w.omittedUpper * θ ≤ ν ^ 2 := by
  unfold shellTailDecision at h
  split_ifs at h with h1
  · exact absurd rfl h
  · push Not at h1
    exact h1

theorem shellTailDecision_eq {w : MomentBox} {μ ν θ eps : ℝ}
    (h : shellTailDecision w μ ν θ eps ≠ .rejected) :
    shellTailDecision w μ ν θ eps = verdict (shellTailLower w μ ν) (shellTailUpper w μ ν θ) eps := by
  unfold shellTailDecision at h ⊢
  split_ifs at h ⊢
  · exact absurd rfl h
  · rfl

theorem shellTailDecision_accept_sound {w : MomentBox} {μ ν θ eps v er es ers ess x y τ : ℝ}
    (h : shellTailDecision w μ ν θ eps = .accept)
    (src : ShellTailSource w μ θ v er es ers ess x y τ) :
    |shellTailChange er es ers ess x y τ| ≤ eps := by
  have hnr : shellTailDecision w μ ν θ eps ≠ .rejected := by rw [h]; decide
  obtain ⟨-, -, -, hν, hνsq⟩ := shellTailDecision_guard hnr
  rw [shellTailDecision_eq hnr] at h
  exact accept_sound h _ (shellTail_mem src hν hνsq)

theorem shellTailDecision_violation_sound {w : MomentBox} {μ ν θ eps v er es ers ess x y τ : ℝ}
    (h : shellTailDecision w μ ν θ eps = .violation)
    (src : ShellTailSource w μ θ v er es ers ess x y τ) :
    eps < |shellTailChange er es ers ess x y τ| := by
  have hnr : shellTailDecision w μ ν θ eps ≠ .rejected := by rw [h]; decide
  obtain ⟨-, -, -, hν, hνsq⟩ := shellTailDecision_guard hnr
  rw [shellTailDecision_eq hnr] at h
  exact violation_sound h _ (shellTail_mem src hν hνsq)

/-- With `eps ≥ 0` and a well-formed root word, rejection means that no source fits; every
rejection class of `MomentBox.decision` carries over. -/
theorem shellTailDecision_rejected {w : MomentBox} {μ ν θ eps : ℝ}
    (h : shellTailDecision w μ ν θ eps = .rejected) (he : 0 ≤ eps) (hν : 0 ≤ ν)
    (hνsq : w.omittedUpper * θ ≤ ν ^ 2) :
    ¬ ∃ v er es ers ess x y τ : ℝ, ShellTailSource w μ θ v er es ers ess x y τ := by
  rintro ⟨v, er, es, ers, ess, x, y, τ, src⟩
  have hmem := shellTail_mem src hν hνsq
  obtain ⟨hbox, hadm, hx, -, hτ0, hτ, -⟩ := src
  unfold shellTailDecision at h
  split_ifs at h with h1
  · rcases h1 with h1 | h1 | h1 | h1 | h1
    · exact MomentBox.decision_rejected h1 he ⟨er, es, ers, ess, v, hbox, hadm⟩
    · linarith [abs_nonneg x]
    · linarith
    · linarith
    · linarith
  · rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h2 | h2
    · linarith [hmem.1, hmem.2]
    · linarith

/-- The box's square lower end is attained inside `[sLo, sHi]`. -/
theorem squareLower_attained {blo bhi : ℝ} (h : blo ≤ bhi) :
    ∃ b ∈ Icc blo bhi, b ^ 2 = squareLower blo bhi := by
  unfold squareLower
  split_ifs with h0
  · exact ⟨0, h0, by norm_num⟩
  · rcases not_and_or.mp h0 with h1 | h1 <;> push Not at h1
    · exact ⟨blo, ⟨le_rfl, h⟩, (min_eq_left (by nlinarith)).symm⟩
    · exact ⟨bhi, ⟨h, le_rfl⟩, (min_eq_right (by nlinarith)).symm⟩

/-- A shell box that `MomentBox.decision` does not reject holds an admissible shell source: off
the pinned stratum the omitted variance is positive and any cross fits; on it `0` lies in the
pinned cross interval, which every pair `(E r, E[r s])` of the box sweeps. -/
theorem shell_source_of_decision {w : MomentBox} {eps : ℝ} (h : w.decision eps ≠ .rejected) :
    ∃ er es ers ess v : ℝ, w.Encloses er es ers ess ∧
      Admissible v (ess - es ^ 2) (ers - er * es) := by
  have hg : ¬ (w.rHi < w.rLo ∨ w.sHi < w.sLo ∨ w.rsHi < w.rsLo ∨ w.ssHi < w.ssLo ∨
      w.omittedUpper < w.omittedLower ∨ w.PinnedEmpty) := by
    intro h1
    apply h
    unfold MomentBox.decision
    rw [if_pos h1]
  push Not at hg
  obtain ⟨hr, hs, hrs, hss, hq, hpin⟩ := hg
  obtain ⟨b, hb, hbsq⟩ := squareLower_attained hs
  have hq0 : 0 ≤ w.omittedUpper := (le_max_left _ _).trans hq
  have ht : w.ssHi - b ^ 2 = w.omittedUpper := by
    rw [hbsq]
    rfl
  by_cases h0 : w.omittedUpper = 0
  · have hpinned : b = w.pinnedMean :=
      (MomentBox.omitted_zero_pins h0 ⟨⟨le_rfl, hr⟩, hb, ⟨le_rfl, hrs⟩, ⟨hss, le_rfl⟩⟩
        (by linarith)).1
    have hcross : w.pinnedCrossLower ≤ 0 ∧ 0 ≤ w.pinnedCrossUpper := by
      have hn : ¬ (0 < w.pinnedCrossLower ∨ w.pinnedCrossUpper < 0) := fun hc => hpin ⟨h0, hc⟩
      push Not at hn
      exact hn
    set pm := w.pinnedMean with hpm
    have hlo : w.rsLo ≤ max (w.rLo * pm) (w.rHi * pm) := by
      have := hcross.1
      simp only [MomentBox.pinnedCrossLower, productUpper, max_self, ← hpm] at this
      linarith
    have hhi : min (w.rLo * pm) (w.rHi * pm) ≤ w.rsHi := by
      have := hcross.2
      simp only [MomentBox.pinnedCrossUpper, productLower, min_self, ← hpm] at this
      linarith
    set y := max w.rsLo (min (w.rLo * pm) (w.rHi * pm)) with hy
    have hy1 : y ≤ w.rsHi := max_le hrs hhi
    have hy2 : y ≤ max (w.rLo * pm) (w.rHi * pm) :=
      max_le hlo ((min_le_left _ _).trans (le_max_left _ _))
    have hy3 : min (w.rLo * pm) (w.rHi * pm) ≤ y := le_max_right _ _
    obtain ⟨er, her, hery⟩ : ∃ er ∈ Icc w.rLo w.rHi, er * pm = y := by
      rcases lt_trichotomy pm 0 with hneg | hz | hpos
      · have h1 : w.rHi * pm ≤ w.rLo * pm := mul_le_mul_of_nonpos_right hr hneg.le
        rw [min_eq_right h1] at hy3
        rw [max_eq_left h1] at hy2
        refine ⟨y / pm, ⟨?_, ?_⟩, div_mul_cancel₀ _ hneg.ne⟩
        · rw [le_div_iff_of_neg hneg]
          exact hy2
        · rw [div_le_iff_of_neg hneg]
          exact hy3
      · have hy0 : y = 0 := by
          rw [hz, mul_zero, mul_zero, max_self] at hy2
          rw [hz, mul_zero, mul_zero, min_self] at hy3
          linarith
        exact ⟨w.rLo, ⟨le_rfl, hr⟩, by rw [hz, mul_zero, hy0]⟩
      · have h1 : w.rLo * pm ≤ w.rHi * pm := mul_le_mul_of_nonneg_right hr hpos.le
        rw [min_eq_left h1] at hy3
        rw [max_eq_right h1] at hy2
        refine ⟨y / pm, ⟨?_, ?_⟩, div_mul_cancel₀ _ hpos.ne'⟩
        · rw [le_div_iff₀ hpos]
          exact hy3
        · rw [div_le_iff₀ hpos]
          exact hy2
    refine ⟨er, b, y, w.ssHi, 0, ⟨her, hb, ⟨le_max_left _ _, hy1⟩, ⟨hss, le_rfl⟩⟩, ?_⟩
    rw [ht, h0, hpinned, hery, sub_self]
    exact ⟨le_rfl, le_rfl, by simp⟩
  · have hpos : 0 < w.omittedUpper := lt_of_le_of_ne hq0 (Ne.symm h0)
    refine ⟨w.rLo, b, w.rsLo, w.ssHi, (w.rsLo - w.rLo * b) ^ 2 / w.omittedUpper,
      ⟨⟨le_rfl, hr⟩, hb, ⟨le_rfl, hrs⟩, ⟨hss, le_rfl⟩⟩, ?_⟩
    rw [ht]
    refine ⟨by positivity, hq0, ?_⟩
    rw [div_mul_cancel₀ _ hpos.ne']

/-- A decision that does not reject has a source, so soundness is never vacuous. -/
theorem shellTailDecision_nonempty {w : MomentBox} {μ ν θ eps : ℝ}
    (h : shellTailDecision w μ ν θ eps ≠ .rejected) :
    ∃ v er es ers ess x y τ : ℝ, ShellTailSource w μ θ v er es ers ess x y τ := by
  obtain ⟨hd, hμ, hθ, -, -⟩ := shellTailDecision_guard h
  obtain ⟨er, es, ers, ess, v, hbox, hadm⟩ := shell_source_of_decision hd
  exact ⟨v, er, es, ers, ess, 0, 0, 0, hbox, hadm, by simpa using hμ, by simp, le_rfl, hθ,
    by simp⟩

/-! ### The finite weighted layer realizes the moment-level sources -/

namespace Weights

variable {ι : Type*} [Fintype ι] (p : Weights ι)

theorem change_add_split (r s0 sinf : ι → ℝ) :
    p.change r (fun i => s0 i + sinf i) =
      p.change r s0 + (2 * p.cov r sinf + 2 * p.cov s0 sinf + p.cov sinf sinf) := by
  simp only [change, cov_add_right, cov_add_left, p.cov_comm sinf s0]
  ring

theorem cov_self_eq (s : ι → ℝ) :
    p.cov s s = p.mean (fun i => s i ^ 2) - p.mean s ^ 2 := by
  simp only [cov, sq]

/-- A shell `s₀` with moments in the box and a tail `s∞` with `|cov r s∞| ≤ μ`, `V(s∞) ≤ θ`
form a moment-level source with the actual change. -/
theorem shellTail_source {w : MomentBox} (r s0 sinf : ι → ℝ) {μ θ : ℝ}
    (hbox : w.Encloses (p.mean r) (p.mean s0) (p.mean fun i => r i * s0 i)
      (p.mean fun i => s0 i ^ 2))
    (hμ : |p.cov r sinf| ≤ μ) (hθ : p.cov sinf sinf ≤ θ) :
    ShellTailSource w μ θ (p.cov r r) (p.mean r) (p.mean s0) (p.mean fun i => r i * s0 i)
        (p.mean fun i => s0 i ^ 2) (p.cov r sinf) (p.cov s0 sinf) (p.cov sinf sinf) ∧
      p.change r (fun i => s0 i + sinf i) =
        shellTailChange (p.mean r) (p.mean s0) (p.mean fun i => r i * s0 i)
          (p.mean fun i => s0 i ^ 2) (p.cov r sinf) (p.cov s0 sinf) (p.cov sinf sinf) := by
  have hadm := p.admissible s0 sinf
  have hrs := p.admissible r s0
  have hrt := p.admissible r sinf
  have ht0 := p.cov_self_eq s0
  refine ⟨⟨hbox, ?_, hμ, hrt.cauchySchwarz, hadm.omitted, hθ, ?_⟩, ?_⟩
  · rw [← ht0]
    exact hrs
  · rw [← ht0]
    exact hadm.cauchySchwarz
  · rw [change_add_split, change_eq_moments, shellTailChange]

theorem split_omitted_variance (s0 sinf : ι → ℝ) {θ : ℝ} (hθ : p.cov sinf sinf ≤ θ) :
    p.cov (fun i => s0 i + sinf i) (fun i => s0 i + sinf i) ≤
      (Real.sqrt (p.cov s0 s0) + Real.sqrt θ) ^ 2 := by
  have hadm := p.admissible s0 sinf
  have hsplit : p.cov (fun i => s0 i + sinf i) (fun i => s0 i + sinf i) =
      p.cov s0 s0 + 2 * p.cov s0 sinf + p.cov sinf sinf := by
    simp only [cov_add_right, cov_add_left, p.cov_comm sinf s0]
    ring
  rw [hsplit]
  exact split_band_scalar hadm.retained hadm.omitted hadm.cauchySchwarz hθ

end Weights

theorem shellTailDecision_weights_accept_sound {ι : Type*} [Fintype ι] (p : Weights ι)
    {w : MomentBox} {μ ν θ eps : ℝ} (h : shellTailDecision w μ ν θ eps = .accept)
    (r s0 sinf : ι → ℝ)
    (hbox : w.Encloses (p.mean r) (p.mean s0) (p.mean fun i => r i * s0 i)
      (p.mean fun i => s0 i ^ 2))
    (hμ : |p.cov r sinf| ≤ μ) (hθ : p.cov sinf sinf ≤ θ) :
    |p.change r (fun i => s0 i + sinf i)| ≤ eps := by
  obtain ⟨src, heq⟩ := p.shellTail_source r s0 sinf hbox hμ hθ
  rw [heq]
  exact shellTailDecision_accept_sound h src

theorem shellTailDecision_weights_violation_sound {ι : Type*} [Fintype ι] (p : Weights ι)
    {w : MomentBox} {μ ν θ eps : ℝ} (h : shellTailDecision w μ ν θ eps = .violation)
    (r s0 sinf : ι → ℝ)
    (hbox : w.Encloses (p.mean r) (p.mean s0) (p.mean fun i => r i * s0 i)
      (p.mean fun i => s0 i ^ 2))
    (hμ : |p.cov r sinf| ≤ μ) (hθ : p.cov sinf sinf ≤ θ) :
    eps < |p.change r (fun i => s0 i + sinf i)| := by
  obtain ⟨src, heq⟩ := p.shellTail_source r s0 sinf hbox hμ hθ
  rw [heq]
  exact shellTailDecision_violation_sound h src

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_ne_violation_of_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_ne_violation_of_zero_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_accept

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossSquareUpper_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossSquareUpper_le_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossSquare_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossSquare_zero_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_never_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_never_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_upper_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_upper_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_accept_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_square_accept_sharp

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ball_as_cross_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ball_as_cross_square

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_guard

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_ne_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_ne_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossDecision_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_accept_iff_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_accept_iff_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointVerdict_guard

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_radius_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_radius_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_root

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_ne_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_ne_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_accept_of_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_accept_of_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.crossJointVerdict_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_scalar

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.split_band_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.split_band_scalar

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.split_band_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.split_band_word

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_split

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shell_tail_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.split_omitted_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.split_omitted_variance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shell_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shell_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTail_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTail_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_guard

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.squareLower_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.squareLower_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shell_source_of_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shell_source_of_decision

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_add_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_add_split

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_self_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.shellTail_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.shellTail_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.split_omitted_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.split_omitted_variance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_weights_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_weights_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_weights_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.shellTailDecision_weights_violation_sound
