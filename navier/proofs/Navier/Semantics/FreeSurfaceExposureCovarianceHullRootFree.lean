import Navier.Semantics.FreeSurfaceExposureCovarianceHullFree

/-! Ladder D, root-free evaluation without `V`. `UpperLe`, `UpperLt`, `LowerGe`, `LowerGt` are
root-free forms of `freeUpper ≤ e`, `freeUpper < e`, `e ≤ freeLower`, `e < freeLower`, given
`Ordered` and `b_near² ≤ d₁`: finitely many guarded comparisons of polynomials in the witness
words, at the rational candidates `b₀, b₁, -a` and the surd candidates `± √d₁`, `± √d₀`, each
guarded by root-free membership in `B'`, each surd value `p + 2 k √δ` compared by squaring
after a sign check. They compare with the bounds of the relaxation `Closed`, and with the
corrections of sources only under `Nondegenerate` (`upperLe_iff_sources` and siblings).
`rootFreeDecision` uses them only under `Nondegenerate` and equals `freeHullDecision`, so its
Reject and Accept are exact on every witness, the zero stratum included. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceHull

open Set FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

/-! ### Comparisons with a square root -/

/-- `x ≤ √δ`, root-free. -/
def LeSqrt (x δ : ℝ) : Prop := x ≤ 0 ∨ x ^ 2 ≤ δ

/-- `√δ ≤ x`, root-free. -/
def SqrtLe (δ x : ℝ) : Prop := 0 ≤ x ∧ δ ≤ x ^ 2

theorem le_sqrt_iff_rootFree {x δ : ℝ} : x ≤ Real.sqrt δ ↔ LeSqrt x δ := by
  constructor
  · intro h
    rcases le_or_gt x 0 with hx | hx
    · exact Or.inl hx
    · exact Or.inr ((Real.le_sqrt' hx).mp h)
  · rintro (h | h)
    · exact h.trans (Real.sqrt_nonneg _)
    · exact (le_abs_self x).trans (Real.abs_le_sqrt h)

theorem sqrt_le_iff_rootFree {x δ : ℝ} : Real.sqrt δ ≤ x ↔ SqrtLe δ x := Real.sqrt_le_iff

/-- `p + 2 k √δ ≤ e`, root-free. -/
def SurdLe (p k δ e : ℝ) : Prop :=
  (0 ≤ k → p ≤ e ∧ 4 * k ^ 2 * δ ≤ (e - p) ^ 2) ∧ (k < 0 → p ≤ e ∨ (e - p) ^ 2 ≤ 4 * k ^ 2 * δ)

/-- `p + 2 k √δ < e`, root-free. -/
def SurdLt (p k δ e : ℝ) : Prop :=
  (0 ≤ k → p < e ∧ 4 * k ^ 2 * δ < (e - p) ^ 2) ∧ (k < 0 → p < e ∨ (e - p) ^ 2 < 4 * k ^ 2 * δ)

theorem surdLe_iff {p k δ e : ℝ} : p + 2 * k * Real.sqrt δ ≤ e ↔ SurdLe p k δ e := by
  unfold SurdLe
  rcases le_or_gt 0 δ with hδ | hδ
  · set s := Real.sqrt δ
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = δ := Real.sq_sqrt hδ
    have e4 : 4 * k ^ 2 * δ = (2 * k * s) ^ 2 := by rw [← hss]; ring
    rw [e4]
    constructor
    · intro h
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have h0 : 0 ≤ 2 * k * s := by positivity
        exact ⟨by linarith, pow_le_pow_left₀ h0 (by linarith) 2⟩
      · rcases le_or_gt p e with hpe | hpe
        · exact Or.inl hpe
        · right
          have h0 : 2 * k * s ≤ 0 := by nlinarith
          nlinarith
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 k with hk | hk
      · obtain ⟨hpe, hsq⟩ := h1 hk
        have := (abs_le_of_sq_le_sq' hsq (by linarith : 0 ≤ e - p)).2
        linarith
      · have h0 : 2 * k * s ≤ 0 := by nlinarith
        rcases h2 hk with hpe | hsq
        · linarith
        · have hsq' : (e - p) ^ 2 ≤ (-(2 * k * s)) ^ 2 := by rw [neg_sq]; exact hsq
          have := (abs_le_of_sq_le_sq' hsq' (by linarith)).1
          linarith
  · have hs : Real.sqrt δ = 0 := Real.sqrt_eq_zero_of_nonpos hδ.le
    rw [hs, mul_zero, add_zero]
    constructor
    · intro h
      exact ⟨fun _ => ⟨h, by nlinarith [sq_nonneg (e - p), sq_nonneg k]⟩, fun _ => Or.inl h⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 k with hk | hk
      · exact (h1 hk).1
      · rcases h2 hk with h | h
        · exact h
        · nlinarith [sq_nonneg (e - p), mul_pos (mul_pos_of_neg_of_neg hk hk) (neg_pos.mpr hδ)]

theorem surdLt_iff {p k δ e : ℝ} : p + 2 * k * Real.sqrt δ < e ↔ SurdLt p k δ e := by
  unfold SurdLt
  rcases le_or_gt 0 δ with hδ | hδ
  · set s := Real.sqrt δ
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = δ := Real.sq_sqrt hδ
    have e4 : 4 * k ^ 2 * δ = (2 * k * s) ^ 2 := by rw [← hss]; ring
    rw [e4]
    constructor
    · intro h
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have h0 : 0 ≤ 2 * k * s := by positivity
        exact ⟨by linarith, pow_lt_pow_left₀ (by linarith) h0 (by norm_num)⟩
      · rcases lt_or_ge p e with hpe | hpe
        · exact Or.inl hpe
        · right
          have h0 : 2 * k * s ≤ 0 := by nlinarith
          nlinarith
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 k with hk | hk
      · obtain ⟨hpe, hsq⟩ := h1 hk
        have h0 : 0 ≤ 2 * k * s := by positivity
        by_contra hc
        push Not at hc
        nlinarith
      · have h0 : 2 * k * s ≤ 0 := by nlinarith
        rcases h2 hk with hpe | hsq
        · linarith
        · by_contra hc
          push Not at hc
          nlinarith
  · have hs : Real.sqrt δ = 0 := Real.sqrt_eq_zero_of_nonpos hδ.le
    rw [hs, mul_zero, add_zero]
    constructor
    · intro h
      refine ⟨fun hk => ⟨h, ?_⟩, fun _ => Or.inl h⟩
      have : 0 < (e - p) ^ 2 := pow_pos (by linarith) 2
      nlinarith [mul_nonneg (sq_nonneg k) (neg_nonneg.mpr hδ.le)]
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 k with hk | hk
      · exact (h1 hk).1
      · rcases h2 hk with h | h
        · exact h
        · nlinarith [sq_nonneg (e - p), mul_pos (mul_pos_of_neg_of_neg hk hk) (neg_pos.mpr hδ)]

namespace Witness

variable (w : Witness)

/-! ### Root-free membership in `B'` -/

def InCut (z : ℝ) : Prop := w.bLo ≤ z ∧ z ≤ w.bHi ∧ z ^ 2 ≤ w.dHi

/-- `√δ ∈ B'` for `δ ≤ d₁`. -/
def SqrtInCut (δ : ℝ) : Prop := LeSqrt w.bLo δ ∧ SqrtLe δ w.bHi

/-- `-√δ ∈ B'` for `δ ≤ d₁`. -/
def NegSqrtInCut (δ : ℝ) : Prop := SqrtLe δ (-w.bLo) ∧ LeSqrt (-w.bHi) δ

variable {w}

theorem inCut_iff (hd : 0 ≤ w.dHi) {z : ℝ} : z ∈ Icc w.cutLo w.cutHi ↔ w.InCut z := by
  constructor
  · intro hz
    exact ⟨(cut_subset hz).1, (cut_subset hz).2, cut_sq_le hd hz⟩
  · rintro ⟨h1, h2, h3⟩
    exact cut_mem ⟨h1, h2⟩ h3

theorem sqrt_mem_cut_iff {δ : ℝ} (hδ : δ ≤ w.dHi) :
    Real.sqrt δ ∈ Icc w.cutLo w.cutHi ↔ w.SqrtInCut δ := by
  have h1 : -Real.sqrt w.dHi ≤ Real.sqrt δ := by
    linarith [Real.sqrt_nonneg w.dHi, Real.sqrt_nonneg δ]
  have h2 : Real.sqrt δ ≤ Real.sqrt w.dHi := Real.sqrt_le_sqrt hδ
  simp only [mem_Icc, cutLo, cutHi, max_le_iff, le_min_iff, SqrtInCut, ← le_sqrt_iff_rootFree,
    ← sqrt_le_iff_rootFree]
  tauto

theorem neg_sqrt_mem_cut_iff {δ : ℝ} (hδ : δ ≤ w.dHi) :
    -Real.sqrt δ ∈ Icc w.cutLo w.cutHi ↔ w.NegSqrtInCut δ := by
  have h1 : -Real.sqrt w.dHi ≤ -Real.sqrt δ := neg_le_neg (Real.sqrt_le_sqrt hδ)
  have h2 : -Real.sqrt δ ≤ Real.sqrt w.dHi := by
    linarith [Real.sqrt_nonneg w.dHi, Real.sqrt_nonneg δ]
  have e1 : w.bLo ≤ -Real.sqrt δ ↔ SqrtLe δ (-w.bLo) := by
    rw [← sqrt_le_iff_rootFree]; constructor <;> intro h <;> linarith
  have e2 : -Real.sqrt δ ≤ w.bHi ↔ LeSqrt (-w.bHi) δ := by
    rw [← le_sqrt_iff_rootFree]; constructor <;> intro h <;> linarith
  simp only [mem_Icc, cutLo, cutHi, max_le_iff, le_min_iff, NegSqrtInCut, e1, e2]
  tauto

theorem sq_sqrt_ge_dLo (hD : w.dLo ≤ w.dHi) {δ : ℝ}
    (hδ : δ = w.dLo ∨ δ = w.dHi) : w.dLo ≤ Real.sqrt δ ^ 2 := by
  rw [Real.sq_sqrt']
  rcases hδ with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact hD.trans (le_max_left _ _)

/-! ### Upper end -/

variable (w)

/-- `2 c₁ + d₁ + g(a, b)`: the upper integrand at `c = c₁`, `d = d₁`. -/
def upperValue (a b : ℝ) : ℝ := 2 * w.cHi + w.dHi + g a b

def UpperCandLe (a e : ℝ) : Prop :=
  (w.InCut w.bLo → w.upperValue a w.bLo ≤ e) ∧ (w.InCut w.bHi → w.upperValue a w.bHi ≤ e) ∧
    (w.InCut (-a) → 2 * w.cHi + w.dHi + a ^ 2 ≤ e) ∧
    (w.SqrtInCut w.dHi → SurdLe (2 * w.cHi) (-a) w.dHi e) ∧
    (w.NegSqrtInCut w.dHi → SurdLe (2 * w.cHi) a w.dHi e)

def UpperCandLt (a e : ℝ) : Prop :=
  (w.InCut w.bLo → w.upperValue a w.bLo < e) ∧ (w.InCut w.bHi → w.upperValue a w.bHi < e) ∧
    (w.InCut (-a) → 2 * w.cHi + w.dHi + a ^ 2 < e) ∧
    (w.SqrtInCut w.dHi → SurdLt (2 * w.cHi) (-a) w.dHi e) ∧
    (w.NegSqrtInCut w.dHi → SurdLt (2 * w.cHi) a w.dHi e)

/-- `freeUpper ≤ e`, root-free (`freeUpper_le_iff`). Every source has correction `≤ e` iff
this holds, under `Nondegenerate` only (`upperLe_iff_sources`). -/
def UpperLe (e : ℝ) : Prop := w.UpperCandLe w.aLo e ∧ w.UpperCandLe w.aHi e

/-- `freeUpper < e`, root-free (`freeUpper_lt_iff`). The source form needs `Nondegenerate`
(`upperLt_iff_sources`). -/
def UpperLt (e : ℝ) : Prop := w.UpperCandLt w.aLo e ∧ w.UpperCandLt w.aHi e

variable {w}

theorem upperValue_sqrt (hd : 0 ≤ w.dHi) (a : ℝ) :
    w.upperValue a (Real.sqrt w.dHi) = 2 * w.cHi + 2 * (-a) * Real.sqrt w.dHi := by
  unfold upperValue g
  have := Real.sq_sqrt hd
  nlinarith

theorem upperValue_neg_sqrt (hd : 0 ≤ w.dHi) (a : ℝ) :
    w.upperValue a (-Real.sqrt w.dHi) = 2 * w.cHi + 2 * a * Real.sqrt w.dHi := by
  unfold upperValue g
  have := Real.sq_sqrt hd
  nlinarith

theorem upperValue_neg (a : ℝ) : w.upperValue a (-a) = 2 * w.cHi + w.dHi + a ^ 2 := by
  unfold upperValue g; ring

/-- The candidate set covers the clamp of `-a`. -/
theorem clampCut_cases (a : ℝ) :
    w.clampCut (-a) = w.bLo ∨ w.clampCut (-a) = w.bHi ∨ w.clampCut (-a) = -a ∨
      w.clampCut (-a) = Real.sqrt w.dHi ∨ w.clampCut (-a) = -Real.sqrt w.dHi := by
  rcases clampTo_cases w.cutLo w.cutHi (-a) with h | h | h <;> simp only [clampCut, h]
  · rcases max_choice w.bLo (-Real.sqrt w.dHi) with h' | h' <;> rw [cutLo, h'] <;> tauto
  · tauto
  · rcases min_choice w.bHi (Real.sqrt w.dHi) with h' | h' <;> rw [cutHi, h'] <;> tauto

theorem upperAt_eq (a : ℝ) : w.upperAt a = w.upperValue a (w.clampCut (-a)) := rfl

theorem upperValue_le_upperAt {a b : ℝ} (hb : b ∈ Icc w.cutLo w.cutHi) :
    w.upperValue a b ≤ w.upperAt a := by
  simp only [upperValue, upperAt, clampCut]
  linarith [g_le_clamp (a := a) (hb.1.trans hb.2) hb]

theorem upperAt_le_iff (hd : 0 ≤ w.dHi) (hlu : w.cutLo ≤ w.cutHi)
    {a e : ℝ} : w.upperAt a ≤ e ↔ w.UpperCandLe a e := by
  constructor
  · intro h
    have hb (b : ℝ) (hb : b ∈ Icc w.cutLo w.cutHi) : w.upperValue a b ≤ e :=
      (upperValue_le_upperAt hb).trans h
    refine ⟨fun h1 => hb _ ((inCut_iff hd).mpr h1), fun h1 => hb _ ((inCut_iff hd).mpr h1),
      fun h1 => (upperValue_neg a) ▸ hb _ ((inCut_iff hd).mpr h1), fun h1 => ?_, fun h1 => ?_⟩
    · rw [← surdLe_iff, ← upperValue_sqrt hd]
      exact hb _ ((sqrt_mem_cut_iff le_rfl).mpr h1)
    · rw [← surdLe_iff, ← upperValue_neg_sqrt hd]
      exact hb _ ((neg_sqrt_mem_cut_iff le_rfl).mpr h1)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [upperAt_eq]
    have hm : w.clampCut (-a) ∈ Icc w.cutLo w.cutHi := clampTo_mem hlu (-a)
    rcases clampCut_cases (w := w) a with h | h | h | h | h <;> rw [h] <;> rw [h] at hm
    · exact h1 ((inCut_iff hd).mp hm)
    · exact h2 ((inCut_iff hd).mp hm)
    · rw [upperValue_neg]; exact h3 ((inCut_iff hd).mp hm)
    · rw [upperValue_sqrt hd, surdLe_iff]; exact h4 ((sqrt_mem_cut_iff le_rfl).mp hm)
    · rw [upperValue_neg_sqrt hd, surdLe_iff]; exact h5 ((neg_sqrt_mem_cut_iff le_rfl).mp hm)

theorem upperAt_lt_iff (hd : 0 ≤ w.dHi) (hlu : w.cutLo ≤ w.cutHi) {a e : ℝ} :
    w.upperAt a < e ↔ w.UpperCandLt a e := by
  constructor
  · intro h
    have hb (b : ℝ) (hb : b ∈ Icc w.cutLo w.cutHi) : w.upperValue a b < e :=
      (upperValue_le_upperAt hb).trans_lt h
    refine ⟨fun h1 => hb _ ((inCut_iff hd).mpr h1), fun h1 => hb _ ((inCut_iff hd).mpr h1),
      fun h1 => (upperValue_neg a) ▸ hb _ ((inCut_iff hd).mpr h1), fun h1 => ?_, fun h1 => ?_⟩
    · rw [← surdLt_iff, ← upperValue_sqrt hd]
      exact hb _ ((sqrt_mem_cut_iff le_rfl).mpr h1)
    · rw [← surdLt_iff, ← upperValue_neg_sqrt hd]
      exact hb _ ((neg_sqrt_mem_cut_iff le_rfl).mpr h1)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [upperAt_eq]
    have hm : w.clampCut (-a) ∈ Icc w.cutLo w.cutHi := clampTo_mem hlu (-a)
    rcases clampCut_cases (w := w) a with h | h | h | h | h <;> rw [h] <;> rw [h] at hm
    · exact h1 ((inCut_iff hd).mp hm)
    · exact h2 ((inCut_iff hd).mp hm)
    · rw [upperValue_neg]; exact h3 ((inCut_iff hd).mp hm)
    · rw [upperValue_sqrt hd, surdLt_iff]; exact h4 ((sqrt_mem_cut_iff le_rfl).mp hm)
    · rw [upperValue_neg_sqrt hd, surdLt_iff]; exact h5 ((neg_sqrt_mem_cut_iff le_rfl).mp hm)

/-! ### Lower end -/

variable (w)

def LowerCandGe (a e : ℝ) : Prop :=
  (w.InCut w.bLo → e ≤ 2 * w.cLo + w.phi a w.bLo) ∧
    (w.InCut w.bHi → e ≤ 2 * w.cLo + w.phi a w.bHi) ∧
    (w.SqrtInCut w.dHi → SurdLe (-(2 * w.cLo)) a w.dHi (-e)) ∧
    (w.NegSqrtInCut w.dHi → SurdLe (-(2 * w.cLo)) (-a) w.dHi (-e)) ∧
    (w.SqrtInCut w.dLo → SurdLe (-(2 * w.cLo)) a w.dLo (-e)) ∧
    (w.NegSqrtInCut w.dLo → SurdLe (-(2 * w.cLo)) (-a) w.dLo (-e))

def LowerCandGt (a e : ℝ) : Prop :=
  (w.InCut w.bLo → e < 2 * w.cLo + w.phi a w.bLo) ∧
    (w.InCut w.bHi → e < 2 * w.cLo + w.phi a w.bHi) ∧
    (w.SqrtInCut w.dHi → SurdLt (-(2 * w.cLo)) a w.dHi (-e)) ∧
    (w.NegSqrtInCut w.dHi → SurdLt (-(2 * w.cLo)) (-a) w.dHi (-e)) ∧
    (w.SqrtInCut w.dLo → SurdLt (-(2 * w.cLo)) a w.dLo (-e)) ∧
    (w.NegSqrtInCut w.dLo → SurdLt (-(2 * w.cLo)) (-a) w.dLo (-e))

/-- `e ≤ freeLower`, root-free (`le_freeLower_iff`). Every source has correction `≥ e` iff
this holds, under `Nondegenerate` only (`lowerGe_iff_sources`). -/
def LowerGe (e : ℝ) : Prop := w.LowerCandGe w.aLo e ∧ w.LowerCandGe w.aHi e

/-- `e < freeLower`, root-free (`lt_freeLower_iff`). The source form needs `Nondegenerate`
(`lowerGt_iff_sources`). -/
def LowerGt (e : ℝ) : Prop := w.LowerCandGt w.aLo e ∧ w.LowerCandGt w.aHi e

variable {w}

theorem phi_sqrt (hD : w.dLo ≤ w.dHi) {δ : ℝ} (hδ : δ = w.dLo ∨ δ = w.dHi)
    (a : ℝ) : 2 * w.cLo + w.phi a (Real.sqrt δ) = 2 * w.cLo - 2 * a * Real.sqrt δ := by
  rw [phi_eq_of_le (sq_sqrt_ge_dLo hD hδ)]; ring

theorem phi_neg_sqrt (hD : w.dLo ≤ w.dHi) {δ : ℝ}
    (hδ : δ = w.dLo ∨ δ = w.dHi) (a : ℝ) :
    2 * w.cLo + w.phi a (-Real.sqrt δ) = 2 * w.cLo + 2 * a * Real.sqrt δ := by
  rw [phi_eq_of_le (by rw [neg_sq]; exact sq_sqrt_ge_dLo hD hδ)]; ring

theorem le_surd_neg_iff {c a δ e : ℝ} :
    e ≤ 2 * c - 2 * a * Real.sqrt δ ↔ SurdLe (-(2 * c)) a δ (-e) := by
  rw [← surdLe_iff]; constructor <;> intro h <;> linarith

theorem le_surd_pos_iff {c a δ e : ℝ} :
    e ≤ 2 * c + 2 * a * Real.sqrt δ ↔ SurdLe (-(2 * c)) (-a) δ (-e) := by
  rw [← surdLe_iff]; constructor <;> intro h <;> linarith

theorem lt_surd_neg_iff {c a δ e : ℝ} :
    e < 2 * c - 2 * a * Real.sqrt δ ↔ SurdLt (-(2 * c)) a δ (-e) := by
  rw [← surdLt_iff]; constructor <;> intro h <;> linarith

theorem lt_surd_pos_iff {c a δ e : ℝ} :
    e < 2 * c + 2 * a * Real.sqrt δ ↔ SurdLt (-(2 * c)) (-a) δ (-e) := by
  rw [← surdLt_iff]; constructor <;> intro h <;> linarith

/-- The four points defining `lowerAt` are candidates of the root-free list. -/
theorem lower_points_cases {z : ℝ}
    (hz : z = w.cutLo ∨ z = w.cutHi ∨ z = w.clampCut (Real.sqrt w.dLo) ∨
      z = w.clampCut (-Real.sqrt w.dLo)) :
    z = w.bLo ∨ z = w.bHi ∨ z = Real.sqrt w.dHi ∨ z = -Real.sqrt w.dHi ∨
      z = Real.sqrt w.dLo ∨ z = -Real.sqrt w.dLo := by
  have hl : w.cutLo = w.bLo ∨ w.cutLo = -Real.sqrt w.dHi := max_choice _ _
  have hu : w.cutHi = w.bHi ∨ w.cutHi = Real.sqrt w.dHi := min_choice _ _
  rcases hz with h | h | h | h
  · rcases hl with h' | h' <;> rw [h, h'] <;> tauto
  · rcases hu with h' | h' <;> rw [h, h'] <;> tauto
  · rcases clampTo_cases w.cutLo w.cutHi (Real.sqrt w.dLo) with h'' | h'' | h'' <;>
      simp only [clampCut] at h <;> rw [h, h'']
    · rcases hl with h' | h' <;> rw [h'] <;> tauto
    · tauto
    · rcases hu with h' | h' <;> rw [h'] <;> tauto
  · rcases clampTo_cases w.cutLo w.cutHi (-Real.sqrt w.dLo) with h'' | h'' | h'' <;>
      simp only [clampCut] at h <;> rw [h, h'']
    · rcases hl with h' | h' <;> rw [h'] <;> tauto
    · tauto
    · rcases hu with h' | h' <;> rw [h'] <;> tauto

theorem lowerAt_points (hlu : w.cutLo ≤ w.cutHi) (a : ℝ) :
    ∃ z ∈ Icc w.cutLo w.cutHi, (z = w.cutLo ∨ z = w.cutHi ∨ z = w.clampCut (Real.sqrt w.dLo) ∨
      z = w.clampCut (-Real.sqrt w.dLo)) ∧ w.lowerAt a = w.phi a z := by
  unfold lowerAt
  rcases min_choice (min (w.phi a w.cutLo) (w.phi a w.cutHi))
    (min (w.phi a (w.clampCut (Real.sqrt w.dLo))) (w.phi a (w.clampCut (-Real.sqrt w.dLo))))
    with h | h <;> rw [h]
  · rcases min_choice (w.phi a w.cutLo) (w.phi a w.cutHi) with h' | h' <;> rw [h']
    · exact ⟨_, ⟨le_rfl, hlu⟩, Or.inl rfl, rfl⟩
    · exact ⟨_, ⟨hlu, le_rfl⟩, Or.inr (Or.inl rfl), rfl⟩
  · rcases min_choice (w.phi a (w.clampCut (Real.sqrt w.dLo)))
      (w.phi a (w.clampCut (-Real.sqrt w.dLo))) with h' | h' <;> rw [h']
    · exact ⟨_, clampTo_mem hlu _, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨_, clampTo_mem hlu _, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

theorem le_lowerAt_iff (hd : 0 ≤ w.dHi) (hD : w.dLo ≤ w.dHi) (hlu : w.cutLo ≤ w.cutHi)
    {a e : ℝ} : e ≤ 2 * w.cLo + w.lowerAt a ↔ w.LowerCandGe a e := by
  constructor
  · intro h
    have hb (b : ℝ) (hb : b ∈ Icc w.cutLo w.cutHi) : e ≤ 2 * w.cLo + w.phi a b := by
      linarith [lowerAt_le_phi (a := a) hb]
    refine ⟨fun h1 => hb _ ((inCut_iff hd).mpr h1), fun h1 => hb _ ((inCut_iff hd).mpr h1),
      fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [← le_surd_neg_iff, ← phi_sqrt hD (Or.inr rfl)]
      exact hb _ ((sqrt_mem_cut_iff le_rfl).mpr h1)
    · rw [← le_surd_pos_iff, ← phi_neg_sqrt hD (Or.inr rfl)]
      exact hb _ ((neg_sqrt_mem_cut_iff le_rfl).mpr h1)
    · rw [← le_surd_neg_iff, ← phi_sqrt hD (Or.inl rfl)]
      exact hb _ ((sqrt_mem_cut_iff hD).mpr h1)
    · rw [← le_surd_pos_iff, ← phi_neg_sqrt hD (Or.inl rfl)]
      exact hb _ ((neg_sqrt_mem_cut_iff hD).mpr h1)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have key : ∀ z ∈ Icc w.cutLo w.cutHi, (z = w.bLo ∨ z = w.bHi ∨ z = Real.sqrt w.dHi ∨
        z = -Real.sqrt w.dHi ∨ z = Real.sqrt w.dLo ∨ z = -Real.sqrt w.dLo) →
        e ≤ 2 * w.cLo + w.phi a z := by
      rintro z hz (h | h | h | h | h | h) <;> rw [h] at hz ⊢
      · exact h1 ((inCut_iff hd).mp hz)
      · exact h2 ((inCut_iff hd).mp hz)
      · rw [phi_sqrt hD (Or.inr rfl), le_surd_neg_iff]
        exact h3 ((sqrt_mem_cut_iff le_rfl).mp hz)
      · rw [phi_neg_sqrt hD (Or.inr rfl), le_surd_pos_iff]
        exact h4 ((neg_sqrt_mem_cut_iff le_rfl).mp hz)
      · rw [phi_sqrt hD (Or.inl rfl), le_surd_neg_iff]
        exact h5 ((sqrt_mem_cut_iff hD).mp hz)
      · rw [phi_neg_sqrt hD (Or.inl rfl), le_surd_pos_iff]
        exact h6 ((neg_sqrt_mem_cut_iff hD).mp hz)
    obtain ⟨z, hz, hzc, he⟩ := lowerAt_points hlu a
    rw [he]
    exact key z hz (lower_points_cases hzc)

theorem lt_lowerAt_iff (hd : 0 ≤ w.dHi) (hD : w.dLo ≤ w.dHi) (hlu : w.cutLo ≤ w.cutHi)
    {a e : ℝ} : e < 2 * w.cLo + w.lowerAt a ↔ w.LowerCandGt a e := by
  constructor
  · intro h
    have hb (b : ℝ) (hb : b ∈ Icc w.cutLo w.cutHi) : e < 2 * w.cLo + w.phi a b := by
      linarith [lowerAt_le_phi (a := a) hb]
    refine ⟨fun h1 => hb _ ((inCut_iff hd).mpr h1), fun h1 => hb _ ((inCut_iff hd).mpr h1),
      fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [← lt_surd_neg_iff, ← phi_sqrt hD (Or.inr rfl)]
      exact hb _ ((sqrt_mem_cut_iff le_rfl).mpr h1)
    · rw [← lt_surd_pos_iff, ← phi_neg_sqrt hD (Or.inr rfl)]
      exact hb _ ((neg_sqrt_mem_cut_iff le_rfl).mpr h1)
    · rw [← lt_surd_neg_iff, ← phi_sqrt hD (Or.inl rfl)]
      exact hb _ ((sqrt_mem_cut_iff hD).mpr h1)
    · rw [← lt_surd_pos_iff, ← phi_neg_sqrt hD (Or.inl rfl)]
      exact hb _ ((neg_sqrt_mem_cut_iff hD).mpr h1)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have key : ∀ z ∈ Icc w.cutLo w.cutHi, (z = w.bLo ∨ z = w.bHi ∨ z = Real.sqrt w.dHi ∨
        z = -Real.sqrt w.dHi ∨ z = Real.sqrt w.dLo ∨ z = -Real.sqrt w.dLo) →
        e < 2 * w.cLo + w.phi a z := by
      rintro z hz (h | h | h | h | h | h) <;> rw [h] at hz ⊢
      · exact h1 ((inCut_iff hd).mp hz)
      · exact h2 ((inCut_iff hd).mp hz)
      · rw [phi_sqrt hD (Or.inr rfl), lt_surd_neg_iff]
        exact h3 ((sqrt_mem_cut_iff le_rfl).mp hz)
      · rw [phi_neg_sqrt hD (Or.inr rfl), lt_surd_pos_iff]
        exact h4 ((neg_sqrt_mem_cut_iff le_rfl).mp hz)
      · rw [phi_sqrt hD (Or.inl rfl), lt_surd_neg_iff]
        exact h5 ((sqrt_mem_cut_iff hD).mp hz)
      · rw [phi_neg_sqrt hD (Or.inl rfl), lt_surd_pos_iff]
        exact h6 ((neg_sqrt_mem_cut_iff hD).mp hz)
    obtain ⟨z, hz, hzc, he⟩ := lowerAt_points hlu a
    rw [he]
    exact key z hz (lower_points_cases hzc)

/-! ### The four threshold tests, against the relaxed bounds -/

theorem cut_ordered (hO : w.Ordered) (hn : w.bNear ^ 2 ≤ w.dHi) :
    0 ≤ w.dHi ∧ w.cutLo ≤ w.cutHi := by
  have := cut_mem (bNear_mem hO.2.1) hn
  exact ⟨(sq_nonneg _).trans hn, this.1.trans this.2⟩

theorem freeUpper_le_iff (hO : w.Ordered) (hn : w.bNear ^ 2 ≤ w.dHi) {e : ℝ} :
    w.freeUpper ≤ e ↔ w.UpperLe e := by
  obtain ⟨hd, hlu⟩ := cut_ordered hO hn
  rw [freeUpper, max_le_iff, upperAt_le_iff hd hlu, upperAt_le_iff hd hlu]
  rfl

theorem freeUpper_lt_iff (hO : w.Ordered) (hn : w.bNear ^ 2 ≤ w.dHi) {e : ℝ} :
    w.freeUpper < e ↔ w.UpperLt e := by
  obtain ⟨hd, hlu⟩ := cut_ordered hO hn
  rw [freeUpper, max_lt_iff, upperAt_lt_iff hd hlu, upperAt_lt_iff hd hlu]
  rfl

theorem le_freeLower_iff (hO : w.Ordered) (hn : w.bNear ^ 2 ≤ w.dHi) {e : ℝ} :
    e ≤ w.freeLower ↔ w.LowerGe e := by
  obtain ⟨hd, hlu⟩ := cut_ordered hO hn
  have : e ≤ w.freeLower ↔ e ≤ 2 * w.cLo + w.lowerAt w.aLo ∧ e ≤ 2 * w.cLo + w.lowerAt w.aHi := by
    rw [freeLower, ← min_add_add_left, le_min_iff]
  rw [this, le_lowerAt_iff hd hO.2.2.2 hlu, le_lowerAt_iff hd hO.2.2.2 hlu]
  rfl

theorem lt_freeLower_iff (hO : w.Ordered) (hn : w.bNear ^ 2 ≤ w.dHi) {e : ℝ} :
    e < w.freeLower ↔ w.LowerGt e := by
  obtain ⟨hd, hlu⟩ := cut_ordered hO hn
  have : e < w.freeLower ↔ e < 2 * w.cLo + w.lowerAt w.aLo ∧ e < 2 * w.cLo + w.lowerAt w.aHi := by
    rw [freeLower, ← min_add_add_left, lt_min_iff]
  rw [this, lt_lowerAt_iff hd hO.2.2.2 hlu, lt_lowerAt_iff hd hO.2.2.2 hlu]
  rfl

/-! ### Source forms under `Nondegenerate` -/

theorem upperLe_iff_sources (hn : w.Nondegenerate) {e : ℝ} :
    w.UpperLe e ↔ ∀ x ∈ w.sourceChanges, x ≤ e := by
  rw [← freeUpper_le_iff hn.1 hn.2.le, sourceChanges_eq_range]
  exact isLUB_le_iff (free_hull hn).2.2.2

theorem upperLt_iff_sources (hn : w.Nondegenerate) {e : ℝ} :
    w.UpperLt e ↔ ∃ e', e' < e ∧ ∀ x ∈ w.sourceChanges, x ≤ e' := by
  rw [← freeUpper_lt_iff hn.1 hn.2.le, sourceChanges_eq_range]
  have h := (free_hull hn).2.2.2
  constructor
  · intro hlt
    exact ⟨_, hlt, fun x hx => h.1 hx⟩
  · rintro ⟨e', he', hb⟩
    exact (h.2 hb).trans_lt he'

theorem lowerGe_iff_sources (hn : w.Nondegenerate) {e : ℝ} :
    w.LowerGe e ↔ ∀ x ∈ w.sourceChanges, e ≤ x := by
  rw [← le_freeLower_iff hn.1 hn.2.le, sourceChanges_eq_range]
  exact le_isGLB_iff (free_hull hn).2.2.1

theorem lowerGt_iff_sources (hn : w.Nondegenerate) {e : ℝ} :
    w.LowerGt e ↔ ∃ e', e < e' ∧ ∀ x ∈ w.sourceChanges, e' ≤ x := by
  rw [← lt_freeLower_iff hn.1 hn.2.le, sourceChanges_eq_range]
  have h := (free_hull hn).2.2.1
  constructor
  · intro hlt
    exact ⟨_, hlt, fun x hx => h.1 hx⟩
  · rintro ⟨e', he', hb⟩
    exact he'.trans_le (h.2 hb)

/-! ### The root-free decision -/

open Classical in
/-- The decision a bounded-integer checker evaluates: products and comparisons only. Accept
on the zero stratum, the relaxed threshold predicates only under `Nondegenerate`. It equals
`freeHullDecision` (`freeHullDecision_eq_rootFree`), so its Reject and Accept are exact on
every witness. -/
def rootFreeDecision (w : Witness) (eps : ℝ) : Verdict :=
  if w.FreeEmpty ∨ eps < 0 then .rejected
  else if ¬ w.bNear ^ 2 < w.dHi then .accept
  else if w.LowerGe (-eps) ∧ w.UpperLe eps then .accept
  else if w.UpperLt (-eps) ∨ w.LowerGt eps then .violation
  else .unresolved

theorem freeHullDecision_eq_rootFree (w : Witness) (eps : ℝ) :
    w.freeHullDecision eps = w.rootFreeDecision eps := by
  by_cases hne : w.FreeEmpty
  · simp [freeHullDecision, rootFreeDecision, hne]
  rw [freeHullDecision_of_nonempty hne]
  have hLU := hullLower_le_hullUpper hne
  have hO : w.Ordered := by simp only [FreeEmpty, not_or] at hne; exact not_not.mp hne.1
  by_cases he : eps < 0
  · simp only [rootFreeDecision, hne, he, or_true, if_true]
    exact verdict_rejected_iff.mpr fun h => absurd h.2 (not_le.mpr he)
  push Not at he
  have hr : ¬ (w.FreeEmpty ∨ eps < 0) := by push Not; exact ⟨hne, he⟩
  by_cases hdeg : w.bNear ^ 2 < w.dHi
  · simp only [hullLower, hullUpper, if_pos hdeg] at hLU ⊢
    have e1 := le_freeLower_iff hO hdeg.le (e := -eps)
    have e2 := freeUpper_le_iff hO hdeg.le (e := eps)
    have e3 := freeUpper_lt_iff hO hdeg.le (e := -eps)
    have e4 := lt_freeLower_iff hO hdeg.le (e := eps)
    unfold rootFreeDecision verdict
    rw [if_neg hr, if_neg (not_not.mpr hdeg), if_neg (by push Not; exact ⟨hLU, he⟩)]
    simp only [← e1, ← e2, ← e3, ← e4]
  · simp only [hullLower, hullUpper, if_neg hdeg]
    unfold rootFreeDecision
    rw [if_neg hr, if_pos hdeg]
    exact verdict_accept_iff.mpr ⟨⟨le_rfl, he⟩, by linarith, he⟩

end Witness

end
end Navier.Semantics.FreeSurfaceExposureCovarianceHull

-- axiom guards (generated)

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.le_sqrt_iff_rootFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.le_sqrt_iff_rootFree

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.sqrt_le_iff_rootFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.sqrt_le_iff_rootFree

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.surdLe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.surdLe_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.surdLt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.surdLt_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.inCut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.inCut_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sqrt_mem_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sqrt_mem_cut_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.neg_sqrt_mem_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.neg_sqrt_mem_cut_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sq_sqrt_ge_dLo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sq_sqrt_ge_dLo

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_sqrt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_neg_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_neg_sqrt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_neg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.clampCut_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.clampCut_cases

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperAt_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_le_upperAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperValue_le_upperAt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperAt_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperAt_le_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperAt_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperAt_lt_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_sqrt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_neg_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_neg_sqrt

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_surd_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_surd_neg_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_surd_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_surd_pos_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_surd_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_surd_neg_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_surd_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_surd_pos_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lower_points_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lower_points_cases

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerAt_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerAt_points

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_lowerAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_lowerAt_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_lowerAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_lowerAt_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_ordered

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeUpper_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeUpper_le_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeUpper_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeUpper_lt_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_freeLower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.le_freeLower_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_freeLower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lt_freeLower_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperLe_iff_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperLe_iff_sources

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperLt_iff_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upperLt_iff_sources

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerGe_iff_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerGe_iff_sources

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerGt_iff_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerGt_iff_sources

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_eq_rootFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_eq_rootFree
