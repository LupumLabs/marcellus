import Navier.Semantics.FreeSurfaceExposureCovariance

/-! Ladder D, foundations. A four-moment witness gives closed intervals for `a = E r`,
`b = E s`, `c = E[r s]`, `d = E[s²]`; its consistent set `K` adds `t = d - b² ≥ 0`, `v ≥ 0`,
`m² ≤ v t` with `m = c - a b`. D20: `K` is exactly the set of moment vectors of finite
weighted sources (four atoms, rational when the data are), so the corrections reachable by
sources equal the image of `K` under `ΔV = 2 m + t`. D3: the zero strata. D13: the slice at
fixed `b` is a box. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceHull

open Set FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

/-- `ΔV = 2 m + t` in raw moments. -/
def change (a b c d : ℝ) : ℝ := 2 * (c - a * b) + (d - b ^ 2)

theorem change_eq_square_form (a b c d : ℝ) :
    change a b c d = 2 * c + d + a ^ 2 - (a + b) ^ 2 := by
  unfold change; ring

/-- Closed intervals `A`, `B`, `C`, `D` for `E r`, `E s`, `E[r s]`, `E[s²]`. -/
structure Witness where
  aLo : ℝ
  aHi : ℝ
  bLo : ℝ
  bHi : ℝ
  cLo : ℝ
  cHi : ℝ
  dLo : ℝ
  dHi : ℝ

namespace Witness

variable (w : Witness)

def InBox (a b c d : ℝ) : Prop :=
  a ∈ Icc w.aLo w.aHi ∧ b ∈ Icc w.bLo w.bHi ∧ c ∈ Icc w.cLo w.cHi ∧ d ∈ Icc w.dLo w.dHi

/-- The consistent set `K` without a retained bound. -/
def Consistent (a b c d v : ℝ) : Prop :=
  w.InBox a b c d ∧ Admissible v (d - b ^ 2) (c - a * b)

/-- The consistent set `K` with `v ≤ V`. -/
def ConsistentV (V a b c d v : ℝ) : Prop := w.Consistent a b c d v ∧ v ≤ V

/-- The image of `K` under `ΔV`. -/
def range : Set ℝ := {x | ∃ a b c d v, w.Consistent a b c d v ∧ change a b c d = x}

def rangeV (V : ℝ) : Set ℝ := {x | ∃ a b c d v, w.ConsistentV V a b c d v ∧ change a b c d = x}

/-- A finite weighted source whose four moments lie in the witness. -/
def Admits {ι : Type*} [Fintype ι] (p : Weights ι) (r s : ι → ℝ) : Prop :=
  w.InBox (p.mean r) (p.mean s) (p.mean fun i => r i * s i) (p.mean fun i => s i ^ 2)

def AdmitsV (V : ℝ) {ι : Type*} [Fintype ι] (p : Weights ι) (r s : ι → ℝ) : Prop :=
  w.Admits p r s ∧ p.cov r r ≤ V

/-- Corrections of all finite weighted sources consistent with the witness. -/
def sourceChanges : Set ℝ :=
  {x | ∃ (ι : Type) (_ : Fintype ι) (p : Weights ι) (r s : ι → ℝ),
    w.Admits p r s ∧ p.change r s = x}

def sourceChangesV (V : ℝ) : Set ℝ :=
  {x | ∃ (ι : Type) (_ : Fintype ι) (p : Weights ι) (r s : ι → ℝ),
    w.AdmitsV V p r s ∧ p.change r s = x}

end Witness

/-! ### Sources give points of `K` -/

section Source

variable {ι : Type*} [Fintype ι] (p : Weights ι) (r s : ι → ℝ)

theorem cov_self_eq_moments (f : ι → ℝ) :
    p.cov f f = p.mean (fun i => f i ^ 2) - p.mean f ^ 2 := by
  simp only [Weights.cov, sq]

theorem source_admissible :
    Admissible (p.cov r r)
      (p.mean (fun i => s i ^ 2) - p.mean s ^ 2)
      (p.mean (fun i => r i * s i) - p.mean r * p.mean s) := by
  have h := p.admissible r s
  rwa [cov_self_eq_moments p s] at h

theorem source_change :
    p.change r s = change (p.mean r) (p.mean s) (p.mean fun i => r i * s i)
      (p.mean fun i => s i ^ 2) := by
  rw [p.change_eq_moments]
  rfl

variable {w : Witness} {p r s}

theorem Witness.Admits.consistent (h : w.Admits p r s) :
    w.Consistent (p.mean r) (p.mean s) (p.mean fun i => r i * s i)
      (p.mean fun i => s i ^ 2) (p.cov r r) :=
  ⟨h, source_admissible p r s⟩

theorem Witness.Admits.change_mem (h : w.Admits p r s) : p.change r s ∈ w.range :=
  ⟨_, _, _, _, _, h.consistent, (source_change p r s).symm⟩

theorem Witness.AdmitsV.change_mem {V : ℝ} (h : w.AdmitsV V p r s) :
    p.change r s ∈ w.rangeV V :=
  ⟨_, _, _, _, _, ⟨h.1.consistent, h.2⟩, (source_change p r s).symm⟩

end Source

/-! ### D20: every point of `K` is a four-atom source -/

section Realize

/-- Two-point law at `(1, -u)` with weights `(u/(1+u), 1/(1+u))`: mean `0`, second moment `u`. -/
def twoPoint (u : ℝ) (hu : 0 ≤ u) : Weights (Fin 2) where
  p := ![u / (1 + u), 1 / (1 + u)]
  nonneg i := by
    fin_cases i
    · exact div_nonneg hu (by linarith)
    · exact div_nonneg zero_le_one (by linarith)
  total := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

def twoValue (u : ℝ) : Fin 2 → ℝ := ![1, -u]

/-- Product of two weight vectors: independent coordinates. -/
def weightsProd {ι κ : Type*} [Fintype ι] [Fintype κ] (p : Weights ι) (q : Weights κ) :
    Weights (ι × κ) where
  p x := p.p x.1 * q.p x.2
  nonneg x := mul_nonneg (p.nonneg x.1) (q.nonneg x.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, q.total, mul_one, p.total]

/-- The realization of `(a, b, c, d, v)`: `Y` two-point with variance `t`, `W` independent
two-point with variance `u = v - m²/t`, `s = b + Y`, `r = a + (m/t) Y + W`. -/
structure Realization where
  t : ℝ
  u : ℝ
  ht : 0 ≤ t
  hu : 0 ≤ u

def Realization.weights (R : Realization) : Weights (Fin 2 × Fin 2) :=
  weightsProd (twoPoint R.t R.ht) (twoPoint R.u R.hu)

def Realization.retained (R : Realization) (a lam : ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun x => a + lam * twoValue R.t x.1 + twoValue R.u x.2

def Realization.omitted (R : Realization) (b : ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun x => b + twoValue R.t x.1

theorem Realization.moments (R : Realization) (a b lam : ℝ) :
    R.weights.mean (R.retained a lam) = a ∧
    R.weights.mean (R.omitted b) = b ∧
    R.weights.mean (fun x => R.retained a lam x * R.omitted b x) = a * b + lam * R.t ∧
    R.weights.mean (fun x => R.omitted b x ^ 2) = b ^ 2 + R.t ∧
    R.weights.cov (R.retained a lam) (R.retained a lam) = lam ^ 2 * R.t + R.u := by
  have h1 : (1 + R.t) ≠ 0 := by linarith [R.ht]
  have h2 : (1 + R.u) ≠ 0 := by linarith [R.hu]
  simp only [Weights.cov, Weights.mean, Realization.weights, weightsProd, twoPoint,
    Realization.retained, Realization.omitted, twoValue, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The parameters of the realization of a point of `K`. -/
theorem realization_parameters {v t m : ℝ} (h : Admissible v t m) :
    0 ≤ v - m ^ 2 / t ∧ m / t * t = m ∧ (m / t) ^ 2 * t + (v - m ^ 2 / t) = v := by
  rcases h.omitted.lt_or_eq with htp | ht0
  · have hcs : m ^ 2 / t ≤ v := by
      rw [div_le_iff₀ htp]; exact h.cauchySchwarz
    refine ⟨by linarith, by field_simp, ?_⟩
    field_simp
    ring
  · subst ht0
    have hm : m = 0 := by nlinarith [h.cauchySchwarz, sq_nonneg m]
    subst hm
    simp [h.retained]

/-- D20: every point of `K` is the moment vector of a four-atom weighted source. -/
theorem realize {a b c d v : ℝ} (h : Admissible v (d - b ^ 2) (c - a * b)) :
    ∃ (p : Weights (Fin 2 × Fin 2)) (r s : Fin 2 × Fin 2 → ℝ),
      p.mean r = a ∧ p.mean s = b ∧ p.mean (fun x => r x * s x) = c ∧
      p.mean (fun x => s x ^ 2) = d ∧ p.cov r r = v := by
  obtain ⟨hu, hlam, hvar⟩ := realization_parameters h
  let R : Realization := ⟨d - b ^ 2, v - (c - a * b) ^ 2 / (d - b ^ 2), h.omitted, hu⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := R.moments a b ((c - a * b) / (d - b ^ 2))
  refine ⟨R.weights, R.retained a ((c - a * b) / (d - b ^ 2)), R.omitted b, e1, e2, ?_, ?_, ?_⟩
  · rw [e3]
    change a * b + (c - a * b) / (d - b ^ 2) * (d - b ^ 2) = c
    rw [hlam]; ring
  · rw [e4]
    change b ^ 2 + (d - b ^ 2) = d
    ring
  · rw [e5]
    exact hvar

/-- The realization uses rational weights and atom values when the data are rational. -/
theorem realize_rational (a b c d v : ℚ)
    (h : Admissible (v : ℝ) ((d : ℝ) - (b : ℝ) ^ 2) ((c : ℝ) - (a : ℝ) * (b : ℝ))) :
    ∃ (p : Weights (Fin 2 × Fin 2)) (r s : Fin 2 × Fin 2 → ℝ),
      (∀ x, p.p x ∈ Set.range ((↑) : ℚ → ℝ)) ∧ (∀ x, r x ∈ Set.range ((↑) : ℚ → ℝ)) ∧
      (∀ x, s x ∈ Set.range ((↑) : ℚ → ℝ)) ∧
      p.mean r = a ∧ p.mean s = b ∧ p.mean (fun x => r x * s x) = c ∧
      p.mean (fun x => s x ^ 2) = d ∧ p.cov r r = v := by
  obtain ⟨hu, hlam, hvar⟩ := realization_parameters h
  let Q : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange
  have hq : ∀ q : ℚ, (q : ℝ) ∈ Q := fun q => ⟨q, by simp⟩
  have hQ : ∀ x : ℝ, x ∈ Q → x ∈ Set.range ((↑) : ℚ → ℝ) := by
    rintro x ⟨q, rfl⟩
    exact ⟨q, by simp⟩
  let R : Realization := ⟨d - b ^ 2, v - (c - a * b) ^ 2 / (d - b ^ 2), h.omitted, hu⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := R.moments a b ((c - a * b) / (d - b ^ 2))
  refine ⟨R.weights, R.retained a ((c - a * b) / (d - b ^ 2)), R.omitted b, ?_, ?_, ?_, e1, e2,
    ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩
    apply hQ
    fin_cases i <;> fin_cases j <;>
      simp only [R, Realization.weights, weightsProd, twoPoint, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      repeat' first | apply Q.mul_mem | apply Q.div_mem | apply Q.add_mem | apply Q.sub_mem |
        apply Q.neg_mem | apply Q.inv_mem | apply Q.pow_mem | apply Q.one_mem | apply hq
  · rintro ⟨i, j⟩
    apply hQ
    fin_cases i <;> fin_cases j <;>
      simp only [R, Realization.retained, twoValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      repeat' first | apply Q.mul_mem | apply Q.div_mem | apply Q.add_mem | apply Q.sub_mem |
        apply Q.neg_mem | apply Q.inv_mem | apply Q.pow_mem | apply Q.one_mem | apply hq
  · rintro ⟨i, j⟩
    apply hQ
    fin_cases i <;> fin_cases j <;>
      simp only [R, Realization.omitted, twoValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      repeat' first | apply Q.mul_mem | apply Q.div_mem | apply Q.add_mem | apply Q.sub_mem |
        apply Q.neg_mem | apply Q.inv_mem | apply Q.pow_mem | apply Q.one_mem | apply hq
  · rw [e3]
    change (a : ℝ) * b + (c - a * b) / (d - b ^ 2) * (d - b ^ 2) = c
    rw [hlam]; ring
  · rw [e4]
    change (b : ℝ) ^ 2 + (d - b ^ 2) = d
    ring
  · rw [e5]
    exact hvar

namespace Witness

variable {w : Witness}

theorem Consistent.realize {a b c d v : ℝ} (h : w.Consistent a b c d v) :
    ∃ (p : Weights (Fin 2 × Fin 2)) (r s : Fin 2 × Fin 2 → ℝ),
      w.Admits p r s ∧ p.cov r r = v ∧ p.change r s = change a b c d := by
  obtain ⟨p, r, s, e1, e2, e3, e4, e5⟩ := FreeSurfaceExposureCovarianceHull.realize h.2
  refine ⟨p, r, s, ?_, e5, ?_⟩
  · unfold Admits; rw [e1, e2, e3, e4]; exact h.1
  · rw [source_change, e1, e2, e3, e4]

/-- D20, the set form: corrections reachable by sources are exactly the image of `K`. -/
theorem sourceChanges_eq_range (w : Witness) : w.sourceChanges = w.range := by
  ext x
  constructor
  · rintro ⟨ι, _, p, r, s, h, rfl⟩
    exact h.change_mem
  · rintro ⟨a, b, c, d, v, h, rfl⟩
    obtain ⟨p, r, s, hp, _, hc⟩ := h.realize
    exact ⟨Fin 2 × Fin 2, inferInstance, p, r, s, hp, hc⟩

theorem sourceChangesV_eq_rangeV (w : Witness) (V : ℝ) : w.sourceChangesV V = w.rangeV V := by
  ext x
  constructor
  · rintro ⟨ι, _, p, r, s, h, rfl⟩
    exact h.change_mem
  · rintro ⟨a, b, c, d, v, ⟨h, hv⟩, rfl⟩
    obtain ⟨p, r, s, hp, hvar, hc⟩ := h.realize
    exact ⟨Fin 2 × Fin 2, inferInstance, p, r, s, ⟨hp, hvar ▸ hv⟩, hc⟩

/-- "No source" in any universe is "no point of `K`". -/
theorem exists_source_iff (w : Witness) :
    (∃ (ι : Type) (_ : Fintype ι) (p : Weights ι) (r s : ι → ℝ), w.Admits p r s) ↔
      ∃ a b c d v, w.Consistent a b c d v := by
  constructor
  · rintro ⟨ι, _, p, r, s, h⟩
    exact ⟨_, _, _, _, _, h.consistent⟩
  · rintro ⟨a, b, c, d, v, h⟩
    obtain ⟨p, r, s, hp, _, _⟩ := h.realize
    exact ⟨Fin 2 × Fin 2, inferInstance, p, r, s, hp⟩

theorem range_nonempty_iff (w : Witness) :
    w.range.Nonempty ↔ ∃ a b c d v, w.Consistent a b c d v := by
  constructor
  · rintro ⟨x, a, b, c, d, v, h, _⟩
    exact ⟨a, b, c, d, v, h⟩
  · rintro ⟨a, b, c, d, v, h⟩
    exact ⟨_, a, b, c, d, v, h, rfl⟩

end Witness

end Realize

/-! ### The measure layer: every square-integrable source gives a point of `K` -/

section Measure

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r s : Ω → ℝ}

theorem measure_change_mem {w : Witness} (hr : MemLp r 2 μ) (hs : MemLp s 2 μ)
    (h : w.InBox μ[r] μ[s] μ[r * s] μ[s ^ 2]) :
    Var[r + s; μ] - Var[r; μ] ∈ w.range := by
  have hadm := measure_admissible hr hs
  rw [covariance_eq_sub hr hs, variance_eq_sub hs] at hadm
  refine ⟨_, _, _, _, _, ⟨h, hadm⟩, ?_⟩
  rw [measure_change hr hs]
  rfl

end Measure

/-! ### D3: the zero strata -/

section Strata

variable {v t m : ℝ}

theorem cross_eq_zero_of_omitted_zero (h : Admissible v t m) (ht : t = 0) : m = 0 := by
  have := h.cauchySchwarz
  rw [ht, mul_zero] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg m))

theorem cross_eq_zero_of_retained_zero (h : Admissible v t m) (hv : v = 0) : m = 0 := by
  have := h.cauchySchwarz
  rw [hv, zero_mul] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg m))

/-- D3: on `t = 0` the correction is `0`, whatever `v` and `V`. -/
theorem change_eq_zero_of_omitted_zero (h : Admissible v t m) (ht : t = 0) : 2 * m + t = 0 := by
  rw [cross_eq_zero_of_omitted_zero h ht, ht]; ring

/-- D3: on `v = 0` the correction is `t`. -/
theorem change_eq_omitted_of_retained_zero (h : Admissible v t m) (hv : v = 0) :
    2 * m + t = t := by
  rw [cross_eq_zero_of_retained_zero h hv]; ring

theorem Witness.Consistent.change_eq_zero {w : Witness} {a b c d v : ℝ}
    (h : w.Consistent a b c d v) (ht : d = b ^ 2) : change a b c d = 0 :=
  change_eq_zero_of_omitted_zero h.2 (by rw [ht]; ring)

theorem Witness.Consistent.change_eq_omitted {w : Witness} {a b c d v : ℝ}
    (h : w.Consistent a b c d v) (hv : v = 0) : change a b c d = d - b ^ 2 :=
  change_eq_omitted_of_retained_zero h.2 hv

end Strata

/-! ### D13: the slice at fixed `b` -/

namespace Witness

variable (w : Witness)

def crossLow (b : ℝ) : ℝ := w.cLo - max (w.aLo * b) (w.aHi * b)

def crossHigh (b : ℝ) : ℝ := w.cHi - min (w.aLo * b) (w.aHi * b)

theorem crossLow_of_nonneg {b : ℝ} (hA : w.aLo ≤ w.aHi) (hb : 0 ≤ b) :
    w.crossLow b = w.cLo - w.aHi * b := by
  rw [crossLow, max_eq_right (mul_le_mul_of_nonneg_right hA hb)]

theorem crossHigh_of_nonneg {b : ℝ} (hA : w.aLo ≤ w.aHi) (hb : 0 ≤ b) :
    w.crossHigh b = w.cHi - w.aLo * b := by
  rw [crossHigh, min_eq_left (mul_le_mul_of_nonneg_right hA hb)]

theorem crossLow_of_nonpos {b : ℝ} (hA : w.aLo ≤ w.aHi) (hb : b ≤ 0) :
    w.crossLow b = w.cLo - w.aLo * b := by
  rw [crossLow, max_eq_left (mul_le_mul_of_nonpos_right hA hb)]

theorem crossHigh_of_nonpos {b : ℝ} (hA : w.aLo ≤ w.aHi) (hb : b ≤ 0) :
    w.crossHigh b = w.cHi - w.aHi * b := by
  rw [crossHigh, min_eq_right (mul_le_mul_of_nonpos_right hA hb)]

theorem product_image {b : ℝ} (hA : w.aLo ≤ w.aHi) :
    (fun a => a * b) '' Icc w.aLo w.aHi =
      Icc (min (w.aLo * b) (w.aHi * b)) (max (w.aLo * b) (w.aHi * b)) := by
  apply Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    rcases le_total 0 b with hb | hb
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right ha.1 hb),
        le_max_of_le_right (mul_le_mul_of_nonneg_right ha.2 hb)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right ha.2 hb),
        le_max_of_le_left (mul_le_mul_of_nonpos_right ha.1 hb)⟩
  · have hc : ContinuousOn (fun a : ℝ => a * b) (uIcc w.aLo w.aHi) :=
      (continuous_id.mul continuous_const).continuousOn
    have := intermediate_value_uIcc hc
    rwa [uIcc_of_le hA, uIcc] at this

/-- D13: at fixed `b`, `(m, t)` ranges over the box
`[c₀ - max(A b), c₁ - min(A b)] × [d₀ - b², d₁ - b²]`. -/
theorem slice_iff {b m t : ℝ} (hA : w.aLo ≤ w.aHi) (hC : w.cLo ≤ w.cHi) :
    (∃ a c d, a ∈ Icc w.aLo w.aHi ∧ c ∈ Icc w.cLo w.cHi ∧ d ∈ Icc w.dLo w.dHi ∧
        c - a * b = m ∧ d - b ^ 2 = t) ↔
      m ∈ Icc (w.crossLow b) (w.crossHigh b) ∧ t ∈ Icc (w.dLo - b ^ 2) (w.dHi - b ^ 2) := by
  constructor
  · rintro ⟨a, c, d, ha, hc, hd, rfl, rfl⟩
    have hp : a * b ∈ (fun a => a * b) '' Icc w.aLo w.aHi := ⟨a, ha, rfl⟩
    rw [w.product_image hA] at hp
    exact ⟨⟨by unfold crossLow; linarith [hc.1, hp.2], by unfold crossHigh; linarith [hc.2, hp.1]⟩,
      ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩
  · rintro ⟨⟨hm1, hm2⟩, ht1, ht2⟩
    unfold crossLow at hm1
    unfold crossHigh at hm2
    set pl := min (w.aLo * b) (w.aHi * b)
    set ph := max (w.aLo * b) (w.aHi * b)
    have hlh : pl ≤ ph := min_le_max
    have hp : max pl (w.cLo - m) ∈ Icc pl ph := ⟨le_max_left _ _, max_le hlh (by linarith)⟩
    rw [← w.product_image hA] at hp
    obtain ⟨a, ha, hab⟩ := hp
    simp only at hab
    refine ⟨a, m + a * b, t + b ^ 2, ha, ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, by ring, by ring⟩
    · rw [hab]; linarith [le_max_right pl (w.cLo - m)]
    · rw [hab]
      rcases le_total pl (w.cLo - m) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith

/-- D13: the image of `K` is the union over `b ∈ B` of the slice boxes, cut by `t ≥ 0` and
Cauchy-Schwarz. -/
theorem range_eq_slices (hA : w.aLo ≤ w.aHi) (hC : w.cLo ≤ w.cHi) :
    w.range = {x | ∃ b ∈ Icc w.bLo w.bHi, ∃ m t v,
      m ∈ Icc (w.crossLow b) (w.crossHigh b) ∧ t ∈ Icc (w.dLo - b ^ 2) (w.dHi - b ^ 2) ∧
        Admissible v t m ∧ 2 * m + t = x} := by
  ext x
  constructor
  · rintro ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
    obtain ⟨hm, ht⟩ := (w.slice_iff hA hC).mp ⟨a, c, d, ha, hc, hd, rfl, rfl⟩
    exact ⟨b, hb, _, _, v, hm, ht, hadm, rfl⟩
  · rintro ⟨b, hb, m, t, v, hm, ht, hadm, rfl⟩
    obtain ⟨a, c, d, ha, hc, hd, rfl, rfl⟩ := (w.slice_iff hA hC).mpr ⟨hm, ht⟩
    exact ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩

theorem rangeV_eq_slices (V : ℝ) (hA : w.aLo ≤ w.aHi) (hC : w.cLo ≤ w.cHi) :
    w.rangeV V = {x | ∃ b ∈ Icc w.bLo w.bHi, ∃ m t v,
      m ∈ Icc (w.crossLow b) (w.crossHigh b) ∧ t ∈ Icc (w.dLo - b ^ 2) (w.dHi - b ^ 2) ∧
        Admissible v t m ∧ v ≤ V ∧ 2 * m + t = x} := by
  ext x
  constructor
  · rintro ⟨a, b, c, d, v, ⟨⟨⟨ha, hb, hc, hd⟩, hadm⟩, hv⟩, rfl⟩
    obtain ⟨hm, ht⟩ := (w.slice_iff hA hC).mp ⟨a, c, d, ha, hc, hd, rfl, rfl⟩
    exact ⟨b, hb, _, _, v, hm, ht, hadm, hv, rfl⟩
  · rintro ⟨b, hb, m, t, v, hm, ht, hadm, hv, rfl⟩
    obtain ⟨a, c, d, ha, hc, hd, rfl, rfl⟩ := (w.slice_iff hA hC).mpr ⟨hm, ht⟩
    exact ⟨a, b, c, d, v, ⟨⟨⟨ha, hb, hc, hd⟩, hadm⟩, hv⟩, rfl⟩

end Witness

end
end Navier.Semantics.FreeSurfaceExposureCovarianceHull

-- axiom guards (generated)

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.change_eq_square_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.change_eq_square_form

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.cov_self_eq_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.cov_self_eq_moments

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.source_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.source_admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.source_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.source_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Admits.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Admits.consistent

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Admits.change_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Admits.change_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.AdmitsV.change_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.AdmitsV.change_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Realization.moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Realization.moments

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.realization_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.realization_parameters

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.realize

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.realize_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.realize_rational

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.realize

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sourceChanges_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sourceChanges_eq_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sourceChangesV_eq_rangeV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sourceChangesV_eq_rangeV

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.exists_source_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.exists_source_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_nonempty_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.measure_change_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.measure_change_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.cross_eq_zero_of_omitted_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.cross_eq_zero_of_omitted_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.cross_eq_zero_of_retained_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.cross_eq_zero_of_retained_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.change_eq_zero_of_omitted_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.change_eq_zero_of_omitted_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.change_eq_omitted_of_retained_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.change_eq_omitted_of_retained_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.change_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.change_eq_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.change_eq_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.change_eq_omitted

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossLow_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossLow_of_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossHigh_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossHigh_of_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossLow_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossLow_of_nonpos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossHigh_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossHigh_of_nonpos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.product_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.product_image

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.slice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.slice_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_eq_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_eq_slices

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.rangeV_eq_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.rangeV_eq_slices
