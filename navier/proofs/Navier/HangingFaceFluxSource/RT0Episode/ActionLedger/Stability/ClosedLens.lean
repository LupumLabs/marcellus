import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Coercivity
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Progress

/-! # Row circulations in a closed lens

A measurable cap of a lens carries a fraction in `[0,1]` of the integral of
each fixed-sign curl density. The fraction is chosen separately for each row.
The cap and full-contour Green identities then give the exact weighted residual
formula for its vector integral and the bound `√(Λ h E)`. A two-row factorization
per PSD numerator uses the same affine masses in the metric and energy remainder.

Integrating the metric Lipschitz bound along the arclength connector gives the
quadratic displacement inequality. Continuity, the change-of-clock slope
transfer, and the energy-to-length comparison yield the polynomial growth
coefficient on an ordered interval of any width up to the supplied window.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.ClosedLens

open PotentialLower (Coord)

noncomputable section

private theorem fraction_of_ordered {A B : ℝ}
    (ordered : (0 ≤ A ∧ A ≤ B) ∨ (A ≤ 0 ∧ B ≤ A)) :
    A / B ∈ Icc (0 : ℝ) 1 ∧ A = A / B * B := by
  by_cases hB : B = 0
  · subst B
    have hA : A = 0 := ordered.elim (fun h => le_antisymm h.2 h.1)
      (fun h => le_antisymm h.1 h.2)
    simp [hA]
  refine ⟨?_, (div_mul_cancel₀ _ hB).symm⟩
  rcases ordered with ⟨hA, hAB⟩ | ⟨hA, hBA⟩
  · exact ⟨div_nonneg hA (hA.trans hAB), div_le_one_of_le₀ hAB (hA.trans hAB)⟩
  · exact ⟨div_nonneg_of_nonpos hA (hBA.trans hA), div_le_one_of_ge hBA (hBA.trans hA)⟩

/-- The signed cap-to-whole ratio is in the unit interval for either orientation.
The ratio is zero when the whole integral vanishes, and the cap then has zero integral. -/
theorem cap_fraction {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {cap lens : Set X} {curl : X → ℝ} (sub : cap ⊆ lens)
    (hcurl : IntegrableOn curl lens μ)
    (sign : (0 ≤ᵐ[μ.restrict lens] curl) ∨ (curl ≤ᵐ[μ.restrict lens] 0)) :
    let A := ∫ x in cap, curl x ∂μ
    let B := ∫ x in lens, curl x ∂μ
    A / B ∈ Icc (0 : ℝ) 1 ∧ A = A / B * B := by
  apply fraction_of_ordered
  rcases sign with pos | neg
  · exact Or.inl ⟨setIntegral_nonneg_of_ae_restrict
      (pos.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))),
      setIntegral_mono_set hcurl pos sub.eventuallyLE⟩
  · have hn : 0 ≤ᵐ[μ.restrict lens] (fun x => -curl x) :=
      neg.mono fun x hx => neg_nonneg.mpr hx
    have ord := setIntegral_mono_set hcurl.neg hn sub.eventuallyLE
    change (∫ x in cap, -curl x ∂μ) ≤ ∫ x in lens, -curl x ∂μ at ord
    simp only [integral_neg] at ord
    exact Or.inr ⟨setIntegral_nonpos_of_ae_restrict
      (neg.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))), by linarith⟩

/-- The curl of the row one-form with affine denominator, with a common orientation factor. -/
def rowCurl (T : MassTerm) (c : Coord) (orientation : ℝ) (x : Coord) : ℝ :=
  (orientation * (c.1 * T.b₂ - c.2 * T.b₁)) / T.mass x ^ 2

/-- The numerator fixes the sign on every subset of the lens. -/
theorem rowCurl_sign (T : MassTerm) (c : Coord) (orientation : ℝ) (μ : Measure Coord) :
    (0 ≤ᵐ[μ] rowCurl T c orientation) ∨ (rowCurl T c orientation ≤ᵐ[μ] 0) := by
  rcases le_total 0 (orientation * (c.1 * T.b₂ - c.2 * T.b₁)) with h | h
  · exact Or.inl (Filter.Eventually.of_forall fun x => div_nonneg h (sq_nonneg _))
  · exact Or.inr (Filter.Eventually.of_forall fun x => div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))

/-- On positive mass the density is the difference of the two partial derivatives
of the one-form coefficients, with the chosen contour orientation. -/
theorem rowCurl_eq_partials (T : MassTerm) (c x : Coord) (orientation : ℝ)
    (hm : 0 < T.mass x) :
    rowCurl T c orientation x = orientation *
      (deriv (fun u => c.2 / T.mass (u, x.2)) x.1 -
        deriv (fun u => c.1 / T.mass (x.1, u)) x.2) := by
  have hx : HasDerivAt (fun u => T.mass (u, x.2)) T.b₁ x.1 := by
    simpa [MassTerm.mass] using
      (((hasDerivAt_const x.1 T.m₀).add ((hasDerivAt_id' x.1).const_mul T.b₁)).add_const (T.b₂ * x.2))
  have hy : HasDerivAt (fun u => T.mass (x.1, u)) T.b₂ x.2 := by
    simpa only [MassTerm.mass, mul_one] using
      (((hasDerivAt_id' x.2).const_mul T.b₂).const_add (T.m₀ + T.b₁ * x.1))
  rw [((hasDerivAt_const x.1 c.2).fun_div hx hm.ne').deriv,
    ((hasDerivAt_const x.2 c.1).fun_div hy hm.ne').deriv]
  unfold rowCurl
  ring

/-- Projections onto the constant rows of the numerators. -/
def rowDot (c v : Coord) : ℝ := c.1 * v.1 + c.2 * v.2

variable {ι : Type*} [Fintype ι]

/-- The connector vector assembled from its scalar one-form integrals. -/
def rowVector (c : ι → Coord) (a : ι → ℝ) : Coord :=
  (∑ j, (c j).1 * a j, ∑ j, (c j).2 * a j)

private theorem dot_rowVector (k : Coord) (c : ι → Coord) (a : ι → ℝ) :
    rowDot k (rowVector c a) = ∑ j, rowDot k (c j) * a j := by
  simp only [rowDot, rowVector, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The prefix residual minus the connector equals the cap integral. At the common
terminal endpoint the full residual equals the full lens integral. -/
theorem connector_row_formula {T : MassTerm} {c : Coord} {cap lens : Set Coord}
    {orientation initial whole connector : ℝ} (sub : cap ⊆ lens)
    (hi : IntegrableOn (rowCurl T c orientation) lens)
    (capGreen : initial - connector = ∫ x in cap, rowCurl T c orientation x)
    (lensGreen : whole = ∫ x in lens, rowCurl T c orientation x) :
    ∃ θ ∈ Icc (0 : ℝ) 1, connector = initial - θ * whole := by
  obtain ⟨hθ, he⟩ := cap_fraction sub hi (rowCurl_sign T c orientation _)
  refine ⟨_, hθ, ?_⟩
  rw [lensGreen]
  linarith

/-- Weighted Young inequality in a single row. The residual multiplier is a contraction. -/
private theorem young_row {k c m w d : ℝ} (hm : 0 < m) (hw : w ^ 2 ≤ d ^ 2) :
    2 * k * (c * w) ≤ k ^ 2 * (c ^ 2 / m) + m * d ^ 2 := by
  calc
    2 * k * (c * w) ≤ (k ^ 2 * c ^ 2 + (m * w) ^ 2) / m := by
      apply (le_div_iff₀ hm).2
      nlinarith only [sq_nonneg (k * c - m * w)]
    _ = k ^ 2 * (c ^ 2 / m) + m * w ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- The vector connector bound for prescribed cap fractions. It uses upper ellipticity
after summing the exact reciprocal masses at each time. The energy uses the same
masses as direct weights. -/
theorem weighted_connector_norm_le (c : ι → Coord) (m d : ι → ℝ → ℝ) (a θ : ι → ℝ)
    {h t Λ : ℝ} (ht : t ∈ Icc 0 h) (hΛ : 0 ≤ Λ)
    (hm : ∀ s ∈ Icc 0 h, ∀ j, 0 < m j s)
    (upper : ∀ s ∈ Icc 0 h, ∀ k : Coord,
      (∑ j, rowDot k (c j) ^ 2 / m j s) ≤ Λ * euclid k ^ 2)
    (hd : ∀ j, IntervalIntegrable (d j) volume 0 h)
    (hE : ∀ j, IntervalIntegrable (fun s => m j s * d j s ^ 2) volume 0 h)
    (hθ : ∀ j, θ j ∈ Icc (0 : ℝ) 1)
    (hrow : ∀ j, a j = (∫ s in (0 : ℝ)..t, d j s) - θ j * ∫ s in (0 : ℝ)..h, d j s) :
    euclid (rowVector c a) ≤
      Real.sqrt (Λ * h * ∑ j, ∫ s in (0 : ℝ)..h, m j s * d j s ^ 2) := by
  classical
  have hh := ht.1.trans ht.2
  let W (j : ι) (s : ℝ) := (Ioc 0 t).indicator (d j) s - θ j * d j s
  have iW (j : ι) : IntervalIntegrable (W j) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).2
      (((hd j).1.indicator measurableSet_Ioc).sub ((hd j).1.const_mul _))
  have intW (j : ι) : (∫ s in (0 : ℝ)..h, W j s) = a j := by
    rw [hrow, intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le hh]
    unfold W
    rw [integral_sub ((hd j).1.indicator measurableSet_Ioc) ((hd j).1.const_mul _),
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc le_rfl ht.2),
      integral_const_mul]
  have wSq (j : ι) (s : ℝ) : W j s ^ 2 ≤ d j s ^ 2 := by
    have h₀ := (hθ j).1
    have h₁ := (hθ j).2
    by_cases hs : s ∈ Ioc 0 t
    · simp only [W, indicator_of_mem hs]
      have hc : (1 - θ j) ^ 2 ≤ 1 := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
      nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (d j s))]
    · simp only [W, indicator_of_notMem hs, zero_sub, neg_sq, mul_pow]
      have hc : θ j ^ 2 ≤ 1 := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
      simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg (d j s))
  let q := rowVector c a
  let proj (s : ℝ) := ∑ j, rowDot q (c j) * W j s
  let energy (s : ℝ) := ∑ j, m j s * d j s ^ 2
  have iproj : IntervalIntegrable proj volume 0 h := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).2
    exact integrable_finsetSum _ (fun j _ => (iW j).1.const_mul (rowDot q (c j)))
  have ienergy : IntervalIntegrable energy volume 0 h := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).2
    exact integrable_finsetSum _ (fun j _ => (hE j).1)
  have projInt : (∫ s in (0 : ℝ)..h, proj s) = euclid q ^ 2 := by
    unfold proj
    rw [intervalIntegral.integral_finsetSum (fun j _ => (iW j).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, intW, ← dot_rowVector]
    change rowDot q q = euclid q ^ 2
    rw [euclid_sq, rowDot]
    ring
  have eneInt : (∫ s in (0 : ℝ)..h, energy s) =
      ∑ j, ∫ s in (0 : ℝ)..h, m j s * d j s ^ 2 :=
    intervalIntegral.integral_finsetSum fun j _ => hE j
  have quad (k : ℝ) : 0 ≤ k ^ 2 * (Λ * h * euclid q ^ 2) - 2 * k * (euclid q ^ 2) +
      ∑ j, ∫ s in (0 : ℝ)..h, m j s * d j s ^ 2 := by
    have point (s : ℝ) (hs : s ∈ Icc 0 h) :
        2 * k * proj s ≤ k ^ 2 * (Λ * euclid q ^ 2) + energy s := by
      calc
        2 * k * proj s ≤ k ^ 2 * (∑ j, rowDot q (c j) ^ 2 / m j s) + energy s := by
          simp only [proj, energy, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => young_row (hm s hs j) (wSq j s)
        _ ≤ _ := by gcongr; exact upper s hs q
    have bound := intervalIntegral.integral_mono_on hh (iproj.const_mul (2 * k))
      (IntervalIntegrable.add intervalIntegrable_const ienergy) point
    rw [intervalIntegral.integral_const_mul, projInt,
      intervalIntegral.integral_add intervalIntegrable_const ienergy, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, eneInt] at bound
    linarith only [bound]
  have cs := sq_le_of_quadratic (mul_nonneg (mul_nonneg hΛ hh) (sq_nonneg (euclid q))) quad
  change euclid q ≤ _
  rcases (euclid_nonneg q).eq_or_lt with zero | pos
  · rw [← zero]
    exact Real.sqrt_nonneg _
  · apply Real.le_sqrt_of_sq_le
    by_contra! hfail
    nlinarith only [cs, mul_pos (sub_pos.mpr hfail) (sq_pos_of_pos pos)]

/-- Difference of row one-form evaluations at the two physical-time velocities. -/
def rowResidual (T : MassTerm) (c r R v V : Coord) : ℝ :=
  rowDot c V / T.mass R - rowDot c v / T.mass r

/-- Vector integral along the connector, from the two oriented Green identities.
The physical-time paths supply the positions and velocities in the row residual.
The square root has no dependence on the number of rows. -/
theorem connector_norm_le (T : ι → MassTerm) (c : ι → Coord) (r R v V : ℝ → Coord)
    (a : ι → ℝ) {h t Λ orientation : ℝ} {cap lens : Set Coord}
    (ht : t ∈ Icc 0 h) (hΛ : 0 ≤ Λ) (sub : cap ⊆ lens)
    (hi : ∀ j, IntegrableOn (rowCurl (T j) (c j) orientation) lens)
    (mass : ∀ s ∈ Icc 0 h, ∀ j, 0 < (T j).mass (R s))
    (upper : ∀ s ∈ Icc 0 h, ∀ k : Coord,
      (∑ j, rowDot k (c j) ^ 2 / (T j).mass (R s)) ≤ Λ * euclid k ^ 2)
    (hd : ∀ j, IntervalIntegrable
      (fun s => rowResidual (T j) (c j) (r s) (R s) (v s) (V s)) volume 0 h)
    (hE : ∀ j, IntervalIntegrable (fun s =>
      (T j).mass (R s) * rowResidual (T j) (c j) (r s) (R s) (v s) (V s) ^ 2) volume 0 h)
    (capGreen : ∀ j, (∫ s in (0 : ℝ)..t, rowResidual (T j) (c j) (r s) (R s) (v s) (V s)) -
      a j = ∫ x in cap, rowCurl (T j) (c j) orientation x)
    (lensGreen : ∀ j, (∫ s in (0 : ℝ)..h, rowResidual (T j) (c j) (r s) (R s) (v s) (V s)) =
      ∫ x in lens, rowCurl (T j) (c j) orientation x) :
    euclid (rowVector c a) ≤ Real.sqrt (Λ * h * ∑ j, ∫ s in (0 : ℝ)..h,
      (T j).mass (R s) * rowResidual (T j) (c j) (r s) (R s) (v s) (V s) ^ 2) := by
  choose θ hθ hrow using fun j => connector_row_formula sub (hi j) (capGreen j) (lensGreen j)
  exact weighted_connector_norm_le c _ _ a θ ht hΛ mass upper hd hE hθ hrow

/-- The bilinear metric assembled from the fixed rows and their affine masses. -/
def rowMetric (T : ι → MassTerm) (c : ι → Coord) (x k v : Coord) : ℝ :=
  ∑ j, rowDot k (c j) * (rowDot (c j) v / (T j).mass x)

/-- A positive semidefinite planar numerator, including the singular case,
has a two-row factorization. -/
theorem psd_two_rows (T : MassTerm) (psd : T.PSD) :
    ∃ c₁ c₂ : Coord, ∀ k v, T.form k v =
      rowDot c₁ k * rowDot c₁ v + rowDot c₂ k * rowDot c₂ v := by
  obtain ⟨hA, hD, det⟩ := psd
  let a := Real.sqrt T.s₁₁
  let b := T.s₁₂ / a
  have ha : a ^ 2 = T.s₁₁ := Real.sq_sqrt hA
  have coeff : a * b = T.s₁₂ ∧ b ^ 2 ≤ T.s₂₂ := by
    rcases hA.eq_or_lt with zero | pos
    · have off : T.s₁₂ = 0 := by
        rw [← zero, zero_mul] at det
        exact sq_eq_zero_iff.mp (le_antisymm det (sq_nonneg _))
      simp [a, b, ← zero, off, hD]
    · have ap : 0 < a := Real.sqrt_pos.mpr pos
      constructor
      · dsimp only [b]; field_simp
      · dsimp only [b]
        rw [div_pow, ha, div_le_iff₀ pos]
        nlinarith only [det]
  let d := Real.sqrt (T.s₂₂ - b ^ 2)
  have dSq : d ^ 2 = T.s₂₂ - b ^ 2 := Real.sq_sqrt (sub_nonneg.mpr coeff.2)
  have hD' : T.s₂₂ = b ^ 2 + d ^ 2 := by linarith
  refine ⟨(a, b), (0, d), fun k v => ?_⟩
  simp only [MassTerm.form, rowDot, zero_mul, zero_add, ← ha, ← coeff.1, hD']
  ring

private theorem scaled_row_square (T : MassTerm) (c x y v V : Coord)
    (hx : 0 < T.mass x) (hy : 0 < T.mass y) :
    rowDot c (V - (T.mass y / T.mass x) • v) * rowDot c (V - (T.mass y / T.mass x) • v) /
      T.mass y = T.mass y * rowResidual T c x y v V ^ 2 := by
  simp only [rowResidual, rowDot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  field_simp
  ring

/-- Every finite PSD metric admits rows that simultaneously reproduce its
bilinear form and its exact action remainder. Each pair retains the original
affine mass in both identities. -/
theorem exists_rows_metric_and_energy (T : ι → MassTerm) (psd : ∀ j, (T j).PSD) :
    ∃ c : ι × Bool → Coord,
      (∀ x k v, metric T x k v = rowMetric (fun i => T i.1) c x k v) ∧
      ∀ x y v V, (∀ j, 0 < (T j).mass x) → (∀ j, 0 < (T j).mass y) →
        lagrangian T y V - lagrangian T x v - variation T x v (y - x) (V - v) =
          ∑ i, (T i.1).mass y * rowResidual (T i.1) (c i) x y v V ^ 2 := by
  classical
  choose c₁ c₂ factor using fun j => psd_two_rows (T j) (psd j)
  let c (i : ι × Bool) := if i.2 then c₁ i.1 else c₂ i.1
  refine ⟨c, ?_, ?_⟩
  · intro x k v
    rw [metric, rowMetric, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, factor]
    simp [c, rowDot]
    ring
  · intro x y v V hx hy
    rw [bregman_eq T hx hy, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, factor, add_div, scaled_row_square _ _ _ _ _ _ (hx j) (hy j),
      scaled_row_square _ _ _ _ _ _ (hx j) (hy j)]
    simp [c]

/-- Project the metric integral on the actual displacement. The arclength
connector supplies its speed bound, the distance bound to its midpoint, its row
line integrals, and the fundamental theorem for its displacement. The metric
Lipschitz bound is integrated along the connector. -/
theorem connector_midpoint_quadratic (T : ι → MassTerm) (c : ι → Coord)
    (path vel : ℝ → Coord) (a : ι → ℝ) (z : Coord) {len L lam : ℝ}
    (hlen : 0 ≤ len) (hL : 0 ≤ L) (short : len ≤ Real.sqrt 2 * euclid z)
    (unit : ∀ s ∈ Icc 0 len, euclid (vel s) ≤ 1)
    (arc : ∀ s ∈ Icc 0 len, euclid (path s - path (len / 2)) ≤ |len / 2 - s|)
    (iv : ∀ j, IntervalIntegrable (fun s => rowDot (c j) (vel s)) volume 0 len)
    (iline : ∀ j, IntervalIntegrable
      (fun s => rowDot (c j) (vel s) / (T j).mass (path s)) volume 0 len)
    (displacement : ∀ j, (∫ s in (0 : ℝ)..len, rowDot (c j) (vel s)) = rowDot (c j) z)
    (line : ∀ j, (∫ s in (0 : ℝ)..len, rowDot (c j) (vel s) / (T j).mass (path s)) = a j)
    (elliptic : lam * euclid z ^ 2 ≤ rowMetric T c (path (len / 2)) z z)
    (lip : ∀ s ∈ Icc 0 len,
      |rowMetric T c (path (len / 2)) z (vel s) - rowMetric T c (path s) z (vel s)| ≤
        L * euclid (path s - path (len / 2)) * euclid z * euclid (vel s)) :
    lam * euclid z - L * euclid z ^ 2 / 2 ≤ euclid (rowVector c a) := by
  classical
  let mid := path (len / 2)
  have imid (j : ι) : IntervalIntegrable
      (fun s => rowDot (c j) (vel s) / (T j).mass mid) volume 0 len :=
    (iv j).div_const _
  have ipair (f : ι → ℝ → ℝ) (hf : ∀ j, IntervalIntegrable (f j) volume 0 len) :
      IntervalIntegrable (fun s => ∑ j, rowDot z (c j) * f j s) volume 0 len := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlen).2
    exact integrable_finsetSum _ (fun j _ => (hf j).1.const_mul _)
  have iF : IntervalIntegrable (fun s => rowMetric T c mid z (vel s)) volume 0 len := ipair _ imid
  have iC : IntervalIntegrable (fun s => rowMetric T c (path s) z (vel s)) volume 0 len :=
    ipair _ iline
  have intF : (∫ s in (0 : ℝ)..len, rowMetric T c mid z (vel s)) = rowMetric T c mid z z := by
    simp only [rowMetric, intervalIntegral.integral_finsetSum (fun j _ => (imid j).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div, displacement]
  have intC : (∫ s in (0 : ℝ)..len, rowMetric T c (path s) z (vel s)) =
      rowDot z (rowVector c a) := by
    simp only [rowMetric, intervalIntegral.integral_finsetSum (fun j _ => (iline j).const_mul _),
      intervalIntegral.integral_const_mul, line, dot_rowVector]
  have point (s : ℝ) (hs : s ∈ Icc 0 len) :
      rowMetric T c mid z (vel s) - rowMetric T c (path s) z (vel s) ≤
        (L * euclid z) * |len / 2 - s| := by
    have signed := (le_abs_self _).trans (lip s hs)
    have speed := mul_le_mul_of_nonneg_left (unit s hs)
      (mul_nonneg (mul_nonneg hL (euclid_nonneg (path s - mid))) (euclid_nonneg z))
    have dist := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (arc s hs) hL)
      (euclid_nonneg z)
    dsimp only [mid] at *
    nlinarith only [signed, speed, dist]
  have cont : Continuous (fun s : ℝ => (L * euclid z) * |len / 2 - s|) := by fun_prop
  have err := intervalIntegral.integral_mono_on hlen (iF.sub iC) (cont.intervalIntegrable 0 len) point
  have middle : len / 2 ∈ Icc (0 : ℝ) len := ⟨by linarith, by linarith⟩
  rw [intervalIntegral.integral_sub iF iC, intF, intC, intervalIntegral.integral_const_mul,
    integral_abs_sub middle] at err
  have lenSq := pow_le_pow_left₀ hlen short 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at lenSq
  have chord := dot_le z (rowVector c a)
  change rowDot z (rowVector c a) ≤ _ at chord
  rcases (euclid_nonneg z).eq_or_lt with zero | pos
  · rw [← zero]
    simpa using euclid_nonneg (rowVector c a)
  · by_contra! bad
    change lam * euclid z ^ 2 ≤ rowMetric T c mid z z at elliptic
    nlinarith only [elliptic, err, chord, mul_pos (sub_pos.mpr bad) pos,
      mul_le_mul_of_nonneg_left lenSq (mul_nonneg hL pos.le)]

/-- Subtracting the scalar midpoint of the ellipticity interval along a short
connector gives a global displacement comparison at low contrast. -/
theorem centered_connector_displacement {z q : Coord} {lam Λ len M : ℝ}
    (hlam : 0 ≤ lam) (hΛ : lam ≤ Λ) (length : len ≤ Real.sqrt 2 * euclid z)
    (centered : euclid (((Λ + lam) / 2) • z - q) ≤ (Λ - lam) / 2 * len)
    (bound : euclid q ≤ M) :
    ((Λ + lam - Real.sqrt 2 * (Λ - lam)) / 2) * euclid z ≤ M := by
  have tri := euclid_add (((Λ + lam) / 2) • z - q) q
  rw [sub_add_cancel, euclid_smul, abs_of_nonneg (by linarith : 0 ≤ (Λ + lam) / 2)] at tri
  have lost := mul_le_mul_of_nonneg_left length (show 0 ≤ (Λ - lam) / 2 by linarith)
  nlinarith only [tri, centered, lost, bound]

/-- Freezing the metric at the arclength midpoint gives the quadratic comparison
once the integrated Lipschitz error and connector length are supplied. -/
theorem midpoint_connector_displacement {z q frozen : Coord} {lam L len M : ℝ}
    (hL : 0 ≤ L) (hlen : 0 ≤ len) (length : len ≤ Real.sqrt 2 * euclid z)
    (elliptic : lam * euclid z ≤ euclid frozen)
    (error : euclid (frozen - q) ≤ L * len ^ 2 / 4) (bound : euclid q ≤ M) :
    lam * euclid z - L * euclid z ^ 2 / 2 ≤ M := by
  have tri := euclid_add (frozen - q) q
  rw [sub_add_cancel] at tri
  have lenSq := pow_le_pow_left₀ hlen length 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at lenSq
  nlinarith only [elliptic, tri, error, bound, mul_le_mul_of_nonneg_left lenSq hL]

/-- The small-residual branch. Continuity from a common start excludes every point
on the descending side of the midpoint comparison quadratic. -/
theorem small_residual_displacement {h lam L M : ℝ} {gap : ℝ → ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (cg : ContinuousOn gap (Icc 0 h)) (start : gap 0 = 0)
    (nonneg : ∀ t ∈ Icc 0 h, 0 ≤ gap t)
    (midpoint : ∀ t ∈ Icc 0 h, lam * gap t - L * gap t ^ 2 / 2 ≤ M)
    (small : M < lam ^ 2 / (2 * L)) :
    ∀ t ∈ Icc 0 h, gap t ≤ 2 * M / lam := by
  intro t ht
  have below : gap t < lam / L := by
    by_contra! crossed
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 h := Icc_subset_Icc le_rfl ht.2
    have inside : lam / L ∈ Icc (gap 0) (gap t) := ⟨by rw [start]; exact div_nonneg hlam.le hL.le, crossed⟩
    obtain ⟨u, hu, hit⟩ := intermediate_value_Icc ht.1 (cg.mono hsub) inside
    have bad := midpoint u (hsub hu)
    rw [hit] at bad
    have peak : lam * (lam / L) - L * (lam / L) ^ 2 / 2 = lam ^ 2 / (2 * L) := by
      field_simp
      ring
    exact (not_lt_of_ge (peak ▸ bad)) small
  apply (le_div_iff₀ hlam).2
  have scale := (lt_div_iff₀ hL).1 below
  nlinarith only [midpoint t ht, mul_nonneg (nonneg t ht) (sub_nonneg.mpr scale.le)]

/-- The equality case of the first-exit threshold belongs to the large-energy
branch, which gives a polynomial length-growth coefficient for every slope
error bounded in square integral by the width. -/
theorem displacement_or_large_gap {h lam Λ L E u slopeSq lengthGap : ℝ} {gap : ℝ → ℝ}
    (hh : 0 < h) (hlam : 0 < lam) (hΛ : 0 < Λ) (hL : 0 < L) (hu : 0 < u) (hE : 0 ≤ E)
    (cg : ContinuousOn gap (Icc 0 h)) (start : gap 0 = 0)
    (nonneg : ∀ t ∈ Icc 0 h, 0 ≤ gap t)
    (midpoint : ∀ t ∈ Icc 0 h, lam * gap t - L * gap t ^ 2 / 2 ≤ Real.sqrt (Λ * h * E))
    (slopeBound : slopeSq ≤ h) (energyGap : E ≤ 2 * u * lengthGap) :
    ((Real.sqrt (Λ * h * E) < lam ^ 2 / (2 * L)) ∧
        ∀ t ∈ Icc 0 h, gap t ≤ 2 * Real.sqrt (Λ * h * E) / lam) ∨
      (lam ^ 4 / (4 * L ^ 2 * Λ * h) ≤ E ∧
        lam ^ 4 / (8 * u * Λ * L ^ 2 * h ^ 2) * slopeSq ≤ lengthGap) := by
  by_cases small : Real.sqrt (Λ * h * E) < lam ^ 2 / (2 * L)
  · exact Or.inl ⟨small, small_residual_displacement hlam hL cg start nonneg midpoint small⟩
  · have squared := pow_le_pow_left₀ (by positivity : 0 ≤ lam ^ 2 / (2 * L)) (le_of_not_gt small) 2
    rw [Real.sq_sqrt (by positivity), div_pow, div_le_iff₀ (by positivity)] at squared
    have lower : lam ^ 4 / (4 * L ^ 2 * Λ * h) ≤ E := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [squared]
    refine Or.inr ⟨lower, ?_⟩
    calc
      lam ^ 4 / (8 * u * Λ * L ^ 2 * h ^ 2) * slopeSq ≤
          lam ^ 4 / (8 * u * Λ * L ^ 2 * h ^ 2) * h := by gcongr
      _ = (lam ^ 4 / (4 * L ^ 2 * Λ * h)) / (2 * u) := by field_simp; ring
      _ ≤ lengthGap := (div_le_iff₀ (by positivity)).2 (by linarith only [lower, energyGap])

/-- The change-of-clock slope estimate and a uniform bound on physical
displacement give the first entry in the growth coefficient. -/
theorem growth_of_uniform_displacement {h H Λ E u b₀ b₁ c slopeSq lengthGap : ℝ}
    {gap : ℝ → ℝ} (hh : 0 ≤ h) (hH : h ≤ H) (hΛ : 0 ≤ Λ) (hE : 0 ≤ E) (hu : 0 < u)
    (hb₀ : 0 < b₀) (hb₁ : 0 ≤ b₁) (hc : 0 ≤ c) (hs : 0 ≤ slopeSq)
    (disp : ∀ t ∈ Icc 0 h, gap t ≤ c * Real.sqrt (Λ * h * E))
    (slopeTransfer : ∀ R : ℝ, (∀ t ∈ Icc 0 h, gap t ≤ R) →
      Real.sqrt slopeSq ≤ b₀ * Real.sqrt E + b₁ * Real.sqrt h * R)
    (energyGap : E ≤ 2 * u * lengthGap) :
    (1 / (2 * u * (b₀ + b₁ * c * H * Real.sqrt Λ) ^ 2)) * slopeSq ≤ lengthGap := by
  have hH₀ := hh.trans hH
  let B := b₀ + b₁ * c * H * Real.sqrt Λ
  have hB : 0 < B := by dsimp [B]; positivity
  have product : Real.sqrt h * Real.sqrt (Λ * h * E) = h * Real.sqrt Λ * Real.sqrt E := by
    rw [Real.sqrt_mul (mul_nonneg hΛ hh), Real.sqrt_mul hΛ]
    calc
      Real.sqrt h * (Real.sqrt Λ * Real.sqrt h * Real.sqrt E) =
          Real.sqrt h ^ 2 * Real.sqrt Λ * Real.sqrt E := by ring
      _ = _ := by rw [Real.sq_sqrt hh]
  have slope : Real.sqrt slopeSq ≤ B * Real.sqrt E := by
    calc
      _ ≤ b₀ * Real.sqrt E + b₁ * Real.sqrt h * (c * Real.sqrt (Λ * h * E)) :=
        slopeTransfer _ disp
      _ = (b₀ + b₁ * c * h * Real.sqrt Λ) * Real.sqrt E := by
        linear_combination b₁ * c * product
      _ ≤ B * Real.sqrt E := by dsimp [B]; gcongr
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) slope 2
  rw [Real.sq_sqrt hs, mul_pow, Real.sq_sqrt hE] at sq
  change (1 / (2 * u * B ^ 2)) * slopeSq ≤ lengthGap
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith only [sq, mul_le_mul_of_nonneg_left energyGap (sq_nonneg B)]

/-- The closed-lens coefficient on a positive-width ordered interval. The midpoint
connector inequality, the change-of-clock slope transfer, and the energy/length
comparison are the three geometric and variational interfaces. Uniform constants
use any upper window width `H`. -/
theorem polynomial_growth_of_transfer {h H lam Λ L E u b₀ b₁ slopeSq lengthGap : ℝ}
    {gap : ℝ → ℝ} (hh : 0 < h) (hH : h ≤ H) (hlam : 0 < lam) (hΛ : 0 < Λ)
    (hL : 0 < L) (hE : 0 ≤ E) (hu : 0 < u) (hb₀ : 0 < b₀) (hb₁ : 0 ≤ b₁)
    (cg : ContinuousOn gap (Icc 0 h)) (start : gap 0 = 0)
    (nonneg : ∀ t ∈ Icc 0 h, 0 ≤ gap t)
    (midpoint : ∀ t ∈ Icc 0 h, lam * gap t - L * gap t ^ 2 / 2 ≤ Real.sqrt (Λ * h * E))
    (slopeTransfer : ∀ R : ℝ, (∀ t ∈ Icc 0 h, gap t ≤ R) →
      Real.sqrt slopeSq ≤ b₀ * Real.sqrt E + b₁ * Real.sqrt h * R)
    (slopeBound : slopeSq ∈ Icc 0 h) (energyGap : E ≤ 2 * u * lengthGap) :
    min (1 / (2 * u * (b₀ + b₁ * (2 / lam) * H * Real.sqrt Λ) ^ 2))
        (lam ^ 4 / (8 * u * Λ * L ^ 2 * H ^ 2)) * slopeSq ≤ lengthGap := by
  rcases displacement_or_large_gap hh hlam hΛ hL hu hE cg start nonneg midpoint slopeBound.2
    energyGap with ⟨_, small⟩ | ⟨_, large⟩
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) slopeBound.1).trans
    apply growth_of_uniform_displacement hh.le hH hΛ.le hE hu hb₀ hb₁ (by positivity)
      slopeBound.1 _ slopeTransfer energyGap
    intro t ht
    simpa only [div_mul_eq_mul_div] using small t ht
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) slopeBound.1).trans
    apply le_trans _ large
    apply mul_le_mul_of_nonneg_right _ slopeBound.1
    gcongr

/-- At the threshold the quadratic comparison allows a continuous excursion
through its maximum, even when the displacement is zero at both endpoints. -/
theorem threshold_excursion :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ g 2 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ g t ∧ g t - g t ^ 2 / 2 ≤ 1 / 2) ∧ g 1 > 1 := by
  refine ⟨fun t => 2 * t * (2 - t), by fun_prop, by norm_num, by norm_num, ?_, by norm_num⟩
  intro t ht
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2),
    by nlinarith only [sq_nonneg (2 * t * (2 - t) - 1)]⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.ClosedLens
