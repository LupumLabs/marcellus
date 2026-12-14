import Max.BackwardEuler.PassiveFeedback

/-! # Exact storage for scalar two-state companions

The boundary quadratic supplies a Gram form over the coefficient field. Pulling it back
along the companion input coordinates gives the full one-step slack with unit port energy.
-/

namespace Max.ScalarPassiveTwoStateStorage

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (Contractive IsMetric productForm productForm_apply slack slack_apply)

variable {K : Type*} [Field K]

private def symmetricPair (d b e : K) : BilinForm K (K × K) :=
  let x := LinearMap.fst K K K
  let y := LinearMap.snd K K K
  d • BilinForm.linMulLin x x + b • (BilinForm.linMulLin x y + BilinForm.linMulLin y x) +
    e • BilinForm.linMulLin y y

private theorem symmetricPair_apply (d b e : K) (x y : K × K) :
    symmetricPair d b e x y =
      d * (x.1 * y.1) + b * (x.1 * y.2 + x.2 * y.1) + e * (x.2 * y.2) := rfl

private theorem symmetricPair_symm (d b e : K) : (symmetricPair d b e).IsSymm :=
  ⟨fun x y => by simp only [symmetricPair_apply]; ring⟩

private theorem symmetricPair_scaled (d b e x y : K) :
    d * symmetricPair d b e (x, y) (x, y) =
      (d * x + b * y) ^ 2 + (d * e - b ^ 2) * y ^ 2 := by
  rw [symmetricPair_apply]
  ring

private theorem symmetricPair_psd [LinearOrder K] [IsStrictOrderedRing K]
    {d b e : K} (hd : 0 ≤ d) (he : 0 ≤ e) (hdet : 0 ≤ d * e - b ^ 2) :
    (symmetricPair d b e).IsPosSemidef := by
  refine ⟨symmetricPair_symm _ _ _, ⟨?_⟩⟩
  rintro ⟨x, y⟩
  rcases hd.eq_or_lt with hz | hd
  · have hb : b ^ 2 ≤ 0 := by simpa [← hz] using hdet
    have hb0 : b = 0 := by
      by_contra hne
      exact (sq_pos_of_ne_zero hne).not_ge hb
    simpa [symmetricPair_apply, ← hz, hb0] using mul_nonneg he (mul_self_nonneg y)
  · apply nonneg_of_mul_nonneg_right (a := d) _ hd
    rw [symmetricPair_scaled]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))

def intervalQuadratic (a b e c : K) : K := a * c ^ 2 + b * c + e

def kappa [LinearOrder K] (a e : K) : K := max 0 ((e - a) / 2)

theorem kappa_nonneg [LinearOrder K] (a e : K) : 0 ≤ kappa a e := le_max_left _ _

/-- The matrix has diagonal `a + k`, `e - k` and off-diagonal `b / 2`. -/
def intervalGram (a b e k : K) : BilinForm K (K × K) := symmetricPair (a + k) (b / 2) (e - k)

theorem interval_identity [CharZero K] (a b e k c : K) :
    intervalQuadratic a b e c = intervalGram a b e k (c, 1) (c, 1) + k * (1 - c ^ 2) := by
  simp only [intervalQuadratic, intervalGram, symmetricPair_apply]
  ring

theorem intervalGram_psd [LinearOrder K] [IsStrictOrderedRing K] {a b e : K}
    (hW : ∀ c, -1 ≤ c → c ≤ 1 → 0 ≤ intervalQuadratic a b e c) :
    (intervalGram a b e (kappa a e)).IsPosSemidef := by
  have hminus : 0 ≤ a - b + e := by
    simpa [intervalQuadratic, sub_eq_add_neg] using hW (-1) le_rfl (by norm_num)
  have hplus : 0 ≤ a + b + e := by simpa [intervalQuadratic] using hW 1 (by norm_num) le_rfl
  by_cases hle : a ≤ e
  · have hk : 0 ≤ (e - a) / 2 := div_nonneg (sub_nonneg.mpr hle) (by norm_num)
    rw [intervalGram, kappa, max_eq_right hk]
    refine symmetricPair_psd (by linarith) (by linarith) ?_
    nlinarith only [mul_nonneg hminus hplus]
  · have hea : e < a := lt_of_not_ge hle
    have he : 0 ≤ e := by simpa [intervalQuadratic] using hW 0 (by norm_num) (by norm_num)
    have ha : 0 < a := he.trans_lt hea
    have h2a : 0 < 2 * a := by positivity
    have hlo : -1 ≤ -b / (2 * a) := (le_div_iff₀ h2a).mpr (by linarith)
    have hhi : -b / (2 * a) ≤ 1 := (div_le_iff₀ h2a).mpr (by linarith)
    have hvertex : 4 * a * intervalQuadratic a b e (-b / (2 * a)) = 4 * a * e - b ^ 2 := by
      unfold intervalQuadratic
      field_simp [ha.ne']
      ring
    have hscaled := mul_nonneg (show 0 ≤ 4 * a by positivity) (hW _ hlo hhi)
    rw [hvertex] at hscaled
    have hk : (e - a) / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hea.le) (by norm_num)
    rw [intervalGram, kappa, max_eq_left hk, add_zero, sub_zero]
    exact symmetricPair_psd ha.le he (by nlinarith only [hscaled])

/-- The Gram in the basis `(1, z, z²)`, obtained from the average and difference of the end
coordinates. -/
def trigonometricGram (a b e k : K) : BilinForm K (K × (K × K)) :=
  let z₀ := LinearMap.fst K K (K × K)
  let tail := LinearMap.snd K K (K × K)
  let z₁ := (LinearMap.fst K K K).comp tail
  let z₂ := (LinearMap.snd K K K).comp tail
  let average := (1 / 2 : K) • (z₀ + z₂)
  let difference := (1 / 2 : K) • (z₀ - z₂)
  (intervalGram a b e k).compl₁₂ (average.prod z₁) (average.prod z₁) +
    k • BilinForm.linMulLin difference difference

theorem trigonometricGram_congruence (a b e k : K) (z w : K × (K × K)) :
    trigonometricGram a b e k z w =
      intervalGram a b e k ((1 / 2) * (z.1 + z.2.2), z.2.1)
        ((1 / 2) * (w.1 + w.2.2), w.2.1) +
      k * (((1 / 2) * (z.1 - z.2.2)) * ((1 / 2) * (w.1 - w.2.2))) := rfl

theorem trigonometricGram_apply [CharZero K] (a b e k : K) (z w : K × (K × K)) :
    trigonometricGram a b e k z w =
      (a + 2 * k) / 4 * (z.1 * w.1 + z.2.2 * w.2.2) +
      b / 4 * (z.1 * w.2.1 + z.2.1 * w.1 + z.2.1 * w.2.2 + z.2.2 * w.2.1) +
      a / 4 * (z.1 * w.2.2 + z.2.2 * w.1) + (e - k) * (z.2.1 * w.2.1) := by
  simp only [trigonometricGram_congruence, intervalGram, symmetricPair_apply]
  ring

theorem trigonometricGram_psd [LinearOrder K] [IsStrictOrderedRing K] {a b e : K}
    (hW : ∀ c, -1 ≤ c → c ≤ 1 → 0 ≤ intervalQuadratic a b e c) :
    (trigonometricGram a b e (kappa a e)).IsPosSemidef := by
  have hH := intervalGram_psd hW
  refine ⟨⟨fun z w => ?_⟩, ⟨fun z => ?_⟩⟩
  · rw [trigonometricGram_congruence, trigonometricGram_congruence, hH.eq, mul_comm
      ((1 / 2) * (z.1 - z.2.2))]
  · rw [trigonometricGram_congruence]
    exact add_nonneg (hH.nonneg _) (mul_nonneg (kappa_nonneg _ _) (mul_self_nonneg _))

/-- The numerator coefficients and the nonconstant coefficients of the normalized denominator. -/
structure Coefficients (K : Type*) where
  p₀ : K
  p₁ : K
  p₂ : K
  q₁ : K
  q₂ : K

namespace Coefficients

variable (f : Coefficients K)

def numerator (z : K) : K := f.p₀ + f.p₁ * z + f.p₂ * z ^ 2
def denominator (z : K) : K := 1 + f.q₁ * z + f.q₂ * z ^ 2

def boundaryA : K := 4 * (f.q₂ - f.p₀ * f.p₂)
def boundaryB : K := 2 * (f.q₁ * (1 + f.q₂) - f.p₁ * (f.p₀ + f.p₂))
def boundaryE : K := (1 - f.q₂) ^ 2 + f.q₁ ^ 2 - (f.p₀ - f.p₂) ^ 2 - f.p₁ ^ 2

def boundaryGap (c : K) : K := intervalQuadratic f.boundaryA f.boundaryB f.boundaryE c

def boundaryKappa [LinearOrder K] : K := kappa f.boundaryA f.boundaryE

/-- Squared norm of the value at the pair `(c, s)` representing `c + i s`. -/
def polynomialNormSq (r₀ r₁ r₂ c s : K) : K :=
  (r₀ + r₁ * c + r₂ * (c ^ 2 - s ^ 2)) ^ 2 + (r₁ * s + 2 * r₂ * c * s) ^ 2

private theorem polynomialNormSq_unit (r₀ r₁ r₂ c s : K) (hunit : c ^ 2 + s ^ 2 = 1) :
    polynomialNormSq r₀ r₁ r₂ c s =
      4 * r₀ * r₂ * c ^ 2 + 2 * r₁ * (r₀ + r₂) * c + (r₀ - r₂) ^ 2 + r₁ ^ 2 := by
  calc
    _ = r₀ ^ 2 + r₁ ^ 2 * (c ^ 2 + s ^ 2) + r₂ ^ 2 * (c ^ 2 + s ^ 2) ^ 2 +
        2 * r₀ * r₁ * c + 2 * r₀ * r₂ * (2 * c ^ 2 - (c ^ 2 + s ^ 2)) +
        2 * r₁ * r₂ * c * (c ^ 2 + s ^ 2) := by unfold polynomialNormSq; ring
    _ = _ := by rw [hunit]; ring

theorem boundaryGap_on_unit_circle (c s : K) (hunit : c ^ 2 + s ^ 2 = 1) :
    f.boundaryGap c = polynomialNormSq 1 f.q₁ f.q₂ c s - polynomialNormSq f.p₀ f.p₁ f.p₂ c s := by
  rw [polynomialNormSq_unit _ _ _ _ _ hunit, polynomialNormSq_unit _ _ _ _ _ hunit]
  unfold boundaryGap intervalQuadratic boundaryA boundaryB boundaryE
  ring

/-- The raw wave is `(u, x, y)`, ordered with the exterior port first. -/
def companion : K × (K × K) →ₗ[K] K × (K × K) :=
  let u := LinearMap.fst K K (K × K)
  let state := LinearMap.snd K K (K × K)
  let x := (LinearMap.fst K K K).comp state
  let y := (LinearMap.snd K K K).comp state
  let next := u - f.q₁ • x - f.q₂ • y
  let output := f.p₀ • u + (f.p₁ - f.p₀ * f.q₁) • x + (f.p₂ - f.p₀ * f.q₂) • y
  output.prod (next.prod x)

@[simp] theorem companion_apply (u x y : K) :
    f.companion (u, x, y) = (f.p₀ * u + (f.p₁ - f.p₀ * f.q₁) * x + (f.p₂ - f.p₀ * f.q₂) * y,
      u - f.q₁ * x - f.q₂ * y, x) := rfl

def sampleState (z : K) : K × K := ((f.denominator z)⁻¹, z * (f.denominator z)⁻¹)

theorem companion_sample (z : K) (hd : f.denominator z ≠ 0) :
    f.companion (1, z • f.sampleState z) = (f.numerator z / f.denominator z, f.sampleState z) := by
  have hden : f.denominator z = 1 + f.q₁ * z + f.q₂ * z ^ 2 := rfl
  simp only [sampleState, Prod.smul_mk, smul_eq_mul, companion_apply, numerator]
  apply Prod.ext
  · field_simp [hd]
    rw [hden]
    ring
  · apply Prod.ext
    · field_simp [hd]
      rw [hden]
      ring
    · rfl

def storageFirst (k : K) : K := 1 - f.p₀ ^ 2 - (f.boundaryA + 2 * k) / 4
def storageCross : K := f.q₁ - f.p₀ * f.p₁ - f.boundaryB / 4
def storageSecond (k : K) : K := (f.boundaryA + 2 * k) / 4 - f.q₂ ^ 2 + f.p₂ ^ 2

def storageDeterminant (k : K) : K := f.storageFirst k * f.storageSecond k - f.storageCross ^ 2

def storage (k : K) : BilinForm K (K × K) :=
  symmetricPair (f.storageFirst k) f.storageCross (f.storageSecond k)

/-- Inverse of the change from Gram coordinates to the raw state and input. -/
def gramCoordinates : K × (K × K) →ₗ[K] K × (K × K) :=
  let state := LinearMap.snd K K (K × K)
  let next := (LinearMap.fst K K K).comp (state.comp f.companion)
  next.prod state

@[simp] theorem gramCoordinates_apply (u x y : K) :
    f.gramCoordinates (u, x, y) = (u - f.q₁ * x - f.q₂ * y, x, y) := rfl

theorem gramCoordinates_inverse (z₀ z₁ z₂ : K) :
    f.gramCoordinates (z₀ + f.q₁ * z₁ + f.q₂ * z₂, z₁, z₂) = (z₀, z₁, z₂) := by
  rw [gramCoordinates_apply]
  exact Prod.ext (by ring) rfl

/-- The full bilinear slack is the Gram congruence for any choice of `k`. -/
theorem slack_identity [CharZero K] (k : K) :
    slack (productForm (LinearMap.mul K K) (f.storage k)) f.companion =
      (trigonometricGram f.boundaryA f.boundaryB f.boundaryE k).compl₁₂
        f.gramCoordinates f.gramCoordinates := by
  apply LinearMap.ext
  rintro ⟨u, x, y⟩
  apply LinearMap.ext
  rintro ⟨v, w, z⟩
  simp only [slack_apply, productForm_apply, companion_apply, LinearMap.mul_apply',
    LinearMap.compl₁₂_apply, gramCoordinates_apply, trigonometricGram_apply, storage,
    symmetricPair_apply, storageFirst, storageCross, storageSecond, boundaryA, boundaryB, boundaryE]
  ring

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem slack_psd (hW : ∀ c, -1 ≤ c → c ≤ 1 → 0 ≤ f.boundaryGap c) :
    (slack (productForm (LinearMap.mul K K) (f.storage f.boundaryKappa)) f.companion).IsPosSemidef := by
  rw [f.slack_identity]
  have hG := trigonometricGram_psd (a := f.boundaryA) (b := f.boundaryB) (e := f.boundaryE) hW
  exact ⟨⟨fun v w => hG.eq (f.gramCoordinates v) (f.gramCoordinates w)⟩,
    ⟨fun v => hG.nonneg (f.gramCoordinates v)⟩⟩

theorem contractive (hW : ∀ c, -1 ≤ c → c ≤ 1 → 0 ≤ f.boundaryGap c) :
    Contractive (LinearMap.mul K K) (f.storage f.boundaryKappa) f.companion :=
  fun v => sub_nonneg.mp ((f.slack_psd hW).nonneg v)

/-- Positive storage is admitted by checking both leading principal minors. -/
theorem storage_metric_of_minors {k : K} (hfirst : 0 < f.storageFirst k)
    (hdet : 0 < f.storageDeterminant k) : IsMetric (f.storage k) := by
  refine ⟨symmetricPair_symm _ _ _, ?_⟩
  rintro ⟨x, y⟩ hxy
  apply pos_of_mul_pos_right (a := f.storageFirst k) _ hfirst.le
  rw [storage, symmetricPair_scaled, ← storageDeterminant]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hx => hxy (by simp [hx, hy])
    simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero hfirst.ne' hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hy))

theorem passive_of_minors (hW : ∀ c, -1 ≤ c → c ≤ 1 → 0 ≤ f.boundaryGap c)
    (hfirst : 0 < f.storageFirst f.boundaryKappa) (hdet : 0 < f.storageDeterminant f.boundaryKappa) :
    IsMetric (f.storage f.boundaryKappa) ∧
      Contractive (LinearMap.mul K K) (f.storage f.boundaryKappa) f.companion :=
  ⟨f.storage_metric_of_minors hfirst hdet, f.contractive hW⟩

end Ordered

end Coefficients

theorem endpoint_kappa_control :
    kappa (0 : ℚ) 1 = 1 / 2 ∧
      (intervalGram 0 1 1 (kappa (0 : ℚ) 1)).IsPosSemidef ∧
      intervalGram 0 1 1 (kappa (0 : ℚ) 1) (-1, 1) (-1, 1) = 0 := by
  have hk : kappa (0 : ℚ) 1 = 1 / 2 := by norm_num [kappa]
  refine ⟨hk, intervalGram_psd ?_, ?_⟩
  · intro c hc _
    simp only [intervalQuadratic, zero_mul, zero_add, one_mul]
    linarith
  · norm_num [hk, intervalGram, symmetricPair_apply]

/-- The transfer `3 z / (4 + z²)` has zero boundary gap at `c = 0`. -/
def tightControl : Coefficients ℚ := ⟨0, 3 / 4, 0, 0, 1 / 4⟩

theorem tight_rational_control :
    IsMetric (tightControl.storage tightControl.boundaryKappa) ∧
      Contractive (LinearMap.mul ℚ ℚ) (tightControl.storage tightControl.boundaryKappa)
        tightControl.companion ∧
      slack (productForm (LinearMap.mul ℚ ℚ) (tightControl.storage tightControl.boundaryKappa))
        tightControl.companion (1, 0, -4 / 3) (1, 0, -4 / 3) = 0 := by
  have hW (c : ℚ) : 0 ≤ tightControl.boundaryGap c := by
    have hgap : tightControl.boundaryGap c = c ^ 2 := by
      norm_num [tightControl, Coefficients.boundaryGap, Coefficients.boundaryA, Coefficients.boundaryB,
        Coefficients.boundaryE, intervalQuadratic]
    rw [hgap]
    exact sq_nonneg c
  have hk : tightControl.boundaryKappa = 0 := by
    norm_num [tightControl, Coefficients.boundaryKappa, Coefficients.boundaryA,
      Coefficients.boundaryE, kappa]
  obtain ⟨hP, hS⟩ := tightControl.passive_of_minors (fun c _ _ => hW c)
    (by rw [hk]; norm_num [tightControl, Coefficients.storageFirst, Coefficients.boundaryA])
    (by rw [hk]; norm_num [tightControl, Coefficients.storageDeterminant, Coefficients.storageFirst,
      Coefficients.storageCross, Coefficients.storageSecond, Coefficients.boundaryA,
      Coefficients.boundaryB])
  refine ⟨hP, hS, ?_⟩
  rw [tightControl.slack_identity, LinearMap.compl₁₂_apply, hk, Coefficients.gramCoordinates_apply,
    trigonometricGram_apply]
  norm_num [tightControl, Coefficients.boundaryA, Coefficients.boundaryB, Coefficients.boundaryE]

end Max.ScalarPassiveTwoStateStorage
