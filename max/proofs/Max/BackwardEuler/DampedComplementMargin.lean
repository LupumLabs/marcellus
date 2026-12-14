import Max.BackwardEuler.PassiveFeedback
import Mathlib.Tactic.Linarith

/-! A lower singular margin for a damped operator with an absolute gap in its real part.
All estimates use squared energies over an ordered field. -/

namespace Max.DampedComplementMargin

open LinearMap (BilinForm)
open PassiveFeedback (Preserves productForm productForm_apply)

set_option autoImplicit false

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {M : BilinForm K V} {H D J : V →ₗ[K] V} {L δ b : K}

/-- A positive loss bounded by `L M` also bounds the squared size of its own action. -/
theorem loss_squared_le (hd : BilinForm.IsPosSemidef (M ∘ₗ D))
    (upper : ∀ z, M (D z) z ≤ L * M z z) (hL : 0 ≤ L) (x : V) :
    M (D x) (D x) ≤ L * M (D x) x := by
  have nonneg := hd.isNonneg.nonneg x
  change 0 ≤ M (D x) x at nonneg
  have cs := WorkCurlBudget.pairing_sq_le_energy hd x (D x)
  change M (D x) (D x) ^ 2 ≤ M (D x) x * M (D (D x)) (D x) at cs
  by_contra! h
  have pos := (mul_nonneg hL nonneg).trans_lt h
  have bound := cs.trans (mul_le_mul_of_nonneg_left (upper (D x)) nonneg)
  nlinarith only [bound, mul_lt_mul_of_pos_right h pos]

/-- If `b² + Lb ≤ δ²`, the operator `H + JD` has squared margin `b²` in the metric `M`.
Here `J` acts isometrically and the real part satisfies `M (H x) (J x) = 0`. -/
theorem margin (hm : M.IsPosSemidef) (hd : BilinForm.IsPosSemidef (M ∘ₗ D))
    (iso : Preserves M J) (orth : ∀ z, M (H z) (J z) = 0)
    (upper : ∀ z, M (D z) z ≤ L * M z z) (gap : ∀ z, δ ^ 2 * M z z ≤ M (H z) (H z))
    (hL : 0 ≤ L) (hb : 0 < b) (cert : b ^ 2 + L * b ≤ δ ^ 2) (x : V) :
    b ^ 2 * M x x ≤ M (H x + J (D x)) (H x + J (D x)) := by
  let y := H x + J (D x)
  let v := (2 : K) • D x - L • x
  have dx := loss_squared_le hd upper hL x
  have hv : M v v ≤ L ^ 2 * M x x := by
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hm.isSymm.eq x (D x)]
    linarith only [dx]
  have diff : M (H x) (H x) - M y y ≤ -M y (J v) := by
    simp only [y, v, map_add, map_sub, map_smul, LinearMap.add_apply, smul_eq_mul,
      iso (D x) (D x), iso (D x) x, orth, hm.isSymm.eq (J (D x)) (H x)]
    linarith only [dx]
  change b ^ 2 * M x x ≤ M y y
  by_contra! small
  have xx := hm.isNonneg.nonneg x
  have cs : M y (J v) ^ 2 ≤ (b * L * M x x) ^ 2 := calc
    M y (J v) ^ 2 ≤ M y y * M (J v) (J v) :=
      WorkCurlBudget.pairing_sq_le_energy hm _ _
    _ = M y y * M v v := by rw [iso]
    _ ≤ (b ^ 2 * M x x) * (L ^ 2 * M x x) :=
      mul_le_mul small.le hv (hm.isNonneg.nonneg v) (mul_nonneg (sq_nonneg _) xx)
    _ = (b * L * M x x) ^ 2 := by ring
  have pair := (abs_le_of_sq_le_sq' cs (mul_nonneg (mul_nonneg hb.le hL) xx)).1
  nlinarith only [small, diff, pair, gap x, mul_le_mul_of_nonneg_right cert xx]

/-- Multiplication by the imaginary unit on the real and imaginary components. -/
def rotation : V × V →ₗ[K] V × V := (-(LinearMap.snd K V V)).prod (LinearMap.fst K V V)

/-- The realification of `H + iD` acts on the real and imaginary parts of one vector. -/
def harmonic (H D : V →ₗ[K] V) : V × V →ₗ[K] V × V :=
  H.prodMap H + rotation ∘ₗ D.prodMap D

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem harmonic_apply (H D : V →ₗ[K] V) (x : V × V) :
    harmonic H D x = (H x.1 - D x.2, H x.2 + D x.1) := by
  simp [harmonic, rotation, sub_eq_add_neg]

/-- The real and imaginary parts share the given symmetric real and loss forms. -/
theorem realified_margin (hm : M.IsPosSemidef) (hh : BilinForm.IsSymm (M ∘ₗ H))
    (hd : BilinForm.IsPosSemidef (M ∘ₗ D)) (upper : ∀ z, M (D z) z ≤ L * M z z)
    (gap : ∀ z, δ ^ 2 * M z z ≤ M (H z) (H z))
    (hL : 0 ≤ L) (hb : 0 < b) (cert : b ^ 2 + L * b ≤ δ ^ 2) (x : V × V) :
    b ^ 2 * productForm M M x x ≤ productForm M M (harmonic H D x) (harmonic H D x) := by
  apply margin (H := H.prodMap H) (D := D.prodMap D) (J := rotation) (L := L) (δ := δ)
    _ _ _ _ _ _ hL hb cert x
  · exact ⟨⟨fun u w => congrArg₂ (· + ·) (hm.isSymm.eq u.1 w.1) (hm.isSymm.eq u.2 w.2)⟩,
      ⟨fun u => add_nonneg (hm.isNonneg.nonneg u.1) (hm.isNonneg.nonneg u.2)⟩⟩
  · exact ⟨⟨fun u w => congrArg₂ (· + ·) (hd.isSymm.eq u.1 w.1) (hd.isSymm.eq u.2 w.2)⟩,
      ⟨fun u => add_nonneg (hd.isNonneg.nonneg u.1) (hd.isNonneg.nonneg u.2)⟩⟩
  · intro u w
    simp [rotation, add_comm]
  · intro u
    change M (H u.1) (-u.2) + M (H u.2) u.1 = 0
    rw [map_neg, show M (H u.1) u.2 = M (H u.2) u.1 from hh.eq _ _]
    exact neg_add_cancel _
  · intro u
    simpa only [productForm_apply, LinearMap.prodMap_apply, mul_add] using
      add_le_add (upper u.1) (upper u.2)
  · intro u
    simpa only [productForm_apply, LinearMap.prodMap_apply, mul_add] using
      add_le_add (gap u.1) (gap u.2)

namespace Sharp

/-- Euclidean metric on two equal-norm spatial channels. -/
abbrev spatialMass : BilinForm K (K × K) :=
  productForm (LinearMap.mul K K) (LinearMap.mul K K)

/-- In sum and difference coordinates the real part swaps the two channels. -/
def realPart (δ : K) : K × K →ₗ[K] K × K :=
  δ • (LinearMap.snd K K K).prod (LinearMap.fst K K K)

/-- Only the first channel is damped. -/
def loss (L : K) : K × K →ₗ[K] K × K :=
  (L • LinearMap.fst K K K).prod 0

/-- The harmonic operator controls every field and attains its margin on the
positive-energy trial field with complex channel values `(b, -iδ)`. -/
def Attains (δ L b : K) : Prop :=
  let B := productForm (spatialMass (K := K)) spatialMass
  let A := harmonic (realPart δ) (loss L)
  let t : (K × K) × (K × K) := ((b, 0), (0, -δ))
  (∀ z, b ^ 2 * B z z ≤ B (A z) (A z)) ∧ 0 < B t t ∧ B (A t) (A t) = b ^ 2 * B t t

/-- The sharpness control reaches equality at the scalar threshold. -/
theorem sharpness (hb : 0 < b) (hL : 0 ≤ L) (threshold : b ^ 2 + L * b = δ ^ 2) :
    Attains δ L b := by
  unfold Attains
  dsimp only
  constructor
  · apply realified_margin (L := L) (δ := δ) _ _ _ _ _ hL hb threshold.le
    · refine ⟨⟨fun u w => ?_⟩, ⟨fun u => ?_⟩⟩
      · change u.1 * w.1 + u.2 * w.2 = w.1 * u.1 + w.2 * u.2
        ring
      · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · refine ⟨fun u w => ?_⟩
      change δ * u.2 * w.1 + δ * u.1 * w.2 = δ * w.2 * u.1 + δ * w.1 * u.2
      ring
    · refine ⟨⟨fun u w => ?_⟩, ⟨fun u => ?_⟩⟩
      · change L * u.1 * w.1 + 0 * w.2 = L * w.1 * u.1 + 0 * u.2
        ring
      · change 0 ≤ L * u.1 * u.1 + 0 * u.2
        simpa [mul_assoc] using mul_nonneg hL (mul_self_nonneg u.1)
    · intro u
      change L * u.1 * u.1 + 0 * u.2 ≤ L * (u.1 * u.1 + u.2 * u.2)
      nlinarith only [mul_nonneg hL (mul_self_nonneg u.2)]
    · intro u
      change δ ^ 2 * (u.1 * u.1 + u.2 * u.2) ≤ δ * u.2 * (δ * u.2) + δ * u.1 * (δ * u.1)
      exact le_of_eq (by ring)
  · let t : (K × K) × (K × K) := ((b, 0), (0, -δ))
    have response : harmonic (realPart δ) (loss L) t = ((0, δ * b), (-(b ^ 2), 0)) := by
      rw [harmonic_apply]
      ext <;> simp [t, realPart, loss]
      linarith only [threshold]
    change 0 < productForm spatialMass spatialMass t t ∧
      productForm spatialMass spatialMass _ _ = b ^ 2 * productForm spatialMass spatialMass t t
    rw [response]
    change 0 < (b * b + 0 * 0) + (0 * 0 + -δ * -δ) ∧
      (0 * 0 + δ * b * (δ * b)) + (-(b ^ 2) * -(b ^ 2) + 0 * 0) =
        b ^ 2 * ((b * b + 0 * 0) + (0 * 0 + -δ * -δ))
    exact ⟨by nlinarith only [mul_self_pos.mpr hb.ne', sq_nonneg δ], by ring⟩

/-- With fixed real gap one, every rational margin in `(0, 1]` is attained. -/
theorem rational_family {b : ℚ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    Attains 1 ((1 - b ^ 2) / b) b := by
  apply sharpness hb
  · apply div_nonneg _ hb.le
    nlinarith only [mul_le_mul hb₁ hb₁ hb.le zero_le_one]
  · rw [div_mul_cancel₀ _ hb.ne', one_pow]
    ring

end Sharp

/-- info: 'Max.DampedComplementMargin.loss_squared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loss_squared_le

/-- info: 'Max.DampedComplementMargin.margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms margin

/-- info: 'Max.DampedComplementMargin.realified_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realified_margin

/-- info: 'Max.DampedComplementMargin.Sharp.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sharp.sharpness

/-- info: 'Max.DampedComplementMargin.Sharp.rational_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sharp.rational_family

end Max.DampedComplementMargin
