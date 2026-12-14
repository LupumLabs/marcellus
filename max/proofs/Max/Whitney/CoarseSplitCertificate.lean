import Max.Frontiers.MixedPairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two-form split certificates for a contrast family

Coordinates are `n → K` over an ordered field. The contrast family is
`A + s • B` with `0 ≤ s`. The report writes `A₁ + (κ - 1) B` for `κ ≥ 1`;
the convention `A₁ + κ B` is `s = κ`. Patch and coarse spaces are submodules,
and a split is a family of matrix lifts.

A slack identity `C • A - Σ Lᵢᵀ A Lᵢ = Fᵀ diag(w) F` with `w ≥ 0` is the replayed
artifact. It implies the form inequality through `weightedGram_nonnegative`.
-/

namespace Max.CoarseSplit

open Matrix Max.MixedPairing
open scoped BigOperators

set_option autoImplicit false

section Algebra

variable {K : Type*} [Field K]
variable {n : Type*} [Fintype n]

theorem energy_add_matrix (a b : Matrix n n K) (v : n → K) :
    energy (a + b) v = energy a v + energy b v := by
  simp only [energy, mixed, add_mulVec, dotProduct_add]

theorem energy_sub_matrix (a b : Matrix n n K) (v : n → K) :
    energy (a - b) v = energy a v - energy b v := by
  simp only [energy, mixed, sub_mulVec, dotProduct_sub]

theorem energy_smul_matrix (s : K) (a : Matrix n n K) (v : n → K) :
    energy (s • a) v = s * energy a v := by
  simp only [energy, mixed, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem energy_family (A B : Matrix n n K) (s : K) (v : n → K) :
    energy (A + s • B) v = energy A v + s * energy B v := by
  rw [energy_add_matrix, energy_smul_matrix]

theorem energy_smul_vector (a : Matrix n n K) (t : K) (v : n → K) :
    energy a (t • v) = energy a v * (t * t) := by
  simp only [energy, mixed, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem mixed_comm_of_isSymm {a : Matrix n n K} (symmetric : a.IsSymm) (u w : n → K) :
    mixed a w u = mixed a u w := by
  rw [mixed_transpose a w u, symmetric.eq, dotProduct_comm]
  rfl

/-- The sum and difference identity, which needs no symmetry. -/
theorem energy_add_add_energy_sub (a : Matrix n n K) (u w : n → K) :
    energy a (u + w) + energy a (u - w) = 2 * energy a u + 2 * energy a w := by
  simp only [energy, mixed, mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct]
  ring

/-- The scaled quadratic in a symmetric form. -/
theorem energy_smul_add {a : Matrix n n K} (symmetric : a.IsSymm) (t : K) (u w : n → K) :
    energy a (t • u + w) = energy a u * (t * t) + 2 * mixed a u w * t + energy a w := by
  rw [energy_add_of_isSymm a symmetric, energy_smul_vector]
  simp only [mixed, smul_dotProduct, smul_eq_mul]
  ring

/-- A zero-action direction of a symmetric form does not change its energy. -/
theorem energy_add_of_mulVec_eq_zero {a : Matrix n n K} (symmetric : a.IsSymm)
    {u : n → K} (zero : a *ᵥ u = 0) (w : n → K) : energy a (u + w) = energy a w := by
  have cross : mixed a u w = 0 := by
    rw [mixed_transpose, symmetric.eq, zero, zero_dotProduct]
  rw [energy_add_of_isSymm a symmetric, cross]
  simp [energy, mixed, zero]

variable {ι : Type*} [Fintype ι]

/-- The lifted form `Σ Lᵢᵀ A Lᵢ`. -/
def liftGram (A : Matrix n n K) (L : ι → Matrix n n K) : Matrix n n K :=
  ∑ i, (L i)ᵀ * A * L i

theorem energy_liftGram (A : Matrix n n K) (L : ι → Matrix n n K) (x : n → K) :
    energy (liftGram A L) x = ∑ i, energy A (L i *ᵥ x) := by
  change mixed (∑ i, (L i)ᵀ * A * L i) x x = _
  rw [mixed_sum]
  exact Finset.sum_congr rfl fun i _ => energy_pullback A (L i) x

theorem liftGram_family (A B : Matrix n n K) (s : K) (L : ι → Matrix n n K) (x : n → K) :
    energy (liftGram (A + s • B) L) x =
      energy (liftGram A L) x + s * energy (liftGram B L) x := by
  simp only [energy_liftGram, energy_family, Finset.sum_add_distrib, Finset.mul_sum]

end Algebra

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Cauchy–Schwarz for a sum of pieces, each with a nonnegative quadratic. -/
theorem sq_sum_le_of_quadratic (α c β : ι → K)
    (h : ∀ i t, 0 ≤ α i * (t * t) + 2 * c i * t + β i) :
    (∑ i, c i) ^ 2 ≤ (∑ i, α i) * ∑ i, β i := by
  have total (t : K) : 0 ≤ (∑ i, α i) * (t * t) + (2 * ∑ i, c i) * t + ∑ i, β i := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i t
    simpa only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this
  have discr := discrim_le_zero total
  unfold discrim at discr
  nlinarith only [discr]

omit [IsStrictOrderedRing K] in
theorem quadratic_of_nonnegative {a : Matrix n n K} (symmetric : a.IsSymm)
    (nonnegative : QuadraticNonnegative a) (u w : n → K) (t : K) :
    0 ≤ energy a u * (t * t) + 2 * mixed a u w * t + energy a w := by
  rw [← energy_smul_add symmetric]
  exact nonnegative _

theorem energy_add_le_two {a : Matrix n n K} (nonnegative : QuadraticNonnegative a)
    (u w : n → K) : energy a (u + w) ≤ 2 * energy a u + 2 * energy a w := by
  have h := energy_add_add_energy_sub a u w
  linarith [nonnegative (u - w)]

/-- The weighted bound `a(u + w) ≤ (1 + q) a(u) + (1 + 1/q) a(w)`. -/
theorem energy_add_le_weighted {a : Matrix n n K} (symmetric : a.IsSymm)
    (nonnegative : QuadraticNonnegative a) {q : K} (hq : 0 < q) (u w : n → K) :
    energy a (u + w) ≤ (1 + q) * energy a u + (1 + q⁻¹) * energy a w := by
  have expand := energy_add_of_isSymm a symmetric u w
  have shifted := quadratic_of_nonnegative symmetric nonnegative u w (-q)
  have hInv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have hw := nonnegative w
  have cross : 2 * mixed a u w ≤ q * energy a u + q⁻¹ * energy a w := by
    have hqi : 0 < q⁻¹ := inv_pos.mpr hq
    have : 0 ≤ q⁻¹ * (energy a u * (-q * -q) + 2 * mixed a u w * -q + energy a w) :=
      mul_nonneg hqi.le shifted
    have eq : q⁻¹ * (energy a u * (-q * -q) + 2 * mixed a u w * -q + energy a w) =
        q * energy a u - 2 * mixed a u w + q⁻¹ * energy a w := by
      field_simp
      ring
    linarith
  linarith

/-- A replayable slack identity `C • A - Σ Lᵢᵀ A Lᵢ = Fᵀ diag(w) F` with `w ≥ 0`. -/
structure SlackIdentity {r : Type*} [Fintype r] [DecidableEq r] (C : K) (A : Matrix n n K)
    (L : ι → Matrix n n K) (F : Matrix r n K) (w : r → K) : Prop where
  weights_nonneg : ∀ j, 0 ≤ w j
  identity : C • A - liftGram A L = Fᵀ * diagonal w * F

/-- The checker's replay: weight signs and entrywise matrix equality. -/
def slackReplay {r : Type*} [Fintype r] [DecidableEq r] (C : K) (A : Matrix n n K)
    (L : ι → Matrix n n K) (F : Matrix r n K) (w : r → K) : Bool :=
  decide (∀ j, 0 ≤ w j) && decide (C • A - liftGram A L = Fᵀ * diagonal w * F)

omit [IsStrictOrderedRing K] in
theorem slackReplay_iff {r : Type*} [Fintype r] [DecidableEq r] (C : K) (A : Matrix n n K)
    (L : ι → Matrix n n K) (F : Matrix r n K) (w : r → K) :
    slackReplay C A L F w = true ↔ SlackIdentity C A L F w := by
  simp only [slackReplay, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A slack identity implies the lifted form order. This certifies a form
inequality, not a split: landing and `Σ Lᵢ = 1` are premises of `TwoFormLift` and
`IntervalLift`. -/
theorem SlackIdentity.energyLe {r : Type*} [Fintype r] [DecidableEq r] {C : K}
    {A : Matrix n n K} {L : ι → Matrix n n K} {F : Matrix r n K} {w : r → K}
    (h : SlackIdentity C A L F w) : EnergyLe (liftGram A L) (C • A) :=
  (energyLe_iff_slack _ _).2 (weightedGram_nonnegative _ F w h.weights_nonneg h.identity)

/-- A passed replay implies the lifted form order. This certifies a form inequality,
not a split; use `TwoFormLift.of_replays` or `IntervalLift.of_replays` for a split. -/
theorem slackReplay_sound {r : Type*} [Fintype r] [DecidableEq r] {C : K}
    {A : Matrix n n K} {L : ι → Matrix n n K} {F : Matrix r n K} {w : r → K}
    (h : slackReplay C A L F w = true) : EnergyLe (liftGram A L) (C • A) :=
  ((slackReplay_iff C A L F w).1 h).energyLe

omit [IsStrictOrderedRing K] in
/-- Pointwise form of the lifted order. The pieces `Lᵢ x` need not lie in any patch
space or sum to `x`. -/
theorem split_le_of_energyLe {C : K} {A : Matrix n n K} {L : ι → Matrix n n K}
    (h : EnergyLe (liftGram A L) (C • A)) (x : n → K) :
    ∑ i, energy A (L i *ᵥ x) ≤ C * energy A x := by
  simpa only [energy_liftGram, energy_smul_matrix] using h x

/-- U1 data. The lifts sum to the identity, land in their patch spaces, and obey
separate base and penalty bounds. -/
structure TwoFormLift [DecidableEq n] (A B : Matrix n n K) (X : ι → Submodule K (n → K))
    (L : ι → Matrix n n K) (C₀ C_S : K) : Prop where
  sum_eq_one : ∑ i, L i = 1
  lands : ∀ i x, L i *ᵥ x ∈ X i
  base : EnergyLe (liftGram A L) (C₀ • A)
  penalty : EnergyLe (liftGram B L) (C_S • B)

/-- The energy bound in U1 from the two form inequalities alone. It certifies a form
inequality, not a split; `TwoFormLift.stable_split` adds landing and reconstruction. -/
theorem two_form_split_le {A B : Matrix n n K} {L : ι → Matrix n n K} {C₀ C_S s : K}
    (hA : QuadraticNonnegative A) (hB : QuadraticNonnegative B) (hs : 0 ≤ s)
    (base : EnergyLe (liftGram A L) (C₀ • A)) (penalty : EnergyLe (liftGram B L) (C_S • B))
    (x : n → K) :
    ∑ i, energy (A + s • B) (L i *ᵥ x) ≤ max C₀ C_S * energy (A + s • B) x := by
  have hBase := split_le_of_energyLe base x
  have hPen := split_le_of_energyLe penalty x
  simp only [energy_family, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : C₀ * energy A x ≤ max C₀ C_S * energy A x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hA x)
  have h2 : C_S * energy B x ≤ max C₀ C_S * energy B x :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (hB x)
  have h3 := mul_le_mul_of_nonneg_left (hPen.trans h2) hs
  nlinarith only [hBase, h1, h3]

/-- The two-form certificate gives one slack inequality at every nonnegative shift.
It certifies a form inequality, not a split; see `TwoFormLift.stable_split`. -/
theorem two_form_all_shifts {A B : Matrix n n K} {L : ι → Matrix n n K} {C₀ C_S s : K}
    (hA : QuadraticNonnegative A) (hB : QuadraticNonnegative B) (hs : 0 ≤ s)
    (base : EnergyLe (liftGram A L) (C₀ • A)) (penalty : EnergyLe (liftGram B L) (C_S • B)) :
    EnergyLe (liftGram (A + s • B) L) (max C₀ C_S • (A + s • B)) := by
  intro x
  rw [energy_liftGram, energy_smul_matrix]
  exact two_form_split_le hA hB hs base penalty x

/-- A `TwoFormLift` from two passed replays, landing and `Σ Lᵢ = 1`. -/
theorem TwoFormLift.of_replays [DecidableEq n] {r₁ r₂ : Type*} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] {A B : Matrix n n K} {X : ι → Submodule K (n → K)}
    {L : ι → Matrix n n K} {C₀ C_S : K} {F₁ : Matrix r₁ n K} {w₁ : r₁ → K}
    {F₂ : Matrix r₂ n K} {w₂ : r₂ → K} (hSum : ∑ i, L i = 1)
    (hLand : ∀ i x, L i *ᵥ x ∈ X i) (hBase : slackReplay C₀ A L F₁ w₁ = true)
    (hPen : slackReplay C_S B L F₂ w₂ = true) : TwoFormLift A B X L C₀ C_S :=
  ⟨hSum, hLand, slackReplay_sound hBase, slackReplay_sound hPen⟩

/-- U1. For every nonnegative shift the lifted pieces lie in the patch spaces,
sum to `x`, and cost at most `max C₀ C_S` times the assembled energy. -/
theorem TwoFormLift.stable_split [DecidableEq n] {A B : Matrix n n K} {X : ι → Submodule K (n → K)}
    {L : ι → Matrix n n K} {C₀ C_S : K} (h : TwoFormLift A B X L C₀ C_S)
    (hA : QuadraticNonnegative A) (hB : QuadraticNonnegative B) {s : K} (hs : 0 ≤ s)
    (x : n → K) :
    (∀ i, L i *ᵥ x ∈ X i) ∧ ∑ i, L i *ᵥ x = x ∧
      ∑ i, energy (A + s • B) (L i *ᵥ x) ≤ max C₀ C_S * energy (A + s • B) x := by
  refine ⟨fun i => h.lands i x, ?_, two_form_split_le hA hB hs h.base h.penalty x⟩
  rw [← sum_mulVec, h.sum_eq_one, one_mulVec]

/-- U1 in the report's convention `A₁ + (κ - 1) B` for `κ ≥ 1`. -/
theorem TwoFormLift.contrast_split [DecidableEq n] {A₁ B : Matrix n n K} {X : ι → Submodule K (n → K)}
    {L : ι → Matrix n n K} {C₀ C_S : K} (h : TwoFormLift A₁ B X L C₀ C_S)
    (hA : QuadraticNonnegative A₁) (hB : QuadraticNonnegative B) {κ : K} (hκ : 1 ≤ κ)
    (x : n → K) :
    ∃ pieces : ι → n → K, (∀ i, pieces i ∈ X i) ∧ ∑ i, pieces i = x ∧
      ∑ i, energy (A₁ + (κ - 1) • B) (pieces i) ≤
        max C₀ C_S * energy (A₁ + (κ - 1) • B) x :=
  ⟨fun i => L i *ᵥ x, h.stable_split hA hB (sub_nonneg.mpr hκ) x⟩

/-- The interval lemma. The slack of one lift is affine in the shift, so validity
at two shifts gives validity between them. It says nothing outside `[s₁, s₂]`.
It certifies a form inequality, not a split; see `IntervalLift.stable_split`. -/
theorem slack_interval {A B : Matrix n n K} {L : ι → Matrix n n K} {C s₁ s₂ s : K}
    (h₁ : s₁ ≤ s) (h₂ : s ≤ s₂)
    (c₁ : EnergyLe (liftGram (A + s₁ • B) L) (C • (A + s₁ • B)))
    (c₂ : EnergyLe (liftGram (A + s₂ • B) L) (C • (A + s₂ • B))) :
    EnergyLe (liftGram (A + s • B) L) (C • (A + s • B)) := by
  intro x
  have e₁ := c₁ x
  have e₂ := c₂ x
  simp only [liftGram_family, energy_smul_matrix, energy_family] at e₁ e₂ ⊢
  set p := C * energy A x - energy (liftGram A L) x
  set q := C * energy B x - energy (liftGram B L) x
  have g₁ : 0 ≤ p + s₁ * q := by simp only [p, q]; nlinarith only [e₁]
  have g₂ : 0 ≤ p + s₂ * q := by simp only [p, q]; nlinarith only [e₂]
  have goal : 0 ≤ p + s * q := by
    rcases le_total 0 q with hq | hq
    · nlinarith only [g₁, mul_le_mul_of_nonneg_right h₁ hq]
    · nlinarith only [g₂, mul_le_mul_of_nonpos_right h₂ hq]
  simp only [p, q] at goal
  nlinarith only [goal]

/-- Interval split data: lifts that sum to the identity, land in their patch spaces,
and satisfy one slack inequality at each of two shifts. -/
structure IntervalLift [DecidableEq n] (A B : Matrix n n K) (X : ι → Submodule K (n → K))
    (L : ι → Matrix n n K) (C s₁ s₂ : K) : Prop where
  sum_eq_one : ∑ i, L i = 1
  lands : ∀ i x, L i *ᵥ x ∈ X i
  low : EnergyLe (liftGram (A + s₁ • B) L) (C • (A + s₁ • B))
  high : EnergyLe (liftGram (A + s₂ • B) L) (C • (A + s₂ • B))

/-- An `IntervalLift` from two passed endpoint replays, landing and `Σ Lᵢ = 1`. -/
theorem IntervalLift.of_replays [DecidableEq n] {r₁ r₂ : Type*} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] {A B : Matrix n n K} {X : ι → Submodule K (n → K)}
    {L : ι → Matrix n n K} {C s₁ s₂ : K} {F₁ : Matrix r₁ n K} {w₁ : r₁ → K}
    {F₂ : Matrix r₂ n K} {w₂ : r₂ → K} (hSum : ∑ i, L i = 1)
    (hLand : ∀ i x, L i *ᵥ x ∈ X i) (h₁ : slackReplay C (A + s₁ • B) L F₁ w₁ = true)
    (h₂ : slackReplay C (A + s₂ • B) L F₂ w₂ = true) : IntervalLift A B X L C s₁ s₂ :=
  ⟨hSum, hLand, slackReplay_sound h₁, slackReplay_sound h₂⟩

/-- Interval split. For every shift in `[s₁, s₂]` the lifted pieces lie in the patch
spaces, sum to `x`, and cost at most `C` times the assembled energy. -/
theorem IntervalLift.stable_split [DecidableEq n] {A B : Matrix n n K}
    {X : ι → Submodule K (n → K)} {L : ι → Matrix n n K} {C s₁ s₂ : K}
    (h : IntervalLift A B X L C s₁ s₂) {s : K} (h₁ : s₁ ≤ s) (h₂ : s ≤ s₂) (x : n → K) :
    (∀ i, L i *ᵥ x ∈ X i) ∧ ∑ i, L i *ᵥ x = x ∧
      ∑ i, energy (A + s • B) (L i *ᵥ x) ≤ C * energy (A + s • B) x := by
  refine ⟨fun i => h.lands i x, ?_, split_le_of_energyLe (slack_interval h₁ h₂ h.low h.high) x⟩
  rw [← sum_mulVec, h.sum_eq_one, one_mulVec]

/-- The report's corollary, with complement lifts landing in the patch spaces as an
explicit premise. `P` is any kernel projection with zero penalty action and the
Pythagoras bound; the `A`-orthogonal projector onto `ker B` is one. -/
theorem kernel_complement_lift [DecidableEq n] {A B P : Matrix n n K} {X : ι → Submodule K (n → K)}
    {Z V : ι → Matrix n n K} {cK cA β : K}
    (hA : QuadraticNonnegative A) (hBsymm : B.IsSymm) (hBA : EnergyLe B A)
    (hcA : 0 ≤ cA) (hβ : 0 < β) (hP : B * P = 0)
    (hOrth : ∀ x, energy A (P *ᵥ x) + energy A (x - P *ᵥ x) ≤ energy A x)
    (hGap : ∀ x, β * energy A (x - P *ᵥ x) ≤ energy B (x - P *ᵥ x))
    (hZsum : ∑ i, Z i * P = P) (hZker : ∀ i, B * (Z i * P) = 0)
    (hZlands : ∀ i x, Z i *ᵥ (P *ᵥ x) ∈ X i)
    (hZ : ∀ x, ∑ i, energy A (Z i *ᵥ (P *ᵥ x)) ≤ cK * energy A (P *ᵥ x))
    (hVsum : ∑ i, V i * (1 - P) = 1 - P)
    (hVlands : ∀ i x, V i *ᵥ (x - P *ᵥ x) ∈ X i)
    (hV : ∀ x, ∑ i, energy A (V i *ᵥ (x - P *ᵥ x)) ≤ cA * energy A (x - P *ᵥ x)) :
    TwoFormLift A B X (fun i => Z i * P + V i * (1 - P)) (2 * max cK cA) (cA / β) := by
  have apply (i : ι) (x : n → K) : (Z i * P + V i * (1 - P)) *ᵥ x =
      Z i *ᵥ (P *ᵥ x) + V i *ᵥ (x - P *ᵥ x) := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, hZsum, hVsum, add_sub_cancel]
  · intro i x
    rw [apply]
    exact add_mem (hZlands i x) (hVlands i x)
  · intro x
    rw [energy_liftGram, energy_smul_matrix]
    simp only [apply]
    have pieces : ∑ i, energy A (Z i *ᵥ (P *ᵥ x) + V i *ᵥ (x - P *ᵥ x)) ≤
        2 * ∑ i, energy A (Z i *ᵥ (P *ᵥ x)) + 2 * ∑ i, energy A (V i *ᵥ (x - P *ᵥ x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => energy_add_le_two hA _ _
    have hy := hA (P *ᵥ x)
    have hz := hA (x - P *ᵥ x)
    have k1 : cK * energy A (P *ᵥ x) ≤ max cK cA * energy A (P *ᵥ x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hy
    have k2 : cA * energy A (x - P *ᵥ x) ≤ max cK cA * energy A (x - P *ᵥ x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hz
    have hmax : 0 ≤ max cK cA := hcA.trans (le_max_right _ _)
    have k3 := mul_le_mul_of_nonneg_left (hOrth x) hmax
    nlinarith only [pieces, hZ x, hV x, k1, k2, k3]
  · intro x
    rw [energy_liftGram, energy_smul_matrix]
    simp only [apply]
    have kernel (i : ι) : B *ᵥ (Z i *ᵥ (P *ᵥ x)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hZker i, zero_mulVec]
    simp only [energy_add_of_mulVec_eq_zero hBsymm (kernel _)]
    have same : energy B (x - P *ᵥ x) = energy B x := by
      have zero : B *ᵥ (-(P *ᵥ x)) = 0 := by
        rw [mulVec_neg, mulVec_mulVec, hP, zero_mulVec, neg_zero]
      rw [sub_eq_neg_add, energy_add_of_mulVec_eq_zero hBsymm zero]
    have dominated : ∑ i, energy B (V i *ᵥ (x - P *ᵥ x)) ≤
        ∑ i, energy A (V i *ᵥ (x - P *ᵥ x)) :=
      Finset.sum_le_sum fun i _ => hBA _
    have ratio : 0 ≤ cA / β := div_nonneg hcA hβ.le
    have scaled := mul_le_mul_of_nonneg_left (hGap x) ratio
    have cancel : cA / β * (β * energy A (x - P *ᵥ x)) = cA * energy A (x - P *ᵥ x) := by
      field_simp
    rw [← same]
    nlinarith only [dominated, hV x, scaled, cancel]

end Order

section FactoredCompletion

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n m : Type*} [Fintype n] [Fintype m] {W : m → Type*} [∀ i, Fintype (W i)]

/-- U2 as a finite implication. Data restrictions `R i`, reconstructions `P i` with
`Σ P i R i = 1`, local operators `Π i` whose reconstructed ranges lie in the coarse
space, local forms `H i` with `(1 - Π i)ᵀ Pᵢᵀ A Pᵢ (1 - Π i) ≼ τ⁻¹ H i` and
`Σ R iᵀ H i R i ≼ γ A`, and fine summation `q`. Then every `x` has a coarse and fine
split with constant `2 + (2q + 1) γ / τ`. -/
theorem factored_completion [DecidableEq n] [∀ i, DecidableEq (W i)] (A : Matrix n n K) (hA : QuadraticNonnegative A)
    (R : ∀ i, Matrix (W i) n K) (P : ∀ i, Matrix n (W i) K) (Proj : ∀ i, Matrix (W i) (W i) K)
    (H : ∀ i, Matrix (W i) (W i) K) (coarse : Submodule K (n → K))
    (fine : m → Submodule K (n → K)) {q γ τ : K} (hq : 0 ≤ q) (hτ : 0 < τ)
    (hPart : ∑ i, P i * R i = 1)
    (hCoarse : ∀ i v, P i *ᵥ (Proj i *ᵥ v) ∈ coarse)
    (hFine : ∀ i v, P i *ᵥ v ∈ fine i)
    (hLocal : ∀ i, EnergyLe ((1 - Proj i)ᵀ * ((P i)ᵀ * A * P i) * (1 - Proj i)) (τ⁻¹ • H i))
    (hGlobal : EnergyLe (∑ i, (R i)ᵀ * H i * R i) (γ • A))
    (hSum : ∀ y : m → n → K, (∀ i, y i ∈ fine i) →
      energy A (∑ i, y i) ≤ q * ∑ i, energy A (y i))
    (x : n → K) :
    ∃ x₀ ∈ coarse, ∃ xs : m → n → K, (∀ i, xs i ∈ fine i) ∧ x₀ + ∑ i, xs i = x ∧
      energy A x₀ + ∑ i, energy A (xs i) ≤ (2 + (2 * q + 1) * γ / τ) * energy A x := by
  let xs : m → n → K := fun i => P i *ᵥ (R i *ᵥ x - Proj i *ᵥ (R i *ᵥ x))
  have hxs (i : m) : xs i ∈ fine i := hFine i _
  have partition : ∑ i, P i *ᵥ (R i *ᵥ x) = x := by
    have h := congrArg (· *ᵥ x) hPart
    simp only [sum_mulVec, one_mulVec, ← mulVec_mulVec] at h
    exact h
  have coarsePart : x - ∑ i, xs i = ∑ i, P i *ᵥ (Proj i *ᵥ (R i *ᵥ x)) := by
    simp only [xs, mulVec_sub, Finset.sum_sub_distrib, partition]
    abel
  refine ⟨x - ∑ i, xs i, ?_, xs, hxs, sub_add_cancel _ _, ?_⟩
  · rw [coarsePart]
    exact Submodule.sum_mem _ fun i _ => hCoarse i _
  · have local_bound (i : m) : energy A (xs i) ≤ τ⁻¹ * energy (H i) (R i *ᵥ x) := by
      have h := hLocal i (R i *ᵥ x)
      rw [energy_smul_matrix, energy_pullback, energy_pullback] at h
      simpa only [xs, sub_mulVec, one_mulVec] using h
    have global : ∑ i, energy (H i) (R i *ᵥ x) ≤ γ * energy A x := by
      have h := hGlobal x
      change mixed (∑ i, (R i)ᵀ * H i * R i) x x ≤ _ at h
      rw [mixed_sum, energy_smul_matrix] at h
      simpa only [← energy_pullback] using h
    have fineTotal : ∑ i, energy A (xs i) ≤ τ⁻¹ * (γ * energy A x) := by
      calc ∑ i, energy A (xs i) ≤ ∑ i, τ⁻¹ * energy (H i) (R i *ᵥ x) :=
            Finset.sum_le_sum fun i _ => local_bound i
        _ = τ⁻¹ * ∑ i, energy (H i) (R i *ᵥ x) := by rw [Finset.mul_sum]
        _ ≤ τ⁻¹ * (γ * energy A x) :=
            mul_le_mul_of_nonneg_left global (inv_nonneg.mpr hτ.le)
    have coarseBound : energy A (x - ∑ i, xs i) ≤
        2 * energy A x + 2 * (q * ∑ i, energy A (xs i)) := by
      have h := energy_add_le_two hA x (-(∑ i, xs i))
      have neg : energy A (-(∑ i, xs i)) = energy A (∑ i, xs i) := by
        simpa using energy_smul_vector A (-1) (∑ i, xs i)
      rw [← sub_eq_add_neg, neg] at h
      linarith [hSum xs hxs]
    have hFineNonneg : 0 ≤ ∑ i, energy A (xs i) := Finset.sum_nonneg fun i _ => hA _
    have weight : (2 * q + 1) * ∑ i, energy A (xs i) ≤
        (2 * q + 1) * (τ⁻¹ * (γ * energy A x)) :=
      mul_le_mul_of_nonneg_left fineTotal (by linarith)
    have formula : (2 + (2 * q + 1) * γ / τ) * energy A x =
        2 * energy A x + (2 * q + 1) * (τ⁻¹ * (γ * energy A x)) := by
      field_simp
    rw [formula]
    nlinarith only [coarseBound, weight]

/-- U2 summation. A coarse vector and fine pieces with fine summation `q > 0`
assemble with constant `q + 1`. -/
theorem coarse_fine_summation (A : Matrix n n K) (hAsymm : A.IsSymm)
    (hA : QuadraticNonnegative A) (fine : m → Submodule K (n → K)) {q : K} (hq : 0 < q)
    (hSum : ∀ y : m → n → K, (∀ i, y i ∈ fine i) →
      energy A (∑ i, y i) ≤ q * ∑ i, energy A (y i))
    (x₀ : n → K) (xs : m → n → K) (hxs : ∀ i, xs i ∈ fine i) :
    energy A (x₀ + ∑ i, xs i) ≤ (q + 1) * (energy A x₀ + ∑ i, energy A (xs i)) := by
  have h := energy_add_le_weighted hAsymm hA hq x₀ (∑ i, xs i)
  have hs := hSum xs hxs
  have hInv : 0 ≤ 1 + q⁻¹ := by positivity
  have scaled := mul_le_mul_of_nonneg_left hs hInv
  have cancel : (1 + q⁻¹) * (q * ∑ i, energy A (xs i)) = (q + 1) * ∑ i, energy A (xs i) := by
    field_simp
  nlinarith only [h, scaled, cancel]

end FactoredCompletion

end Max.CoarseSplit

/-- info: 'Max.CoarseSplit.slackReplay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.slackReplay_sound

/-- info: 'Max.CoarseSplit.TwoFormLift.stable_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.TwoFormLift.stable_split

/-- info: 'Max.CoarseSplit.TwoFormLift.contrast_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.TwoFormLift.contrast_split

/-- info: 'Max.CoarseSplit.two_form_all_shifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.two_form_all_shifts

/-- info: 'Max.CoarseSplit.slack_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.slack_interval

/-- info: 'Max.CoarseSplit.IntervalLift.stable_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.IntervalLift.stable_split

/-- info: 'Max.CoarseSplit.kernel_complement_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.kernel_complement_lift

/-- info: 'Max.CoarseSplit.factored_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.factored_completion

/-- info: 'Max.CoarseSplit.coarse_fine_summation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplit.coarse_fine_summation
