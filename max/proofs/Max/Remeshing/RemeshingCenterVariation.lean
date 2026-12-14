import Max.Remeshing.RemeshingProjectionRestriction

/-! # Contraction along a parameter path

A family `V t` of projections, for parameters `t` in a set `I`, contains a
common space `X`. Each step from a field of `V s` to `V t` contracts the
squared distance to `X` by the factor `1 - θ |t - s|`. Along a path of
parameters the factors multiply to at most `exp (-θ 𝒱)`, where `𝒱` is the
total variation actually traversed, independently of the number of steps. A
variation of at least `𝒱⋆` gives the closed read constant
`κ^{-1/2} + √(κ⁻¹ - 1)` with `κ = 1 - exp (-θ 𝒱⋆)`.

This is the abstract step of the Whitney diamond variation theorem. The diamond
jump inequality that supplies the contraction factor is an input here.
-/

namespace Max.RemeshingCenterVariation

open RemeshingProjectionCycle RemeshingProjectionRestriction
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Total variation of the path that starts at `s` and visits `ts` in order. -/
def variation : ℝ → List ℝ → ℝ
  | _, [] => 0
  | s, t :: ts => |t - s| + variation t ts

theorem variation_nonneg (s : ℝ) (ts : List ℝ) : 0 ≤ variation s ts := by
  induction ts generalizing s with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (abs_nonneg _) (ih t)

private theorem fixed_after {A p : Projection H} (contained : ∀ z, A z = z → p z = z) (y : H) :
    A (p y) = A y := by
  apply ext_inner_right ℝ
  intro u
  rw [A.symmetric, p.symmetric, contained _ (A.idempotent u), ← A.symmetric]

private theorem word_fixed_after (V : ℝ → Projection H) (X : Projection H) (I : Set ℝ)
    (contained : ∀ t ∈ I, ∀ z, X z = z → V t z = z) (ts : List ℝ) (path_mem : ∀ t ∈ ts, t ∈ I)
    (y : H) : X (wordMap (ts.map V) y) = X y := by
  induction ts generalizing y with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp path_mem
    rw [List.map_cons, wordMap_cons, ih rest, fixed_after (contained t first)]

/-- If every step between parameters of `I` contracts the squared distance to
`X` by `1 - θ |t - s|` (`contracts`), the path from `s` through `ts` contracts
it by `exp (-θ 𝒱)`, with `𝒱 = variation s ts`. -/
theorem distance_sq_le_exp (V : ℝ → Projection H) (X : Projection H) (I : Set ℝ) (θ : ℝ)
    (contained : ∀ t ∈ I, ∀ z, X z = z → V t z = z)
    (contracts : ∀ s ∈ I, ∀ t ∈ I, ∀ v, V s v = v →
      ‖V t v - X v‖ ^ 2 ≤ (1 - θ * |t - s|) * ‖v - X v‖ ^ 2)
    (s : ℝ) (ts : List ℝ) (start_mem : s ∈ I) (path_mem : ∀ t ∈ ts, t ∈ I)
    (v : H) (hv : V s v = v) :
    ‖wordMap (ts.map V) v - X v‖ ^ 2 ≤ Real.exp (-(θ * variation s ts)) * ‖v - X v‖ ^ 2 := by
  induction ts generalizing s v with
  | nil => simp [variation]
  | cons t ts ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp path_mem
    have later := ih t first rest (V t v) ((V t).idempotent v)
    rw [fixed_after (contained t first)] at later
    have step := contracts s start_mem t first v hv
    have factor : 1 - θ * |t - s| ≤ Real.exp (-(θ * |t - s|)) := by
      linarith only [Real.add_one_le_exp (-(θ * |t - s|))]
    have stepExp : ‖V t v - X v‖ ^ 2 ≤ Real.exp (-(θ * |t - s|)) * ‖v - X v‖ ^ 2 :=
      step.trans (mul_le_mul_of_nonneg_right factor (sq_nonneg _))
    rw [List.map_cons, wordMap_cons, variation, mul_add, neg_add, Real.exp_add, mul_comm
      (Real.exp (-(θ * |t - s|))), mul_assoc]
    exact later.trans (mul_le_mul_of_nonneg_left stepExp (Real.exp_pos _).le)

/-- The center variation bound. A closed path of parameters in `I` from `s`
whose total variation is at least `minVariation`, with `θ ≥ 0` and
`θ · minVariation > 0`, has read coefficient `κ^{-1/2} + √(κ⁻¹ - 1)`,
`κ = 1 - exp (-θ · minVariation)`, for any projected observable and any
registered space fixed by every target. -/
theorem closed_signed_read_le_of_variation (V : ℝ → Projection H) (X registered : Projection H)
    (I : Set ℝ) (θ minVariation kappa : ℝ)
    (contained : ∀ t ∈ I, ∀ z, X z = z → V t z = z)
    (contracts : ∀ s ∈ I, ∀ t ∈ I, ∀ v, V s v = v →
      ‖V t v - X v‖ ^ 2 ≤ (1 - θ * |t - s|) * ‖v - X v‖ ^ 2)
    (theta_nonneg : 0 ≤ θ) (margin_pos : 0 < θ * minVariation)
    (kappa_eq : kappa = 1 - Real.exp (-(θ * minVariation)))
    (s : ℝ) (ts : List ℝ) (start_mem : s ∈ I) (path_mem : ∀ t ∈ ts, t ∈ I)
    (enough : minVariation ≤ variation s ts) (g x : H)
    (initial : V s x = x) (final : V s (wordMap (ts.map V) x) = wordMap (ts.map V) x)
    (registered_fixed : ∀ p ∈ ts.map V, p (registered g) = registered g) :
    |⟪g, wordMap (ts.map V) x - x⟫_ℝ| ≤
      (Real.sqrt kappa⁻¹ + Real.sqrt (kappa⁻¹ - 1)) * ‖V s g - registered g‖ *
        Real.sqrt (2 * loss (ts.map V) x) := by
  let w := ts.map V
  have kappa_pos : 0 < kappa := by
    rw [kappa_eq, sub_pos, Real.exp_lt_one_iff]
    linarith only [margin_pos]
  have kappa_le : kappa ≤ 1 := by
    rw [kappa_eq]
    linarith only [Real.exp_pos (-(θ * minVariation))]
  have common : X (wordMap w x) = X x := word_fixed_after V X I contained ts path_mem x
  have contraction := distance_sq_le_exp V X I θ contained contracts s ts start_mem path_mem x
    initial
  have smaller : Real.exp (-(θ * variation s ts)) ≤ 1 - kappa := by
    rw [kappa_eq, sub_sub_cancel]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left enough theta_nonneg))
  have endpoint : ‖wordMap w x - X x‖ ^ 2 ≤ (1 - kappa) * ‖x - X x‖ ^ 2 :=
    contraction.trans (mul_le_mul_of_nonneg_right smaller (sq_nonneg _))
  have energy : ‖x - X x‖ ^ 2 = ‖wordMap w x - X x‖ ^ 2 + 2 * loss w x := by
    have before := X.pythagoras x
    have after := X.pythagoras (wordMap w x)
    rw [common] at after
    linarith only [before, after, word_loss w x]
  have window : ‖x - X x‖ ^ 2 ≤ kappa⁻¹ * (2 * loss w x) := by
    rw [inv_mul_eq_div, le_div_iff₀ kappa_pos]
    nlinarith only [energy, endpoint]
  have fixed : ∀ p ∈ w, p (X x) = X x := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact contained t (path_mem t ht) _ (X.idempotent x)
  exact closed_read_le_of_displacement (V s) registered w g x _ (by positivity) initial final
    registered_fixed (displacement_sq_of_loss X w x kappa⁻¹ (one_le_inv₀ kappa_pos |>.mpr kappa_le)
      fixed window)

end Max.RemeshingCenterVariation

/-- info: 'Max.RemeshingCenterVariation.distance_sq_le_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCenterVariation.distance_sq_le_exp

/-- info: 'Max.RemeshingCenterVariation.closed_signed_read_le_of_variation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCenterVariation.closed_signed_read_le_of_variation
