import Max.Hypotheses.PolyMax.Offplane.Three.Line
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Injectivity from tangent support

For a differentiable function expressed through an injective chart, a support
inequality gives uniqueness for a prescribed slope. At a contact, the derivative
of the support gap pairs the change in slope with the displacement of the two
chart points. Surjectivity of the slope derivative forces this displacement to vanish.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Set Line Filter Topology

set_option autoImplicit false

section Pairing

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Lemma A for a pairing. Let K be an open set of a real normed space E, B a continuous
bilinear pairing of G and H that is nondegenerate on the right (a vector of H paired to zero
with every vector of G is zero), and P : E → ℝ, F : E → G, u : E → H maps with derivatives
P' x, F' x, u' x at each point x of K. Suppose u is injective on K; at each x of K the
critical relation P' x v = B (F x) (u' x v) holds for all v, and F' x is surjective; and the
support inequality P y - B (F x) (u y) ≤ P x - B (F x) (u x) holds for all x, y of K. Then
F is injective on K. -/
theorem injOn_of_support_pairing {K : Set E} (opn : IsOpen K) (B : G →L[ℝ] H →L[ℝ] ℝ)
    (nondeg : ∀ d : H, (∀ w : G, B w d = 0) → d = 0)
    {P : E → ℝ} {F : E → G} {u : E → H} {P' : E → (E →L[ℝ] ℝ)} {F' : E → (E →L[ℝ] G)}
    {u' : E → (E →L[ℝ] H)}
    (hP : ∀ x ∈ K, HasFDerivAt P (P' x) x) (hF : ∀ x ∈ K, HasFDerivAt F (F' x) x)
    (hu : ∀ x ∈ K, HasFDerivAt u (u' x) x) (inj : InjOn u K)
    (crit : ∀ x ∈ K, ∀ v, P' x v = B (F x) (u' x v))
    (surj : ∀ x ∈ K, Function.Surjective (F' x))
    (support : ∀ x ∈ K, ∀ y ∈ K, P y - B (F x) (u y) ≤ P x - B (F x) (u x)) :
    InjOn F K := by
  intro x₁ h₁ x₂ h₂ e
  set g : E → ℝ := fun x => (P x - B (F x) (u x)) - (P x₂ - B (F x) (u x₂)) with hg
  have nonneg : ∀ x ∈ K, 0 ≤ g x := fun x hx => by
    have := support x hx x₂ h₂
    simp only [hg]
    linarith
  have top : g x₁ ≤ 0 := by
    have := support x₂ h₂ x₁ h₁
    simp only [hg, e]
    linarith
  have hmin : IsLocalMin g x₁ := by
    filter_upwards [opn.mem_nhds h₁] with x hx
    linarith [nonneg x hx]
  have hdiff : HasFDerivAt g ((P' x₁ - (B.precompR E (F x₁) (u' x₁) +
      B.precompL E (F' x₁) (u x₁))) - (0 - (B.precompR E (F x₁) 0 +
        B.precompL E (F' x₁) (u x₂)))) x₁ :=
    ((hP x₁ h₁).sub (B.hasFDerivAt_of_bilinear (hF x₁ h₁) (hu x₁ h₁))).sub
      ((hasFDerivAt_const (P x₂) x₁).sub
        (B.hasFDerivAt_of_bilinear (hF x₁ h₁) (hasFDerivAt_const (u x₂) x₁)))
  have zero := hmin.hasFDerivAt_eq_zero hdiff
  have pair : ∀ v, B (F' x₁ v) (u x₂ - u x₁) = 0 := fun v => by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) zero
    simp [crit x₁ h₁] at h
    rw [map_sub]
    linarith
  have d0 : u x₂ - u x₁ = 0 := nondeg _ fun w => by
    obtain ⟨v, rfl⟩ := surj x₁ h₁ w
    exact pair v
  exact inj h₁ h₂ (sub_eq_zero.mp d0).symm

end Pairing

/-- The product `Line.dot` as a continuous bilinear map. -/
noncomputable def dotB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of `dotB` on c and w is `Line.dot c w`. -/
theorem dotB_apply (c w : ℝ × ℝ) : dotB c w = dot c w := by
  simp [dotB, dot]

/-- Lemma A in the plane of parameters. Let K be an open set of `ℝ × ℝ` and P : ℝ × ℝ → ℝ,
F, u : ℝ × ℝ → ℝ × ℝ maps with derivatives P' z, F' z, u' z at each point z of K. Suppose
u is injective on K; at each z of K the critical relation P' z w = dot (F z) (u' z w) holds
for all w, and F' z is surjective; and the support inequality
P z' - dot (F z) (u z') ≤ P z - dot (F z) (u z) holds for all z, z' of K. Then F is
injective on K. -/
theorem injOn_of_support {K : Set (ℝ × ℝ)} (opn : IsOpen K) {P : ℝ × ℝ → ℝ}
    {F u : ℝ × ℝ → ℝ × ℝ} {P' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)}
    {F' u' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))}
    (hP : ∀ z ∈ K, HasFDerivAt P (P' z) z) (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z)
    (hu : ∀ z ∈ K, HasFDerivAt u (u' z) z) (inj : Set.InjOn u K)
    (crit : ∀ z ∈ K, ∀ w, P' z w = dot (F z) (u' z w))
    (surj : ∀ z ∈ K, Function.Surjective (F' z))
    (support : ∀ z ∈ K, ∀ z' ∈ K, P z' - dot (F z) (u z') ≤ P z - dot (F z) (u z)) :
    Set.InjOn F K := by
  refine injOn_of_support_pairing opn dotB (fun d h => ?_) hP hF hu inj
    (fun z hz w => by rw [dotB_apply]; exact crit z hz w) surj
    (fun z hz z' hz' => by rw [dotB_apply, dotB_apply]; exact support z hz z' hz')
  have h0 := h d
  rw [dotB_apply, dot] at h0
  have h1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  have h2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  exact Prod.ext h1 h2

end Max.Hypotheses.PolyMax.Offplane.Side
