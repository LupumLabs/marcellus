import Navier.Semantics.DriftSharpKinetic
import Navier.Semantics.DriftAssembly

/-! The similarity atlas of the scalar relaxation.

On the layer interval `[0, L]` the relaxation of a cell is `RelaxationBound γ L a b k`:
`|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` on every two-phase `H¹` profile, `β` the shear form of the shape
`γ`. For one profile the condition is convex in `(a, b, k)` and positively homogeneous of
degree one, so the admissible words form a convex cone (`convex_relaxation`,
`relaxation_scale`): with `0 < b` it is the section `b = 1` at the similarity parameter
`z = a / b` and rate `κ = k / b` (`relaxation_iff_similarity`). For a drift cell `a = a1`,
`a1² ≥ α² S² ν t1`, and `b = d / t1`, so `z = a1 t1 / d ≥ |α| S √ν t1^(3/2) / d`.

The least rate `relaxationTop γ L z` is attained, even, zero at `z = 0` and convex: it is the
supremum over the profiles of `(|z β (f)| - ‖f'‖²) / ‖f‖²` (`similarity_iff_top`,
`relaxationTop_convex`). Hence a chord between certified upper bounds is an upper bound
(`similarity_interpolate`), and a table of certified nodes `(z j, K j)` with increasing `z`
(`SimilarityAtlas`) bounds the relaxation of every cell whose parameter lies in a bracket
`z j ≤ a1 t1 / d ≤ z (j + 1)`: one bracket row and one interpolation row on the cell words
(`relaxation_of_atlas`). Beyond the table the norm word alone is a relaxation at `k ≥ a*`
(`relaxation_of_norm`). A node is certified once by the matrix rows of `DriftAssembly` at
`a = z`, `d = t1 = 1` and the tail row `(K - λ) (150 - a*) ≥ (K + a*)²`, `TailRow` at `b = 1`,
`c² = 1/150` (`similarity_of_node`).

Domain: the atlas is a property of `γ` and `L` alone. It is independent of wind, time, mode and
split: these enter only `z`. The node rows fix the mesh `N = 80`, `L = 16`, `c² = 1/150` and the
moment words of `γ`; the window row `16 δ ≤ h` and the remote row belong to the cell. Crosswind
modes need no relaxation; another shape, or a history whose shear is not self-similar in one
shape, needs its own atlas. -/

namespace Navier.Semantics.DriftRelaxationAtlas

open MeasureTheory Set Filter
open DriftRelaxation DriftGalerkin DriftSharp DefiniteCertificate DriftAssembly DriftSharpKinetic

set_option autoImplicit false

noncomputable section

/-! ### The cone of relaxations -/

/-- **The relaxation of one cell.** `|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` on every layer profile of
`[0, L]`. -/
def RelaxationBound (γ : ℝ → ℝ) (L a b k : ℝ) : Prop :=
  ∀ f : LayerProfile L,
    |a * shearPair γ L f.value f.value| ≤ b * phaseNorm L f.slope + k * phaseNorm L f.value

/-- **The similarity bound.** The relaxation at unit penalty, parameter `z` and rate `κ`. -/
def SimilarityBound (γ : ℝ → ℝ) (L z κ : ℝ) : Prop := RelaxationBound γ L z 1 κ

variable {γ : ℝ → ℝ} {L : ℝ}

/-- No shear needs no rate. -/
theorem relaxation_zero (hL : 0 ≤ L) {b k : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k) :
    RelaxationBound γ L 0 b k := by
  intro f
  rw [zero_mul, abs_zero]
  exact add_nonneg (mul_nonneg hb (phaseNorm_nonneg hL _)) (mul_nonneg hk (phaseNorm_nonneg hL _))

/-- **Homogeneity.** The relaxation scales with the words: `(a, b, k) ↦ (c a, c b, c k)`,
`0 ≤ c`. -/
theorem relaxation_scale {a b k c : ℝ} (hc : 0 ≤ c) (relax : RelaxationBound γ L a b k) :
    RelaxationBound γ L (c * a) (c * b) (c * k) := by
  intro f
  have bound := mul_le_mul_of_nonneg_left (relax f) hc
  rw [mul_assoc, abs_mul, abs_of_nonneg hc]
  linarith

/-- **The similarity form.** With `0 < b` the relaxation at `(a, b, k)` is the similarity bound
at `z = a / b`, `κ = k / b`. -/
theorem relaxation_iff_similarity {a b k : ℝ} (hb : 0 < b) :
    RelaxationBound γ L a b k ↔ SimilarityBound γ L (a / b) (k / b) := by
  constructor
  · intro relax
    have h := relaxation_scale (inv_nonneg.2 hb.le) relax
    rwa [inv_mul_cancel₀ hb.ne', inv_mul_eq_div, inv_mul_eq_div] at h
  · intro sim
    have h := relaxation_scale hb.le sim
    rwa [mul_div_cancel₀ _ hb.ne', mul_one, mul_div_cancel₀ _ hb.ne'] at h

/-- The relaxation reads `|a|` only. -/
theorem relaxation_neg {a b k : ℝ} : RelaxationBound γ L (-a) b k ↔ RelaxationBound γ L a b k := by
  unfold RelaxationBound
  simp only [neg_mul, abs_neg]

/-- **Monotonicity.** A smaller `|a|`, a larger penalty and a larger rate keep a relaxation. -/
theorem relaxation_mono (hL : 0 ≤ L) {a b k a' b' k' : ℝ} (relax : RelaxationBound γ L a b k)
    (ha : |a'| ≤ |a|) (hb : b ≤ b') (hk : k ≤ k') : RelaxationBound γ L a' b' k' := by
  intro f
  have bound := relax f
  have shear : |a' * shearPair γ L f.value f.value| ≤ |a * shearPair γ L f.value f.value| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have slope := mul_le_mul_of_nonneg_right hb (phaseNorm_nonneg hL f.slope)
  have value := mul_le_mul_of_nonneg_right hk (phaseNorm_nonneg hL f.value)
  linarith

/-- **Convexity.** A convex combination of relaxations is a relaxation. -/
theorem relaxation_combine {a₀ b₀ k₀ a₁ b₁ k₁ s : ℝ} (relax₀ : RelaxationBound γ L a₀ b₀ k₀)
    (relax₁ : RelaxationBound γ L a₁ b₁ k₁) (hs : s ∈ Icc (0 : ℝ) 1) :
    RelaxationBound γ L ((1 - s) * a₀ + s * a₁) ((1 - s) * b₀ + s * b₁)
      ((1 - s) * k₀ + s * k₁) := by
  intro f
  set β := shearPair γ L f.value f.value
  have h₀ := mul_le_mul_of_nonneg_left (relax₀ f) (sub_nonneg.2 hs.2)
  have h₁ := mul_le_mul_of_nonneg_left (relax₁ f) hs.1
  have split : |((1 - s) * a₀ + s * a₁) * β| ≤ (1 - s) * |a₀ * β| + s * |a₁ * β| := by
    rw [add_mul, mul_assoc, mul_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (1 - s), abs_mul s, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
  linarith

/-- The admissible words `(a, b, k)` form a convex set (a convex cone with
`relaxation_scale`). -/
theorem convex_relaxation (γ : ℝ → ℝ) (L : ℝ) :
    Convex ℝ {v : ℝ × ℝ × ℝ | RelaxationBound γ L v.1 v.2.1 v.2.2} := by
  intro v hv w hw s t hs ht hst
  have e : s = 1 - t := by linarith
  subst e
  have h := relaxation_combine hv hw ⟨ht, by linarith⟩
  simpa only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] using h

/-- **Interpolation at a fixed penalty.** -/
theorem relaxation_interpolate {a₀ a₁ b k₀ k₁ s : ℝ} (relax₀ : RelaxationBound γ L a₀ b k₀)
    (relax₁ : RelaxationBound γ L a₁ b k₁) (hs : s ∈ Icc (0 : ℝ) 1) :
    RelaxationBound γ L ((1 - s) * a₀ + s * a₁) b ((1 - s) * k₀ + s * k₁) := by
  have h := relaxation_combine relax₀ relax₁ hs
  rwa [show (1 - s) * b + s * b = b by ring] at h

/-- **Interpolation of similarity bounds.** Between two certified nodes the chord is certified. -/
theorem similarity_interpolate {z₀ z₁ κ₀ κ₁ s : ℝ} (node₀ : SimilarityBound γ L z₀ κ₀)
    (node₁ : SimilarityBound γ L z₁ κ₁) (hs : s ∈ Icc (0 : ℝ) 1) :
    SimilarityBound γ L ((1 - s) * z₀ + s * z₁) ((1 - s) * κ₀ + s * κ₁) :=
  relaxation_interpolate node₀ node₁ hs

/-! ### The least rate -/

/-- The paired norm bound as a relaxation: `a² C ≤ 4 a*²`, `0 < a*`, `0 ≤ b`, `a* ≤ k`. -/
theorem relaxation_of_norm (hL : 0 ≤ L) (hγ : ContinuousOn γ (Icc 0 L)) {C a b k astar : ℝ}
    (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hstar : 0 < astar)
    (hnorm : a ^ 2 * C ≤ 4 * astar ^ 2) (hb : 0 ≤ b) (hk : astar ≤ k) :
    RelaxationBound γ L a b k := by
  intro f
  have bound := shear_abs_le hL hγ hC hstar hnorm (f.continuousOn hL)
  have slope := mul_nonneg hb (phaseNorm_nonneg hL f.slope)
  have value := mul_le_mul_of_nonneg_right hk (phaseNorm_nonneg hL f.value)
  linarith

/-- A similarity bound exists at every `z`. -/
theorem similarity_exists (hL : 0 ≤ L) (hγ : ContinuousOn γ (Icc 0 L)) (z : ℝ) :
    ∃ κ, SimilarityBound γ L z κ := by
  set C := ∫ x in (0 : ℝ)..L, x * γ x ^ 2
  have C0 : 0 ≤ C := intervalIntegral.integral_nonneg hL fun x hx => mul_nonneg hx.1 (sq_nonneg _)
  refine ⟨|z| * (C + 1) / 2 + 1, relaxation_of_norm hL hγ le_rfl (by positivity) ?_ zero_le_one
    le_rfl⟩
  have : C ≤ (C + 1) ^ 2 := by nlinarith
  have sq : z ^ 2 * C ≤ z ^ 2 * (C + 1) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg z)
  have abs0 := abs_nonneg z
  have : z ^ 2 * (C + 1) ^ 2 = (|z| * (C + 1)) ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [mul_nonneg abs0 (by linarith : (0 : ℝ) ≤ C + 1)]

/-- The least rate of the similarity bound at `z`. -/
def relaxationTop (γ : ℝ → ℝ) (L z : ℝ) : ℝ := sInf {κ | SimilarityBound γ L z κ}

/-- **The least rate is attained.** On `0 < L` with `γ` continuous, the similarity bound holds at
`κ` exactly when `relaxationTop γ L z ≤ κ`. -/
theorem similarity_iff_top (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L)) (z κ : ℝ) :
    SimilarityBound γ L z κ ↔ relaxationTop γ L z ≤ κ := by
  have nonempty : {κ | SimilarityBound γ L z κ}.Nonempty := similarity_exists hL.le hγ z
  have below : BddBelow {κ | SimilarityBound γ L z κ} :=
    ⟨0, fun κ hκ => rate_nonneg_of_relaxation hL hκ⟩
  have attained : SimilarityBound γ L z (relaxationTop γ L z) := by
    intro f
    have Q0 : 0 ≤ phaseNorm L f.value := phaseNorm_nonneg hL.le _
    rcases Q0.eq_or_lt with hQ | hQ
    · obtain ⟨κ, hκ⟩ := nonempty
      have := hκ f
      rw [← hQ] at this ⊢
      linarith
    · have least : (|z * shearPair γ L f.value f.value| - 1 * phaseNorm L f.slope) /
          phaseNorm L f.value ≤ relaxationTop γ L z := by
        refine le_csInf nonempty fun κ hκ => ?_
        rw [div_le_iff₀ hQ]
        linarith [hκ f]
      rw [div_le_iff₀ hQ] at least
      linarith
  constructor
  · exact fun h => csInf_le below h
  · intro h f
    have := attained f
    have := mul_le_mul_of_nonneg_right h (phaseNorm_nonneg hL.le f.value)
    linarith

/-- The least rate is a similarity bound. -/
theorem similarity_top (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L)) (z : ℝ) :
    SimilarityBound γ L z (relaxationTop γ L z) :=
  (similarity_iff_top hL hγ z _).2 le_rfl

/-- **The least rate is convex.** -/
theorem relaxationTop_convex (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L)) :
    ConvexOn ℝ univ (relaxationTop γ L) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have e : s = 1 - t := by linarith
  subst e
  have h := similarity_interpolate (similarity_top hL hγ x) (similarity_top hL hγ y)
    ⟨ht, by linarith⟩
  exact (similarity_iff_top hL hγ _ _).1 (by simpa only [smul_eq_mul] using h)

/-- The least rate is even. -/
theorem relaxationTop_neg (z : ℝ) : relaxationTop γ L (-z) = relaxationTop γ L z := by
  unfold relaxationTop SimilarityBound
  simp only [relaxation_neg]

/-- The least rate vanishes at `z = 0`. -/
theorem relaxationTop_zero (hL : 0 < L) (hγ : ContinuousOn γ (Icc 0 L)) :
    relaxationTop γ L 0 = 0 :=
  le_antisymm ((similarity_iff_top hL hγ 0 0).1 (relaxation_zero hL.le zero_le_one le_rfl))
    (rate_nonneg_of_relaxation hL (similarity_top hL hγ 0))

/-! ### Nodes -/

/-- **A node of the atlas.** On the mesh of width `1/5` (`N = 80`, `L = 16`), the moment premise,
the enclosure rows of `assembly.rs` at `a = z`, `d = t1 = 1` (`b = 1`), an accepted
definiteness row, the norm row `z² C ≤ 4 a*²` and the node tail rows `a* < 150`,
`(K + a*)² ≤ (K - λ) (150 - a*)` give the similarity bound at `(z, K)`. The tail rows are
`TailRow λ K a* 1 (1/150)`. -/
theorem similarity_of_node {N : ℕ} {z lam K astar C : ℝ} {cert : Certificate}
    {lo hi : ℕ → ℕ → ℝ} (hw : width N L = 1 / 5) (hγ : ContinuousOn γ (Icc 0 L))
    (hC : ∫ x in (0 : ℝ)..L, x * γ x ^ 2 ≤ C) (hmoment : MomentPremise γ N L lo hi)
    (rows : EnclosureRows N cert lo hi lam z 1 1) (hz : 0 ≤ z) (hcheck : cert.Checks (N + 1))
    (hstar : 0 < astar) (hnorm : z ^ 2 * C ≤ 4 * astar ^ 2) (margin : astar < 150)
    (tail : (K + astar) ^ 2 ≤ (K - lam) * (150 - astar)) : SimilarityBound γ L z K := by
  have row : TailRow lam K astar 1 (1 / 150) :=
    ⟨by linarith, by nlinarith⟩
  intro f
  exact scalar_relaxation_of_rows hw hγ hC hstar hnorm le_rfl hmoment rows one_pos hz
    (by norm_num) hcheck row f

/-! ### The atlas -/

/-- **A similarity atlas.** Nodes `(z j, K j)`, `j ≤ n`, each a similarity bound, with strictly
increasing `z`. -/
structure SimilarityAtlas (γ : ℝ → ℝ) (L : ℝ) (n : ℕ) (z K : ℕ → ℝ) : Prop where
  nodes : ∀ j ≤ n, SimilarityBound γ L (z j) (K j)
  ordered : ∀ j < n, z j < z (j + 1)

/-- **A cell between two nodes.** With `0 < b`, the bracket `b z₀ ≤ a ≤ b z₁` and the
interpolation row `(b z₁ - a) K₀ + (a - b z₀) K₁ ≤ (z₁ - z₀) k`, the similarity bounds at
`(z₀, K₀)` and `(z₁, K₁)` give the relaxation at `(a, b, k)`. -/
theorem relaxation_of_bracket (hL : 0 ≤ L) {z₀ z₁ K₀ K₁ a b k : ℝ}
    (node₀ : SimilarityBound γ L z₀ K₀) (node₁ : SimilarityBound γ L z₁ K₁) (order : z₀ < z₁)
    (hb : 0 < b) (lower : b * z₀ ≤ a) (upper : a ≤ b * z₁)
    (row : (b * z₁ - a) * K₀ + (a - b * z₀) * K₁ ≤ (z₁ - z₀) * k) :
    RelaxationBound γ L a b k := by
  have gap : 0 < z₁ - z₀ := sub_pos.2 order
  set s := (a / b - z₀) / (z₁ - z₀) with hs
  have s0 : 0 ≤ s := div_nonneg (sub_nonneg.2 (by rw [le_div_iff₀ hb]; linarith)) gap.le
  have s1 : s ≤ 1 := by
    rw [hs, div_le_one gap]
    have : a / b ≤ z₁ := by rw [div_le_iff₀ hb]; linarith
    linarith
  have point : (1 - s) * z₀ + s * z₁ = a / b := by
    rw [hs]
    field_simp
    ring
  have chord := similarity_interpolate node₀ node₁ ⟨s0, s1⟩
  rw [point] at chord
  have back : SimilarityBound γ L (a / b) (b * ((1 - s) * K₀ + s * K₁) / b) := by
    rwa [mul_div_cancel_left₀ _ hb.ne']
  have cell := (relaxation_iff_similarity (γ := γ) (L := L) (a := a)
    (k := b * ((1 - s) * K₀ + s * K₁)) hb).2 back
  refine relaxation_mono hL cell le_rfl le_rfl ?_
  have e : b * ((1 - s) * K₀ + s * K₁) =
      ((b * z₁ - a) * K₀ + (a - b * z₀) * K₁) / (z₁ - z₀) := by
    rw [hs]
    field_simp
    ring
  rw [e, div_le_iff₀ gap]
  linarith

/-- **A cell of the atlas, in cell words.** For a cell with amplitude `a1`, budget `d` and right
endpoint `t1`, `0 < d`, `0 < t1`, the bracket `z j d ≤ a1 t1 ≤ z (j + 1) d` and the
interpolation row
`z (j + 1) d K j + a1 t1 K (j + 1) + z j t1 k ≤ z (j + 1) t1 k + a1 t1 K j + z j d K (j + 1)`
give the relaxation at `(a1, d / t1, k)`. -/
theorem relaxation_of_atlas (hL : 0 ≤ L) {n : ℕ} {z K : ℕ → ℝ}
    (atlas : SimilarityAtlas γ L n z K) {j : ℕ} (hj : j < n) {a1 d t1 k : ℝ} (hd : 0 < d)
    (ht : 0 < t1) (lower : z j * d ≤ a1 * t1) (upper : a1 * t1 ≤ z (j + 1) * d)
    (row : z (j + 1) * d * K j + a1 * t1 * K (j + 1) + z j * t1 * k ≤
      z (j + 1) * t1 * k + a1 * t1 * K j + z j * d * K (j + 1)) :
    RelaxationBound γ L a1 (d / t1) k := by
  have hb : 0 < d / t1 := div_pos hd ht
  refine relaxation_of_bracket hL (atlas.nodes j hj.le) (atlas.nodes (j + 1) hj)
    (atlas.ordered j hj) hb ?_ ?_ ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ ht]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
  · have e : ((d / t1) * z (j + 1) - a1) * K j + (a1 - (d / t1) * z j) * K (j + 1) =
        (z (j + 1) * d * K j + a1 * t1 * K (j + 1) - a1 * t1 * K j - z j * d * K (j + 1)) / t1 := by
      field_simp
      ring
    rw [e, div_le_iff₀ ht]
    linarith

/-! ### The cell -/

section Cell

open FreeSurfaceVertical FreeSurfaceModeFamily FreeSurfaceModeStateSpace DriftLoad DriftPort
open DriftRows DriftSharpPort
open FreeSurfaceHilbertTimeRegularization (timeMeasure)

variable (p : Point) (k : Frequency)

/-- **The atlas cell.** The layer and kinetic rows of a cell, the far moment of the profile, an
atlas with the cell's bracket and interpolation rows and a slice at almost every time of the
cell, with the kernel and surface premises, give the checked cell of share `d (1 + θ) + e2` at
the rate word `κ`: no matrix is read for the cell. -/
theorem atlas_cellPort {n : ℕ} {z K : ℕ → ℝ} {j : ℕ} {T a1 t1 kRelax r d θ δ₁ S₁ e2 Km D Tw J Cw
      s kJet kLift kSurface kSmall κ g t0 : ℝ} {c : ℝ → DriftCoefficients}
    (duration : t1 - t0 = D)
    (rows : KineticLayerRows p k 16 T a1 (d / t1) kRelax r d θ δ₁ S₁ e2 Km D Tw J Cw s kJet kLift
      kSurface kSmall κ g)
    (far : ∀ X, 16 ≤ X → ∫ x in (16 : ℝ)..X, x * γ x ^ 2 ≤ T)
    (atlas : SimilarityAtlas γ 16 n z K) (hj : j < n) (hd : 0 < d) (ht : 0 < t1)
    (lower : z j * d ≤ a1 * t1) (upper : a1 * t1 ≤ z (j + 1) * d)
    (row : z (j + 1) * d * K j + a1 * t1 * K (j + 1) + z j * t1 * kRelax ≤
      z (j + 1) * t1 * kRelax + a1 * t1 * K j + z j * d * K (j + 1))
    (slices : ∀ᵐ t ∂timeMeasure t0 t1, SharpSlice p (shear (c t)) γ δ₁ S₁)
    (jetWord : ∀ᵐ t ∂timeMeasure t0 t1, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure t0 t1, liftNorm p k (lift (c t)) ≤ Cw)
    (surfaceWord : ∀ᵐ t ∂timeMeasure t0 t1, |surface (c t)| ≤ s) :
    CellPort p k c t0 t1 (d * (1 + θ) + e2) κ g :=
  kinetic_cellPort_of_relaxation p k duration rows far
    (relaxation_of_atlas (by norm_num) atlas hj hd ht lower upper row) slices jetWord liftWord
    surfaceWord

end Cell

end

end Navier.Semantics.DriftRelaxationAtlas

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxation_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxation_scale

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxation_iff_similarity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxation_iff_similarity

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxation_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxation_mono

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.convex_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.convex_relaxation

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxation_interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxation_interpolate

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.similarity_iff_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.similarity_iff_top

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxationTop_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxationTop_convex

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxation_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxation_of_norm

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.similarity_of_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.similarity_of_node

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxation_of_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxation_of_bracket

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.relaxation_of_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.relaxation_of_atlas

/-- info: 'Navier.Semantics.DriftRelaxationAtlas.atlas_cellPort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxationAtlas.atlas_cellPort
