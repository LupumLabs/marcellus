import Max.Hypotheses.Electrostatics.SixClassification
import Max.Hypotheses.Electrostatics.SixScalar
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The two symmetries of a six-site support

Parallel chords give reflection in a plane through the sphere center.
Otherwise the chords meet at the center of a sphere orthogonal to the
support sphere. Inversion exchanges partners and rescales their charges.
-/

namespace Max.Hypotheses.Electrostatics

open EuclideanGeometry

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {σ : ι → ι} {c : V}

namespace SixPairing

def Reflected (p : ι → V) (q : ι → ℝ) (σ : ι → ι) (c : V) : Prop :=
  ∃ n : V, n ≠ 0 ∧ ∀ i, q (σ i) = -q i ∧
    p (σ i) - c = (ℝ ∙ n)ᗮ.reflection (p i - c) ∧
    ∀ x, q (σ i) * dist x (p i) = -q i * dist x (p (σ i)) ↔ inner ℝ (x - c) n = 0

def Inverted (p : ι → V) (q : ι → ℝ) (σ : ι → ι) (c : V) : Prop :=
  ∃ o : V, ∃ R : ℝ, 0 < R ∧ ∀ i, dist c o ^ 2 = dist c (p i) ^ 2 + R ^ 2 ∧
    p (σ i) = inversion o R (p i) ∧ q (σ i) * dist (p i) o = -q i * R ∧
    ∀ x, q (σ i) * dist x (p i) = -q i * dist x (p (σ i)) ↔ dist x o = R

private theorem mirror (hc : Center p c) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (ne : ∀ i, σ i ≠ i) (hs : ∀ i, q i * q (σ i) < 0)
    {k : ι} {a : ι → ℝ} (dir : ∀ i, chord p q σ i = a i • chord p q σ k)
    (parallel : (chord p q σ k).1 = 0) : Reflected p q σ c := by
  let n := p k - p (σ k)
  have charge (i) : q (σ i) = -q i := by
    have zero := congrArg Prod.fst (dir i)
    rw [Prod.smul_fst, parallel, smul_zero] at zero
    have sq : q (σ i) ^ 2 = q i ^ 2 := by simpa [chord, sub_eq_zero] using zero
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left
    intro e
    have h := hs i
    rw [e] at h
    exact (mul_self_nonneg _).not_gt h
  refine ⟨n, sub_ne_zero.mpr (hp.ne (ne k).symm), fun i => ⟨charge i, ?_⟩⟩
  have nz : a i ≠ 0 := fun e => chord_ne ne hp hq i (by rw [dir i, e, zero_smul])
  let b := (q i ^ 2)⁻¹ * (a i * q k ^ 2)
  have bn : b ≠ 0 := by
    unfold b
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (hq _)))
      (mul_ne_zero nz (pow_ne_zero _ (hq _)))
  have delta : b • n = p i - p (σ i) := by
    have h := congrArg Prod.snd (dir i)
    simp only [chord, Prod.snd_sub, Prod.smul_snd, charge, neg_sq, ← smul_sub] at h
    unfold b n
    rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ (pow_ne_zero 2 (hq _))]
  constructor
  · have r : ‖p i - c‖ = ‖p (σ i) - c‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm _ c, dist_comm _ c, hc i (σ i)]
    have span : ℝ ∙ n = ℝ ∙ (p i - c - (p (σ i) - c)) := by
      rw [sub_sub_sub_cancel_right]
      exact Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 b bn, delta⟩
    simpa only [span] using (Submodule.reflection_sub r).symm
  intro x
  rw [charge, mul_right_inj' (neg_ne_zero.mpr (hq _))]
  constructor
  · intro eq
    have h := inner_vsub_vsub_of_dist_eq_of_dist_eq
      (show dist (p (σ i)) c = dist (p i) c by
        rw [dist_comm _ c, dist_comm _ c, hc (σ i) i])
      (show dist (p (σ i)) x = dist (p i) x by rw [dist_comm _ x, dist_comm _ x, eq])
    rw [vsub_eq_sub, vsub_eq_sub, ← delta, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left bn
  intro h
  have e : inner ℝ (x - c) (p i - p (σ i)) = 0 := by rw [← delta, real_inner_smul_right, h, mul_zero]
  rw [inner_sub_right, sub_eq_zero] at e
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    ← sub_add_sub_cancel x c (p i), ← sub_add_sub_cancel x c (p (σ i)),
    norm_add_sq_real, norm_add_sq_real, inner_sub_right, inner_sub_right, e,
    ← dist_eq_norm c (p i), ← dist_eq_norm c (p (σ i)), hc i (σ i)]

private theorem inversion_case (hc : Center p c) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (ne : ∀ i, σ i ≠ i) (hs : ∀ i, q i * q (σ i) < 0)
    {k : ι} {a : ι → ℝ} (dir : ∀ i, chord p q σ i = a i • chord p q σ k)
    (finite : (chord p q σ k).1 ≠ 0) : Inverted p q σ c := by
  let z := chord p q σ k
  let o := z.1⁻¹ • z.2
  let t (i) := -q (σ i) / q i
  have pos (i) : 0 < t i := by
    rcases mul_neg_iff.mp (hs i) with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact div_pos (neg_pos.mpr hj) hi
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hj) hi
  have diff (i) : 1 - t i ^ 2 ≠ 0 := by
    have nz : a i ≠ 0 := fun e => chord_ne ne hp hq i (by rw [dir i, e, zero_smul])
    have n : (chord p q σ i).1 ≠ 0 := by
      rw [dir i, Prod.smul_fst, smul_eq_mul]
      exact mul_ne_zero nz finite
    intro e
    apply n
    unfold t at e
    rw [div_pow, neg_sq] at e
    field_simp [hq] at e
    simp only [chord, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one]
    linear_combination -e
  have delta (i) : p (σ i) - o = t i ^ 2 • (p i - o) := by
    have h : (chord p q σ i).1 • o = (chord p q σ i).2 := by
      rw [dir i, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul]
      exact congrArg (fun v => a i • v) (smul_inv_smul₀ finite z.2)
    simp only [chord, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one, sub_smul] at h
    apply smul_right_injective V (pow_ne_zero 2 (hq i))
    dsimp only
    unfold t
    rw [smul_smul, div_pow, neg_sq, mul_div_cancel₀ _ (pow_ne_zero 2 (hq i)),
      smul_sub, smul_sub]
    rw [sub_eq_sub_iff_add_eq_add, add_comm]
    exact sub_eq_sub_iff_add_eq_add.mp h
  have away (i) : p i ≠ o := by
    intro e
    have d := delta i
    rw [e, sub_self, smul_zero, sub_eq_zero] at d
    exact ne i (hp (d.trans e.symm))
  have identity (i) (x : V) :
      dist x (p (σ i)) ^ 2 - t i ^ 2 * dist x (p i) ^ 2 =
        (1 - t i ^ 2) * (dist x o ^ 2 - (t i * dist (p i) o) ^ 2) := by
    rw [dist_comm x (p (σ i)), dist_comm x (p i), dist_comm x o]
    simp only [dist_eq_norm]
    rw [← sub_add_sub_cancel (p (σ i)) o x, ← sub_add_sub_cancel (p i) o x,
      delta, norm_add_sq_real, norm_add_sq_real, real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  have radius (i) : dist c o ^ 2 = dist c (p i) ^ 2 + (t i * dist (p i) o) ^ 2 := by
    have h := identity i c
    rw [hc (σ i) i] at h
    apply mul_left_cancel₀ (diff i)
    linear_combination -h
  let R := t k * dist (p k) o
  have hR : 0 < R := mul_pos (pos _) (dist_pos.mpr (away _))
  have rad (i) : t i * dist (p i) o = R := by
    apply (sq_eq_sq₀ (mul_pos (pos _) (dist_pos.mpr (away _))).le hR.le).mp
    have h := radius i
    rw [hc i k] at h
    unfold R
    linear_combination radius k - h
  refine ⟨o, R, hR, fun i => ⟨by rw [radius i, rad], ?_, ?_, ?_⟩⟩
  · have e := inversion_vsub_center o R (p i)
    rw [vsub_eq_sub, vsub_eq_sub, ← rad i, mul_div_cancel_right₀ _ (dist_ne_zero.mpr (away i))] at e
    rw [rad i] at e
    exact sub_left_injective ((delta i).trans e.symm)
  · rw [← rad i]
    unfold t
    field_simp [hq]
  intro x
  have eq : q (σ i) * dist x (p i) = -q i * dist x (p (σ i)) ↔
      dist x (p (σ i)) = t i * dist x (p i) := by
    unfold t
    field_simp [hq]
    constructor <;> intro h <;> linear_combination h
  rw [eq, ← sq_eq_sq₀ dist_nonneg (mul_nonneg (pos i).le dist_nonneg), mul_pow,
    ← sub_eq_zero, identity, rad, mul_eq_zero, or_iff_right (diff i), sub_eq_zero,
    sq_eq_sq₀ dist_nonneg hR.le]

variable [Fintype ι]

/-- The first homogeneous coordinate distinguishes the two symmetries. -/
theorem geometry (H : SixPairing p q σ) (size : Fintype.card ι = 6)
    (hc : Center p c) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hs : ∀ i, q i * q (σ i) < 0) : Reflected p q σ c ∨ Inverted p q σ c := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  choose a dir using fun i => H.chord_proportional size hq i k
  by_cases zero : (chord p q σ k).1 = 0
  · exact .inl (mirror hc hp hq H.ne hs dir zero)
  exact .inr (inversion_case hc hp hq H.ne hs dir zero)

end SixPairing

open SixPairing

variable [Fintype ι] [FiniteDimensional ℝ V]

/-- For six distinct spanning sites in dimension three with nonzero charges,
infinitude forces one of the two support symmetries. -/
theorem six_geometry (size : Fintype.card ι = 6) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {x | Exceptional p q x}) :
    ∃ c σ, Center p c ∧ SixPairing p q σ ∧ (∀ i, q i * q (σ i) < 0) ∧
      (Reflected p q σ c ∨ Inverted p q σ c) := by
  obtain ⟨⟨c, hc⟩, σ, ⟨H, hs⟩, _⟩ := six_classification size dim hp hq span inf
  exact ⟨c, σ, hc, H, hs, H.geometry size hc hp hq hs⟩

/-- With equal magnitudes, reflection and sign reversal are necessary. -/
theorem six_equal_magnitudes (size : Fintype.card ι = 6) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (same : ∀ i j, |q i| = |q j|) (inf : Set.Infinite {x | Exceptional p q x}) :
    ∃ c σ, Center p c ∧ SixPairing p q σ ∧ Reflected p q σ c := by
  obtain ⟨⟨c, hc⟩, σ, ⟨H, hs⟩, _⟩ := six_classification size dim hp hq span inf
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  choose a dir using fun i => H.chord_proportional size hq i k
  refine ⟨c, σ, hc, H, SixPairing.mirror hc hp hq H.ne hs dir ?_⟩
  have eq := congrArg (fun r : ℝ => r ^ 2) (same (σ k) k)
  simpa [chord, sub_eq_zero, sq_abs] using eq

end Max.Hypotheses.Electrostatics
