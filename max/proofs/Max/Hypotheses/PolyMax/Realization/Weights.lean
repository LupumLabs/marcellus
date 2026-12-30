import Max.Hypotheses.PolyMax.Realization.Compression
import Max.Hypotheses.PolyMax.Realization.Expansion
import Max.Hypotheses.PolyMax.Realization.Modes
import Max.Hypotheses.Electrostatics.NestedJet
import Max.Hypotheses.Electrostatics.SpherePaddingArea

/-! # Positive strengths on a fixed quadratic number of sites

Mix the modes into a sufficiently large positive area rule, then apply
one linear compression to every coefficient. A final higher-order term
makes even the compressed zero weights strictly positive.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics SpherePolynomial Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D N : ℕ}

def coefficient (D : ℕ) (t : ℝ) (k : ℕ) :=
  t ^ HarmonicJet.triangle (D-k) / factor k

def mix (D : ℕ) (t B : ℝ) (w : Fin N → ℝ) (v : ℕ → Fin N → ℝ) (s : ℝ) :=
  B • w + ∑ k ∈ Icc 2 D, (s^(D-k) * coefficient D t k) • v k

theorem positive_mix {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (v : ℕ → Fin N → ℝ) (D : ℕ) (t : ℝ) :
    ∃ B : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, 0 < mix D t B w v s i := by
  have h : ∀ᶠ B in atTop, ∀ i, -(mix D t 0 w v 0 i) / w i < B :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨B, hB⟩ := h.exists
  refine ⟨B, eventually_all.mpr fun i => ?_⟩
  have pos : 0 < mix D t B w v 0 i := by
    have a := (div_lt_iff₀ (hw i)).mp (hB i)
    simp only [mix, zero_smul, Pi.zero_apply, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a ⊢
    linarith
  have hc : Continuous (fun s : ℝ => mix D t B w v s i) := by
    unfold mix
    fun_prop
  exact (hc.continuousAt.eventually (lt_mem_nhds pos)).filter_mono nhdsWithin_le_nhds

private theorem mix_map {m : ℕ} (A : (Fin m → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (w : Fin m → ℝ) (v : ℕ → Fin m → ℝ) (D : ℕ) (t B s : ℝ) :
    A (mix D t B w v s) = mix D t B (A w) (fun k => A (v k)) s := by
  simp [mix, map_sum]

/-- A zero background mass turns off the spherical area term. The
signed mode coefficients are independent of that choice. -/
structure Family (D N : ℕ) (t : ℝ) where
  p : Fin N → Space
  inj : Function.Injective p
  unit : ∀ i, ‖p i‖ = 1
  w : Fin N → ℝ
  v : ℕ → Fin N → ℝ
  cancels : ∀ k ∈ Icc 2 D, Cancels p (v k) k
  mode : ∀ k ∈ Icc 2 D, ∀ x : Space,
    ∑ i, v k i * ⟪x,p i⟫^k = HarmonicJet.piece k (fun j => x j)
  mass : ℝ
  area : mass ≠ 0 → Area p w D

def Family.Nonnegative {t : ℝ} (F : Family D N t) : Prop :=
  ∃ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ mix D t F.mass F.w F.v s i

/-- Compress the positive mixture along a set of scales accumulating at zero. -/
theorem family (t : ℝ) (size : (D+1)^2 ≤ N) : ∃ F : Family D N t, F.Nonnegative := by
  let m := max N ((D+1)^2 + (D+1)^2)
  obtain ⟨p, inj, unit, _, grid, w, pos, _, area⟩ :=
    exists_area_quadrature_exact (EuclideanSpace.basisFun (Fin 3) ℝ)
      (le_refl D) (le_max_right N _)
  have modes (k : ℕ) (hk : k ∈ Icc 2 D) :=
    exists_mode grid (mem_Icc.mp hk).2
  choose! v zero value using modes
  obtain ⟨B, hB⟩ := positive_mix pos v D t
  obtain ⟨u, A, hu, un, preserve, good⟩ :=
    compress inj unit size (le_max_left N _) _ hB
  have powers (b : Fin m → ℝ) (x : Space) (k : ℕ) (hk : k ≤ D) :
      ∑ i, A b i * ⟪x,u i⟫^k = ∑ i, b i * ⟪x,p i⟫^k := by
    have mem := height_mem x (P := Polynomial.X ^ k) (by simpa using hk : _ ≤ D)
    simpa using preserve b _ mem
  refine ⟨⟨u, hu, un, A w, fun k => A (v k), ?_, ?_, B,
    fun _ f h => (preserve w f h).trans (area f h)⟩, ?_⟩
  · intro k hk x j hj
    exact (powers _ _ _ (hj.le.trans (mem_Icc.mp hk).2)).trans (zero k hk x j hj)
  · intro k hk x
    exact (powers _ _ _ (mem_Icc.mp hk).2).trans (value k hk x)
  · simpa only [Family.Nonnegative, mix_map] using good

namespace Family

variable {t : ℝ} (F : Family D N t)

def charges (s : ℝ) : Fin N → ℝ :=
  fun i => mix D t F.mass F.w F.v s i + s^(D+1)

theorem charges_positive (good : F.Nonnegative) : ∃ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, 0 < F.charges s i := by
  apply (good.and_eventually self_mem_nhdsWithin).mono
  exact fun s hs i => add_pos_of_nonneg_of_pos (hs.1 i) (pow_pos (show 0 < s from hs.2) _)

end Family
end
end Max.Hypotheses.PolyMax.Realization
