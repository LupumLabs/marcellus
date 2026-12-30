import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRatio

/-! # Polynomial area for every bounded pair of affine ratios

On a nonneutral array there is no identically critical line. At a
regular value of any ratio pair, the common level lies on a line.
The exceptional values are null by planar Sard applied to each chart.
All constants are independent of the affine coefficients.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPencil

open RaySurface RayAtlas RayIntegral RayVolume RayPanels RayPartition RayRatio
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}
  {R : Test} {a : Plane}

theorem regular (A : Atlas S) (ok : ∀ x ∈ S, Legal R x) :
    ∀ᵐ a : Plane ∂volume, ∀ x ∈ S, probe R x = a →
      Function.Surjective (fderiv ℝ (probe R) x) := by
  have diff (x) (hx : x ∈ S) := RayRatio.regular (ok x hx)
  filter_upwards [ae_all_iff.mpr fun j => sard (smooth A diff j)] with a good
  intro x hx eq
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.cover.symm ▸ hx)
  have ch := A.charts j
  have same := ch.inverse x hj
  have nz := good j _ (mem_image_of_mem (A.proj j) hj)
    (by rw [Function.comp_apply,same,eq])
  have d := ((show ContDiffAt ℝ 1 (probe R) (A.param j (A.proj j x)) by
    rw [same]; exact diff x hx).differentiableAt one_ne_zero).hasFDerivAt
  rw [(d.comp _ ((ch.smooth x hj).differentiableAt one_ne_zero).hasFDerivAt).fderiv,
    same] at nz
  intro v
  obtain ⟨u,hu⟩ := ((det_ne_iff_bijective _).mp nz).2 v
  exact ⟨_,hu⟩

theorem count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (crit : ∀ x ∈ S, Discriminant.critical p q x) (legal : ∀ x ∈ S, Legal R x)
    (good : ∀ x ∈ S, probe R x = a → Function.Surjective (fderiv ℝ (probe R) x)) :
    number S (probe R) a ≤ (RayLines.cost n : ℝ≥0∞) := by
  let U := S ∩ probe R ⁻¹' {a}
  rcases U.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [number,show S ∩ probe R ⁻¹' {a} = ∅ from e]
  obtain ⟨w,nz,cover⟩ := line (legal x hx.1) (good x hx.1 hx.2)
  let L (t : ℝ) := x + t • w
  let Z := {t | Discriminant.critical p q (L t)}
  have sub : U ⊆ L '' Z := by
    intro y hy
    obtain ⟨t,same⟩ := cover y (legal y hy.1)
      ((show probe R y = a from hy.2).trans (show probe R x = a from hx.2).symm)
    refine ⟨t,?_,same⟩
    change Discriminant.critical p q (L t)
    rw [show L t = y from same]
    exact crit y hy.1
  obtain ⟨fin,bd⟩ := Discriminant.count_line hp hq mass x nz
  have bound : Z.encard ≤ RayLines.cost n := by
    rw [← fin.cast_ncard_eq]
    exact Nat.cast_le.mpr bd
  have le := (encard_mono sub).trans ((encard_image_le _ _).trans bound)
  simpa [number,U] using ENat.toENNReal_mono le

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (crit : ∀ x ∈ S, Discriminant.critical p q x) (legal : ∀ x ∈ S, Legal R x)
    (A : Atlas S) : area A (probe R) 1 ≤ 4 * RayLines.cost n := by
  have diff (x) (hx : x ∈ S) := RayRatio.regular (legal x hx)
  rw [← formula A diff measurable_one]
  let f := fun _ : Plane => (RayLines.cost n : ℝ≥0∞)
  apply le_trans (b := ∫⁻ a, RayLines.box.indicator f a)
  · apply lintegral_mono_ae
    filter_upwards [regular A legal] with a good
    simp only [Pi.one_apply,mul_one]
    by_cases inside : a ∈ RayLines.box
    · rw [indicator_of_mem inside]
      exact count hp hq mass crit legal good
    have empty : S ∩ probe R ⁻¹' {a} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,eq⟩
      have e : probe R x ∈ RayLines.box :=
        ⟨abs_le.mp (legal x hx).1.2,abs_le.mp (legal x hx).2.2⟩
      exact inside ((show probe R x = a from eq) ▸ e)
    simp [number,empty]
  unfold RayLines.box f
  rw [lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Icc),
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  norm_num
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPencil
