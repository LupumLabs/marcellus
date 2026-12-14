import Max.Hypotheses.Electrostatics.AffineLayer
import Max.Hypotheses.Electrostatics.Diameter
import Mathlib.Geometry.Euclidean.PerpBisector

/-! # The cost of a line of exceptional equilibria on a sphere

Each occupied height has at least two positive and two negative charges.
A spanning configuration needs at least two heights.
-/

namespace Max.Hypotheses.Electrostatics.Diameter.Shell

open Set AffineSubspace

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Shell ι V} {q : ι → ℝ} [Fintype ι]

private theorem Balanced.dist_sum (hb : S.Balanced q) {h : ℝ} (hh : h ∈ S.levels) (x : V) :
    ∑ i ∈ S.layer h, q i * dist (S.p i) x ^ 2 = 0 := by
  have term (i : ι) : q i * dist (S.p i) x ^ 2 =
      q i * (S.R ^ 2 + ‖x‖ ^ 2) - 2 * inner ℝ (q i • S.p i) x := by
    rw [dist_eq_norm, norm_sub_sq_real, S.radius, real_inner_smul_left]
    ring
  simp only [term, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← sum_inner, (hb h hh).1, (hb h hh).2, inner_zero_left, zero_mul, mul_zero, sub_zero]

private theorem layer_nonempty {h : ℝ} (hh : h ∈ S.levels) : (S.layer h).Nonempty := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

theorem Balanced.two_positive (hb : S.Balanced q) (hp : Function.Injective S.p)
    (hq : ∀ i, q i ≠ 0) {h : ℝ} (hh : h ∈ S.levels) :
    1 < ((S.layer h).filter fun i => 0 < q i).card := by
  exact AffineLayer.two_positive (layer_nonempty hh) hp hq (hb h hh).1 (hb.dist_sum hh)

theorem Balanced.four_per_layer (hb : S.Balanced q) (hp : Function.Injective S.p)
    (hq : ∀ i, q i ≠ 0) {h : ℝ} (hh : h ∈ S.levels) : 4 ≤ (S.layer h).card := by
  exact AffineLayer.four_le (layer_nonempty hh) hp hq (hb h hh).1 (hb.dist_sum hh)

theorem Balanced.size (hb : S.Balanced q) (hp : Function.Injective S.p)
    (hq : ∀ i, q i ≠ 0) : 4 * S.levels.card ≤ Fintype.card ι := by
  have count := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (fun i _ => S.height_mem i) (fun _ => (1 : ℕ))
  calc
    4 * S.levels.card = ∑ _ ∈ S.levels, 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ h ∈ S.levels, (S.layer h).card :=
      Finset.sum_le_sum fun _ hh => hb.four_per_layer hp hq hh
    _ = Fintype.card ι := by simpa [layer] using count

theorem Balanced.axis (hb : S.Balanced q) (hp : Function.Injective S.p)
    (hq : ∀ i, q i ≠ 0) (t : ℝ) : Exceptional S.p q (t • S.e) := by
  apply hb.exceptional
  intro i he
  have count := hb.four_per_layer hp hq (S.height_mem i)
  have same (j) (hj : j ∈ S.layer (S.height i)) : j = i := by
    apply hp
    have d := S.dist_sq t j
    rw [(Finset.mem_filter.mp hj).2, ← S.dist_sq t i, he, dist_self] at d
    exact (dist_eq_zero.mp ((sq_eq_sq₀ dist_nonneg le_rfl).mp d)).symm
  have small := Finset.card_le_one.mpr fun j hj k hk => (same j hj).trans (same k hk).symm
  omega

/-- A single height puts all sites on a perpendicular bisector. -/
theorem two_levels [Nonempty ι] (span : affineSpan ℝ (Set.range S.p) = ⊤) :
    1 < S.levels.card := by
  by_contra! small
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  let h := S.height j
  let x := (h - 1) • S.e
  let y := (h + 1) • S.e
  have incl : affineSpan ℝ (Set.range S.p) ≤ perpBisector x y := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    apply mem_perpBisector_iff_dist_eq'.mpr
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    have hi : S.height i = h := Finset.card_le_one.mp small _ (S.height_mem i) _ (S.height_mem j)
    rw [S.dist_sq, S.dist_sq, hi]
    unfold quad
    ring
  rw [span] at incl
  have eq := left_mem_perpBisector.mp (incl (mem_top ℝ V x))
  have unit : S.e ≠ 0 := norm_pos_iff.mp (by rw [S.unit]; norm_num)
  have bad : h - 1 = h + 1 := smul_left_injective ℝ unit eq
  linarith

theorem eight_le_of_samples [Nonempty ι] (hp : Function.Injective S.p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range S.p) = ⊤)
    {n : ℕ} (size : S.levels.card = n) (z : Fin n → ℝ)
    (inc : StrictMono z) (inside : ∀ j, z j ∈ Icc (-S.R) S.R)
    (zeros : ∀ j, Exceptional S.p q (z j • S.e)) : 8 ≤ Fintype.card ι := by
  have bound := (balanced_of_samples size z inc inside zeros).size hp hq
  have levels := two_levels span
  omega

end Max.Hypotheses.Electrostatics.Diameter.Shell
