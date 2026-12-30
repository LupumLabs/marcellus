import Max.Hypotheses.Electrostatics.AffineProbe
import Max.Hypotheses.Electrostatics.InvertedSites
import Max.Hypotheses.Electrostatics.Kelvin
import Max.Hypotheses.Electrostatics.ProfileCancellation
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Module

/-! # Classification of arbitrary exceptional lines

For a line through `o` with unit direction `e`, the squared-distance
polynomial of a site is determined by its height above `o` and its squared
distance to `o`. Infinitely many exceptional samples force separate affine
cancellation on each such level. Two distinct heights are required for
full affine span. At equality the two levels lie on a common sphere.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An affine line, with arbitrary origin and unit direction. -/
def IsLine (S : Set V) : Prop :=
  ∃ o e : V, ‖e‖ = 1 ∧ S = Set.range (fun t : ℝ => o + t • e)

theorem IsLine.range (o : V) {v : V} (hv : v ≠ 0) :
    IsLine (Set.range (fun t : ℝ => o + t • v)) := by
  refine ⟨o, NormedSpace.normalize v, NormedSpace.norm_normalize hv, ?_⟩
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * ‖v‖, by simp only [mul_smul, NormedSpace.norm_smul_normalize]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * ‖v‖⁻¹, by simp only [mul_smul, NormedSpace.normalize]⟩

theorem IsLine.infinite {S : Set V} (hS : IsLine S) : S.Infinite := by
  obtain ⟨o, e, he, rfl⟩ := hS
  have ne : e ≠ 0 := norm_pos_iff.mp (by rw [he]; exact one_pos)
  exact Set.infinite_range_of_injective fun _ _ h =>
    smul_left_injective ℝ ne (add_left_cancel h)

namespace LineProfiles

/-- Distance profiles of all sites relative to any unit speed line. -/
def chart (p : ι → V) (o : V) {e : V} (he : ‖e‖ = 1) : ProfileChart p where
  path t := o + t • e
  den _ := 1
  scale _ := 1
  key i := (inner ℝ e (p i - o), ‖p i - o‖ ^ 2)
  den_pos _ := one_pos
  scale_pos _ := one_pos
  metric t i := by
    rw [dist_eq_norm, show o + t • e - p i = t • e - (p i - o) by module,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, mul_one, sq_abs,
      real_inner_smul_left]
    ring

variable {p : ι → V} {o e : V} {he : ‖e‖ = 1}

theorem dist_sq (p : ι → V) (o : V) (he : ‖e‖ = 1) (t : ℝ) (i : ι) :
    dist (o + t • e) (p i) ^ 2 =
      t ^ 2 - 2 * ((chart p o he).key i).1 * t + ((chart p o he).key i).2 := by
  simpa [chart] using (chart p o he).metric t i

variable [Fintype ι] {q : ι → ℝ}

/-- The physical cancellation criterion, with the original charges. -/
theorem infinite_iff (o : V) (he : ‖e‖ = 1)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    {t : ℝ | Exceptional p q (o + t • e)}.Infinite ↔
      ∀ k ∈ (chart p o he).levels, (∑ i ∈ (chart p o he).layer k, q i) = 0 ∧
        (∑ i ∈ (chart p o he).layer k, q i • p i) = 0 := by
  have coeff (i : ι) : (chart p o he).coeff q i = q i := by simp [ProfileChart.coeff, chart]
  simp_rw [← coeff]
  change _ ↔ (chart p o he).Balanced q
  constructor
  · exact (chart p o he).balanced_of_infinite
  · intro hb
    exact Set.infinite_univ.mono fun t _ => hb.exceptional hp hq t

/-- At each point on the line the sites within a group are equidistant.
Their contributions to the potential sum to zero. -/
theorem potential_eq_zero (hb : (chart p o he).Balanced q) (t : ℝ) :
    Kelvin.potential p q (o + t • e) = 0 := by
  let C := chart p o he
  rw [Kelvin.potential, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (fun i _ => C.key_mem i)]
  apply Finset.sum_eq_zero
  intro k hk
  have charge : ∑ i ∈ C.layer k, q i = 0 := by
    simpa [C, ProfileChart.coeff, chart] using (hb k hk).1
  refine Eq.trans ?_ (show (∑ i ∈ C.layer k, q i) /
    Real.sqrt (t ^ 2 - 2 * k.1 * t + k.2) = 0 by rw [charge, zero_div])
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have key : (chart p o he).key i = k := (Finset.mem_filter.mp hi).2
  rw [← key, ← dist_sq, Real.sqrt_sq dist_nonneg]

theorem four_le (hb : (chart p o he).Balanced q)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {k : ℝ × ℝ} (hk : k ∈ (chart p o he).levels) :
    4 ≤ ((chart p o he).layer k).card := by
  apply hb.four_le hp hq hk
  simpa [ProfileChart.moment, chart] using (hb k hk).1

theorem size (hb : (chart p o he).Balanced q)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    4 * (chart p o he).levels.card ≤ Fintype.card ι := by
  let C := chart p o he
  calc
    _ = ∑ _ ∈ C.levels, 4 := by simp [C, Nat.mul_comm]
    _ ≤ ∑ k ∈ C.levels, (C.layer k).card :=
      Finset.sum_le_sum fun _ hk => four_le hb hp hq hk
    _ = _ := C.count

/-- Full affine span forces at least two distinct heights. -/
theorem two_heights (o : V) (he : ‖e‖ = 1) (span : affineSpan ℝ (Set.range p) = ⊤) :
    ∃ a ∈ (chart p o he).levels, ∃ b ∈ (chart p o he).levels, a.1 ≠ b.1 := by
  obtain ⟨_, i, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  let C := chart p o he
  refine ⟨C.key i, C.key_mem i, ?_⟩
  by_contra! all
  have eq (j : ι) : inner ℝ e (p j) = inner ℝ e (p i) := by
    have h : inner ℝ e (p i - o) = inner ℝ e (p j - o) := all _ (C.key_mem j)
    rw [inner_sub_right, inner_sub_right] at h
    exact (sub_left_inj.mp h).symm
  have hz := (zero_of_constant_inner span eq).1
  rw [hz, norm_zero] at he
  exact zero_ne_one he

/-- At eight sites there are precisely two profiles, each represented
four times, and the support has a center on the exceptional line. -/
theorem equality (hb : (chart p o he).Balanced q)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (card : Fintype.card ι = 8) :
    (chart p o he).levels.card = 2 ∧
      (∀ k ∈ (chart p o he).levels, ((chart p o he).layer k).card = 4) ∧
      ∃ t : ℝ, Center p (o + t • e) := by
  let C := chart p o he
  obtain ⟨a, ha, b, hb', hab⟩ := two_heights o he span
  have ne : a ≠ b := ne_of_apply_ne Prod.fst hab
  have two : C.levels.card = 2 := by
    have lower : 1 < C.levels.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb', ne⟩
    have higher : 4 * C.levels.card ≤ Fintype.card ι := size hb hp hq
    omega
  refine ⟨two, ?_, ?_⟩
  · have total : ∑ k ∈ C.levels, (C.layer k).card = ∑ _ ∈ C.levels, 4 := by
      rw [C.count, card, Finset.sum_const, two]
      rfl
    exact fun k hk => ((Finset.sum_eq_sum_iff_of_le
      (fun k hk => four_le hb hp hq hk)).mp total.symm k hk).symm
  · have pair : ({a, b} : Finset (ℝ × ℝ)) = C.levels := by
      apply Finset.eq_of_subset_of_card_le _ (by rw [two, Finset.card_pair ne])
      exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb')
    let t := (a.2 - b.2) / (2 * (a.1 - b.1))
    have same : t ^ 2 - 2 * b.1 * t + b.2 = t ^ 2 - 2 * a.1 * t + a.2 := by
      have h : t * (2 * (a.1 - b.1)) = a.2 - b.2 :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hab))
      linarith
    have radius (i : ι) : dist (o + t • e) (p i) ^ 2 = t ^ 2 - 2 * a.1 * t + a.2 := by
      have mem := C.key_mem i
      rw [← pair, Finset.mem_insert, Finset.mem_singleton] at mem
      rw [dist_sq p o he]
      rcases mem with hi | hi
      · rw [show (chart p o he).key i = a from hi]
      · rw [show (chart p o he).key i = b from hi]
        exact same
    exact ⟨t, fun i j => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      ((radius i).trans (radius j).symm)⟩

end LineProfiles

namespace IsLine

open LineProfiles

variable [Fintype ι] {p : ι → V} {q : ι → ℝ} {S : Set V}

/-- Recover a balanced profile chart on an exceptional line. -/
theorem recover {o e : V} (he : ‖e‖ = 1)
    (inf : {x | x ∈ Set.range (fun t : ℝ => o + t • e) ∧ Exceptional p q x}.Infinite) :
    (chart p o he).Balanced q := by
  apply (chart p o he).balanced_of_infinite
  apply Set.Infinite.of_image (chart p o he).path
  apply inf.mono
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  exact ⟨t, ht, rfl⟩

/-- An infinite intersection extends over the whole affine line. No site
lies on that line and the potential there vanishes identically. -/
theorem whole (hS : IsLine S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) :
    ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0 := by
  obtain ⟨o, e, he, rfl⟩ := hS
  have hb := recover he inf
  rintro _ ⟨t, rfl⟩
  exact ⟨hb.exceptional hp hq t, potential_eq_zero hb t⟩

theorem infinite_iff (hS : IsLine S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    {x | x ∈ S ∧ Exceptional p q x}.Infinite ↔ ∀ x ∈ S, Exceptional p q x :=
  ⟨fun inf x hx => (hS.whole hp hq inf x hx).1,
    fun all => hS.infinite.mono fun x hx => ⟨hx, all x hx⟩⟩

/-- A spanning support carrying infinitely many exceptional equilibria
on an arbitrary line needs at least eight sites. -/
theorem eight_le (hS : IsLine S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) : 8 ≤ Fintype.card ι := by
  obtain ⟨o, e, he, rfl⟩ := hS
  obtain ⟨a, ha, b, hb, hab⟩ := two_heights o he span
  have two : 1 < (chart p o he).levels.card :=
    Finset.one_lt_card.mpr ⟨a, ha, b, hb, ne_of_apply_ne Prod.fst hab⟩
  have bound := size (recover he inf) hp hq
  omega

/-- The sharp eight-site case is necessarily cospherical, with a center
on the given line. -/
theorem center_of_eight (hS : IsLine S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) (card : Fintype.card ι = 8) :
    ∃ c ∈ S, Center p c := by
  obtain ⟨o, e, he, rfl⟩ := hS
  obtain ⟨t, ht⟩ := (equality (recover he inf) hp hq span card).2.2
  exact ⟨_, ⟨t, rfl⟩, ht⟩

end IsLine
end
end Max.Hypotheses.Electrostatics
