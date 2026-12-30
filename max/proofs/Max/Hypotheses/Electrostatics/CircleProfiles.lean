import Max.Hypotheses.Electrostatics.AffineProbe
import Max.Hypotheses.Electrostatics.CircleChart
import Max.Hypotheses.Electrostatics.InvertedSites
import Max.Hypotheses.Electrostatics.Kelvin
import Max.Hypotheses.Electrostatics.ProfileCancellation

/-! # Sharp lower bounds for exceptional circles

An exceptional sample supplies the omitted point of the rational chart.
Its distances to the sites supply the scales. Full affine span forces two
independent projected directions. Each costs at least four sites. Any
additional profile costs at least three, and without it all sites lie on
a sphere whose center lies in the plane of the circle.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace CircleProfiles

structure Frame (p : ι → V) where
  o : V
  a : V
  b : V
  pos : 0 < ‖a‖
  equal : ‖b‖ = ‖a‖
  orth : inner ℝ a b = 0
  away : ∀ i, o - a ≠ p i

variable {p : ι → V} (F : Frame p)

namespace Frame

def path (t : ℝ) : V :=
  F.o + (((1 - t ^ 2) / (1 + t ^ 2)) • F.a + ((2 * t) / (1 + t ^ 2)) • F.b)

private theorem radius (t : ℝ) :
    ‖((1 - t ^ 2) / (1 + t ^ 2)) • F.a + ((2 * t) / (1 + t ^ 2)) • F.b‖ ^ 2 =
      ‖F.a‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, F.orth,
    norm_smul, norm_smul, F.equal, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs]
  field_simp
  ring

private theorem scale_sq (i : ι) : dist (F.o - F.a) (p i) ^ 2 =
    ‖F.a‖ ^ 2 + ‖p i - F.o‖ ^ 2 + 2 * inner ℝ F.a (p i - F.o) := by
  rw [dist_comm, dist_eq_norm, show p i - (F.o - F.a) = F.a + (p i - F.o) by abel,
    norm_add_sq_real]
  ring

/-- The first coefficient measures projection onto b, and the deficit
of the second coefficient from one measures projection onto a. -/
def chart : ProfileChart p where
  path := F.path
  den t := 1 + t ^ 2
  scale i := dist (F.o - F.a) (p i)
  key i := (2 * inner ℝ F.b (p i - F.o) / dist (F.o - F.a) (p i) ^ 2,
    1 - 4 * inner ℝ F.a (p i - F.o) / dist (F.o - F.a) (p i) ^ 2)
  den_pos _ := by positivity
  scale_pos i := dist_pos.mpr (F.away i)
  metric t i := by
    have hd := dist_pos.mpr (F.away i)
    rw [path, dist_eq_norm, show ∀ z : V, F.o + z - p i = z - (p i - F.o) from
      fun z => by abel, norm_sub_sq_real, F.radius, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    field_simp
    rw [F.scale_sq]
    ring

private theorem proj_a (i) :
    (1 - (F.chart.key i).2) * F.chart.scale i ^ 2 = 4 * inner ℝ F.a (p i - F.o) := by
  simp only [chart, sub_sub_cancel]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (dist_pos.mpr (F.away i)).ne')

private theorem proj_b (i) :
    (F.chart.key i).1 * F.chart.scale i ^ 2 = 2 * inner ℝ F.b (p i - F.o) := by
  exact div_mul_cancel₀ _ (pow_ne_zero _ (dist_pos.mpr (F.away i)).ne')

variable [Fintype ι]

/-- The two projections cannot be proportional on a spanning support. -/
theorem independent (span : affineSpan ℝ (Set.range p) = ⊤) :
    ∃ k ∈ F.chart.levels, ∃ l ∈ F.chart.levels,
      (1 - k.2) * l.1 ≠ (1 - l.2) * k.1 := by
  have first : ∃ i, (F.chart.key i).1 ≠ 0 := by
    by_contra! all
    have probe (i) : inner ℝ F.b (p i) = inner ℝ F.b F.o := by
      have h := F.proj_b i
      rw [all, inner_sub_right] at h
      linarith
    have h := (zero_of_constant_inner span probe).1
    exact F.pos.ne' (by rw [← F.equal, h, norm_zero])
  obtain ⟨i, hi⟩ := first
  let k := F.chart.key i
  refine ⟨k, F.chart.key_mem i, ?_⟩
  by_contra! all
  let v := (1 - k.2) • F.b - (2 * k.1) • F.a
  have probe (j) : inner ℝ v (p j) = inner ℝ v F.o := by
    apply sub_eq_zero.mp
    rw [← inner_sub_right, show v = _ from rfl, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left]
    have e := congrArg (fun z => z * F.chart.scale j ^ 2) (all _ (F.chart.key_mem j))
    linear_combination (e - (1 - k.2) * F.proj_b j + k.1 * F.proj_a j) / 2
  have hz := (zero_of_constant_inner span probe).1
  have h := congrArg (inner ℝ F.a) hz
  simp only [v, inner_sub_right, real_inner_smul_right, F.orth,
    real_inner_self_eq_norm_sq, inner_zero_right, mul_zero, zero_sub, neg_eq_zero] at h
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hi) (pow_pos F.pos 2).ne') h

variable {F} {q : ι → ℝ}

private theorem moment_test (hb : F.chart.Balanced q) {k} (hk : k ∈ F.chart.levels)
    (v : V) (c d : ℝ) (proj : ∀ i ∈ F.chart.layer k,
      c * F.chart.scale i ^ 2 = d * inner ℝ v (p i - F.o)) :
    c * F.chart.moment q k = 0 := by
  rw [ProfileChart.moment, Finset.mul_sum]
  have term (i) (hi : i ∈ F.chart.layer k) :
      c * (F.chart.coeff q i * F.chart.scale i ^ 2) =
        d * (inner ℝ v (F.chart.coeff q i • p i) - F.chart.coeff q i * inner ℝ v F.o) := by
    rw [mul_left_comm, proj i hi, inner_sub_right, real_inner_smul_right]
    ring
  rw [Finset.sum_congr rfl term]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← inner_sum, ← Finset.sum_mul,
    (hb k hk).1, (hb k hk).2, inner_zero_right, zero_mul, sub_zero, mul_zero]

theorem four_le (hb : F.chart.Balanced q) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) {k} (hk : k ∈ F.chart.levels) (off : k ≠ (0, 1)) :
    4 ≤ (F.chart.layer k).card := by
  apply hb.four_le hp hq hk
  by_contra ne
  have a := moment_test hb hk F.a (1 - k.2) 4 fun i hi => by
    rw [← (Finset.mem_filter.mp hi).2, F.proj_a]
  have b := moment_test hb hk F.b k.1 2 fun i hi => by
    rw [← (Finset.mem_filter.mp hi).2, F.proj_b]
  exact off (Prod.ext ((mul_eq_zero.mp b).resolve_right ne)
    (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right ne)).symm)

omit [Fintype ι] in
/-- With just two independent profiles the center is obtained by a
two-by-two linear solve in the plane of the circle. -/
private theorem center (F : Frame p) {k l : ℝ × ℝ}
    (det : (1 - k.2) * l.1 ≠ (1 - l.2) * k.1)
    (pair : ∀ i, F.chart.key i = k ∨ F.chart.key i = l) :
    ∃ z, Center p z := by
  let D := (1 - k.2) * l.1 - (1 - l.2) * k.1
  have hd : D ≠ 0 := sub_ne_zero.mpr det
  let u := (l.1 - k.1) / D
  let v := (l.2 - k.2) / D
  have eq (i : ι) : u * (1 - (F.chart.key i).2) + v * (F.chart.key i).1 = 1 := by
    rcases pair i with h | h <;> rw [h] <;> unfold u v <;> field_simp <;> unfold D <;> ring
  let w := (2 * u - 1) • F.a + v • F.b
  have radius (i) : dist (F.o + w) (p i) ^ 2 = ‖w‖ ^ 2 - ‖F.a‖ ^ 2 := by
    rw [dist_eq_norm, show F.o + w - p i = w - (p i - F.o) by abel, norm_sub_sq_real]
    have ip : inner ℝ w (p i - F.o) =
        (2 * u - 1) * inner ℝ F.a (p i - F.o) + v * inner ℝ F.b (p i - F.o) := by
      rw [show w = _ from rfl, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hs : F.chart.scale i ^ 2 = _ := F.scale_sq i
    rw [ip]
    linear_combination u * F.proj_a i + v * F.proj_b i - hs - F.chart.scale i ^ 2 * eq i
  exact ⟨F.o + w, fun i j => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((radius i).trans (radius j).symm)⟩

theorem bounds (hb : F.chart.Balanced q) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) :
    8 ≤ Fintype.card ι ∧ (11 ≤ Fintype.card ι ∨ ∃ z, Center p z) := by
  obtain ⟨k, hk, l, hl, det⟩ := F.independent span
  have ne : k ≠ l := by rintro rfl; exact det rfl
  have nk := four_le hb hp hq hk (by rintro rfl; simp at det)
  have nl := four_le hb hp hq hl (by rintro rfl; simp at det)
  let s : Finset (ℝ × ℝ) := {k, l}
  have sub : s ⊆ F.chart.levels := Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hl)
  have total (a : Finset (ℝ × ℝ)) (ha : a ⊆ F.chart.levels) :
      ∑ m ∈ a, (F.chart.layer m).card ≤ Fintype.card ι :=
    (Finset.sum_le_sum_of_subset ha).trans_eq F.chart.count
  have count := total s sub
  have pair : ∑ m ∈ s, (F.chart.layer m).card =
      (F.chart.layer k).card + (F.chart.layer l).card := Finset.sum_pair ne
  refine ⟨by omega, ?_⟩
  by_cases h : ∀ i, F.chart.key i = k ∨ F.chart.key i = l
  · exact .inr (F.center det h)
  push Not at h
  obtain ⟨i, ik, il⟩ := h
  have third := hb.three_le hp hq (F.chart.key_mem i)
  have all := total _ (Finset.insert_subset (F.chart.key_mem i) sub)
  rw [Finset.sum_insert (by simp [s, ik, il])] at all
  exact .inl (by omega)

end Frame
end CircleProfiles

namespace IsCircle

open CircleProfiles

variable [Fintype ι] {p : ι → V} {q : ι → ℝ} {S : Set V}

/-- Recover a balanced circular chart with an exceptional omitted point. -/
theorem recover (hS : IsCircle S)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) :
    ∃ F : Frame p, S = insert (F.o - F.a) (Set.range F.path) ∧
      Exceptional p q (F.o - F.a) ∧ F.chart.Balanced q := by
  obtain ⟨c, hc, ec⟩ := inf.nonempty
  obtain ⟨o, a, b, R, hr, ha, hb, orth, rfl, rfl⟩ := hS.chart hc
  let F : Frame p := ⟨o, a, b, ha.symm ▸ hr, hb.trans ha.symm, orth, ec.1.1⟩
  refine ⟨F, rfl, ec, F.chart.balanced_of_infinite ?_⟩
  intro fin
  apply inf
  apply ((fin.image F.path).insert (o - a)).subset
  rintro x ⟨hx, ex⟩
  rcases hx with rfl | ⟨t, rfl⟩
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨t, ex, rfl⟩

/-- The circle is free of poles and exceptional everywhere. -/
theorem whole (hS : IsCircle S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) : ∀ x ∈ S, Exceptional p q x := by
  obtain ⟨F, rfl, ec, hb⟩ := hS.recover inf
  rintro x (rfl | ⟨t, rfl⟩)
  · exact ec
  exact hb.exceptional hp hq t

theorem eight_le (hS : IsCircle S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) : 8 ≤ Fintype.card ι := by
  obtain ⟨_, _, _, hb⟩ := hS.recover inf
  exact (Frame.bounds hb hp hq span).1

theorem center_of_lt_eleven (hS : IsCircle S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite) (small : Fintype.card ι < 11) :
    ∃ z, Center p z := by
  obtain ⟨_, _, _, hb⟩ := hS.recover inf
  exact (Frame.bounds hb hp hq span).2.resolve_left small.not_ge

/-- One nonzero exceptional potential, even off the circle, rules out
the two-profile case. -/
theorem eleven_le (hS : IsCircle S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | x ∈ S ∧ Exceptional p q x}.Infinite)
    {x : V} (hx : Exceptional p q x) (nz : Kelvin.potential p q x ≠ 0) :
    11 ≤ Fintype.card ι := by
  by_contra! small
  obtain ⟨z, center⟩ := hS.center_of_lt_eleven hp hq span inf small
  obtain ⟨_, j, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  apply nz
  rw [← Kelvin.second_moment hx z]
  have eq (i) : dist (p i) z = dist z (p j) := (dist_comm ..).trans (center i j)
  simp only [eq, ← Finset.mul_sum, hx.2, mul_zero]

end IsCircle
end
end Max.Hypotheses.Electrostatics
