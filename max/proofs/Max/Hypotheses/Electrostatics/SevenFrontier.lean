import Max.Hypotheses.Electrostatics.Kelvin
import Max.Hypotheses.Electrostatics.SpanningSites

/-! # A two-sign obstruction for exceptional Coulomb equilibria

Compare two exceptional points of zero potential. Their distance ratios, together
with the sites inverted about the first point, satisfy eight scalar tests. A
nonnegative combination of these tests can vanish at two prescribed indices
of opposite sign to all the others. It forces the distance ratios to be constant.
This argument compares the points directly and requires no regularity of the
exceptional set.
-/

namespace Max.Hypotheses.Electrostatics

open EuclideanGeometry Kelvin

set_option autoImplicit false

noncomputable section

namespace SevenFrontier

/-! ## A polynomial separating two prescribed sites

The two marked ratios are normalized to 1 and n. The test uses squared distances
from the marked sites a and b, with coefficients affine in r³. Its scalar
correction belongs to the span of 1, r², r³, r⁵. Multiplication by r³ + n(n+1)
turns the test into a squared norm plus a polynomial with double roots at 1 and n.
-/

private def scale (n : ℝ) : ℝ := 4 * n ^ 2 + 7 * n + 4

private def correction (n r : ℝ) : ℝ :=
  3 * n * ((n ^ 2 + 3 * n + 1) * r ^ 3 + 2 * n ^ 2 * (n + 1) +
    r ^ 5 - (n + 1) * (2 * n ^ 2 + n + 2) * r ^ 2)

private def remainder (n r : ℝ) : ℝ :=
  3 * r ^ 4 + 6 * (n + 1) * r ^ 3 + (8 * n ^ 2 + 14 * n + 8) * r ^ 2 +
  (4 * n ^ 3 + 14 * n ^ 2 + 14 * n + 4) * r + 2 * n ^ 3 + 5 * n ^ 2 + 2 * n

private theorem factor (n r : ℝ) :
    (r ^ 3 + n * (n + 1)) * correction n r +
      scale n * (n ^ 3 - r ^ 3) * (n * (r ^ 3 - 1)) =
    n * (r - n) ^ 2 * (r - 1) ^ 2 * remainder n r := by
  unfold correction scale remainder
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def test (a b u : V) (n r : ℝ) : ℝ :=
  scale n * (n - 1) *
    ((n ^ 3 - r ^ 3) * dist u a ^ 2 + n * (r ^ 3 - 1) * dist u b ^ 2) +
  correction n r * dist a b ^ 2

omit [InnerProductSpace ℝ V] in
private theorem test_first (a b : V) (n : ℝ) : test a b a n 1 = 0 := by
  rw [test, dist_self]
  unfold correction
  ring

omit [InnerProductSpace ℝ V] in
private theorem test_second (a b : V) (n : ℝ) : test a b b n n = 0 := by
  rw [test, dist_self]
  unfold correction
  ring

private theorem square (a b u : V) (s t : ℝ) :
    (s + t) * (s * dist u a ^ 2 + t * dist u b ^ 2) =
    ‖s • (u - a) + t • (u - b)‖ ^ 2 + s * t * dist a b ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_left b a u,
    norm_add_sq_real, norm_sub_sq_real (u - b) (u - a), real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (u - b), norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private theorem certificate (a b u : V) (n r : ℝ) :
    (r ^ 3 + n * (n + 1)) * test a b u n r =
      scale n * ‖(n ^ 3 - r ^ 3) • (u - a) + (n * (r ^ 3 - 1)) • (u - b)‖ ^ 2 +
      n * (r - n) ^ 2 * (r - 1) ^ 2 * remainder n r * dist a b ^ 2 := by
  rw [← factor, test]
  have h := square a b u (n ^ 3 - r ^ 3) (n * (r ^ 3 - 1))
  linear_combination scale n * h

private theorem test_pos {a b u : V} {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hab : a ≠ b) (ha : u ≠ a) (hb : u ≠ b) (h : n ≠ 1 ∨ r ≠ 1) :
    0 < test a b u n r := by
  have hs : 0 < scale n := by unfold scale; positivity
  have ht : 0 < remainder n r := by unfold remainder; positivity
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ r ^ 3 + n * (n + 1))
  rw [certificate]
  by_cases h₁ : r = 1
  · subst r
    have hn' : n ^ 3 ≠ 1 := by
      rw [← one_pow 3]
      exact (pow_left_inj₀ hn.le zero_le_one (by decide : 3 ≠ 0)).not.mpr
        (h.resolve_right (not_not.mpr rfl))
    have he := norm_pos_iff.mpr (smul_ne_zero (sub_ne_zero.mpr hn') (sub_ne_zero.mpr ha))
    simp only [one_pow, sub_self, mul_zero, zero_smul, add_zero]
    positivity
  by_cases h₂ : r = n
  · subst r
    have hn' : n ^ 3 ≠ 1 := by
      rw [← one_pow 3]
      exact (pow_left_inj₀ hn.le zero_le_one (by decide : 3 ≠ 0)).not.mpr h₁
    have he := norm_pos_iff.mpr
      (smul_ne_zero (mul_ne_zero hn.ne' (sub_ne_zero.mpr hn')) (sub_ne_zero.mpr hb))
    simp only [sub_self, zero_smul, zero_add]
    positivity
  have hd := dist_pos.mpr hab
  have hx := sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)
  have hy := sq_pos_of_ne_zero (sub_ne_zero.mpr h₂)
  positivity

/-! ## Summing the test over a pair of physical points -/

variable {ι : Type*} [Fintype ι]

omit [InnerProductSpace ℝ V] in
private theorem sum_test {u : ι → V} {r c : ι → ℝ} (n : ℝ) (a b : ι)
    (h₀ : ∑ i, c i = 0)
    (h₂ : ∑ i, c i * r i ^ 2 = 0)
    (h₃ : ∑ i, c i * r i ^ 3 = 0)
    (h₅ : ∑ i, c i * r i ^ 5 = 0)
    (hd : ∀ j, ∑ i, c i * dist (u i) (u j) ^ 2 = 0)
    (ht : ∀ j, ∑ i, c i * r i ^ 3 * dist (u i) (u j) ^ 2 = 0) :
    ∑ i, c i * test (u a) (u b) (u i) n (r i) = 0 := by
  have expand (i : ι) :
      c i * test (u a) (u b) (u i) n (r i) =
        scale n * (n - 1) *
          (n ^ 3 * (c i * dist (u i) (u a) ^ 2) - c i * r i ^ 3 * dist (u i) (u a) ^ 2 +
            n * (c i * r i ^ 3 * dist (u i) (u b) ^ 2 - c i * dist (u i) (u b) ^ 2)) +
        (3 * n * dist (u a) (u b) ^ 2) *
          ((n ^ 2 + 3 * n + 1) * (c i * r i ^ 3) + (2 * n ^ 2 * (n + 1)) * c i +
            c i * r i ^ 5 - (n + 1) * (2 * n ^ 2 + n + 2) * (c i * r i ^ 2)) := by
    unfold test correction
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h₀, h₂, h₃, h₅, hd, ht, mul_zero, add_zero, sub_zero]

variable {p : ι → V} {q : ι → ℝ} {x y : V}

private theorem vanish (hx : Exceptional p q x) (hy : Exceptional p q y)
    (ux : potential p q x = 0) (uy : potential p q y = 0)
    (σ k : ℝ) (r c : ι → ℝ) (u : ι → V)
    (hr : ∀ i, r i = k * (dist y (p i) / dist x (p i)))
    (hc : ∀ i, c i = σ * weight p q y i * dist x (p i) ^ 2)
    (hu : ∀ i, u i = inversion x 1 (p i)) (a b : ι) :
    ∑ i, c i * test (u a) (u b) (u i) (r b) (r i) = 0 := by
  have h₃ (i : ι) : c i * r i ^ 3 = (σ * k ^ 3) *
      (dist (p i) x ^ 2 * weight p q x i) := by
    have dx := dist_ne_zero.mpr (hx.1.1 i)
    have dy := dist_ne_zero.mpr (hy.1.1 i)
    rw [hc, hr, dist_comm (p i) x, weight, weight]
    field_simp
  have h₂ (i : ι) : c i * r i ^ 2 = (σ * k ^ 2) *
      (dist (p i) y ^ 2 * weight p q y i) := by
    have dx := dist_ne_zero.mpr (hx.1.1 i)
    rw [hc, hr, dist_comm (p i) y]
    field_simp
  have h₅ (i : ι) : c i * r i ^ 5 = (σ * k ^ 5) *
      (dist (p i) y ^ 2 * weight p q x i) := by
    have dx := dist_ne_zero.mpr (hx.1.1 i)
    have dy := dist_ne_zero.mpr (hy.1.1 i)
    rw [hc, hr, dist_comm (p i) y, weight, weight]
    field_simp
  have h₀ (i : ι) : c i = σ * (dist (p i) x ^ 2 * weight p q y i) := by
    rw [hc, dist_comm (p i) x]
    ring
  have hd (i j : ι) : dist (p i) x ^ 2 * dist (u i) (u j) ^ 2 =
      (dist (p j) x ^ 2)⁻¹ * dist (p i) (p j) ^ 2 := by
    have di := (hx.1.1 i).symm
    have dj := (hx.1.1 j).symm
    rw [hu, hu, dist_inversion_inversion di dj]
    have hi := dist_ne_zero.mpr di
    have hj := dist_ne_zero.mpr dj
    field_simp
  apply sum_test
  · simp only [h₀, ← Finset.mul_sum, second_moment hy, uy, mul_zero]
  · simp only [h₂, ← Finset.mul_sum, second_moment hy, uy, mul_zero]
  · simp only [h₃, ← Finset.mul_sum, second_moment hx, ux, mul_zero]
  · simp only [h₅, ← Finset.mul_sum, second_moment hx, ux, mul_zero]
  · intro j
    have he (i : ι) : c i * dist (u i) (u j) ^ 2 =
        (σ * (dist (p j) x ^ 2)⁻¹) * (dist (p i) (p j) ^ 2 * weight p q y i) := by
      rw [h₀]
      linear_combination σ * weight p q y i * hd i j
    simp only [he, ← Finset.mul_sum, second_moment hy, uy, mul_zero]
  · intro j
    have he (i : ι) : c i * r i ^ 3 * dist (u i) (u j) ^ 2 =
        (σ * k ^ 3 * (dist (p j) x ^ 2)⁻¹) * (dist (p i) (p j) ^ 2 * weight p q x i) := by
      rw [h₃]
      linear_combination σ * k ^ 3 * weight p q x i * hd i j
    simp only [he, ← Finset.mul_sum, second_moment hx, ux, mul_zero]

/-- For either sign, if the other sign occurs at most twice, every pair
of zero-potential exceptional points has proportional distances. -/
theorem ratio_of_two (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hx : Exceptional p q x) (hy : Exceptional p q y)
    (ux : potential p q x = 0) (uy : potential p q y = 0)
    {a b : ι} (hab : a ≠ b) {σ : ℝ} (sign : ∀ i, i ≠ a → i ≠ b → 0 < σ * q i) :
    ∀ i j, dist y (p i) / dist x (p i) = dist y (p j) / dist x (p j) := by
  classical
  let k := (dist y (p a) / dist x (p a))⁻¹
  have hk : 0 < k := inv_pos.mpr (div_pos (dist_pos.mpr (hy.1.1 a)) (dist_pos.mpr (hx.1.1 a)))
  let r (i : ι) := k * (dist y (p i) / dist x (p i))
  have hr (i : ι) : 0 < r i :=
    mul_pos hk (div_pos (dist_pos.mpr (hy.1.1 i)) (dist_pos.mpr (hx.1.1 i)))
  have ha : r a = 1 := inv_mul_cancel₀
    (div_pos (dist_pos.mpr (hy.1.1 a)) (dist_pos.mpr (hx.1.1 a))).ne'
  let c (i : ι) := σ * weight p q y i * dist x (p i) ^ 2
  have hc (i : ι) (hi : i ≠ a) (hj : i ≠ b) : 0 < c i := by
    unfold c weight
    rw [← mul_div_assoc]
    exact mul_pos (div_pos (sign i hi hj) (pow_pos (dist_pos.mpr (hy.1.1 i)) _))
      (pow_pos (dist_pos.mpr (hx.1.1 i)) _)
  let u := inversion x 1 ∘ p
  have hi : Function.Injective u := (inversion_injective _ one_ne_zero).comp hp
  have hv := vanish hx hy ux uy σ k r c u (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) a b
  let f (i : ι) := c i * test (u a) (u b) (u i) (r b) (r i)
  have strict (i : ι) (h₁ : i ≠ a) (h₂ : i ≠ b) (hne : r b ≠ 1 ∨ r i ≠ 1) : 0 < f i :=
    mul_pos (hc i h₁ h₂) (test_pos (hr b) (hr i) (hi.ne hab) (hi.ne h₁) (hi.ne h₂) hne)
  have nn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ f i := by
    by_cases h₁ : i = a
    · simp [f, h₁, ha, test_first]
    by_cases h₂ : i = b
    · simp [f, h₂, test_second]
    by_cases h : r b ≠ 1 ∨ r i ≠ 1
    · exact (strict i h₁ h₂ h).le
    push Not at h
    norm_num [f, h.1, h.2, test, correction]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nn).mp hv
  have both (i : ι) (h₁ : i ≠ a) (h₂ : i ≠ b) : r b = 1 ∧ r i = 1 := by
    by_contra! h
    exact (strict i h₁ h₂ (or_iff_not_imp_left.mpr fun h' => h (not_not.mp h'))).ne'
      (hz i (Finset.mem_univ i))
  have hb : r b = 1 := by
    by_contra hn
    have hm := (second_moment hy (p a)).trans uy
    rw [Finset.sum_eq_single b] at hm
    · exact (mul_ne_zero (pow_ne_zero _ (dist_ne_zero.mpr (hp.ne hab.symm)))
        (div_ne_zero (hq b) (pow_ne_zero _ (dist_ne_zero.mpr (hy.1.1 b))))) hm
    · intro i _ h₂
      have h₁ : i = a := by_contra fun h => hn (both i h h₂).1
      rw [h₁, dist_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
    · simp
  have all (i : ι) : r i = 1 := by
    by_cases h₁ : i = a
    · exact h₁ ▸ ha
    by_cases h₂ : i = b
    · exact h₂ ▸ hb
    exact (both i h₁ h₂).2
  exact fun i j => mul_left_cancel₀ hk.ne' ((all i).trans (all j).symm)

variable [Nontrivial ι]

private theorem pair_cover {P : ι → Prop} [DecidablePred P]
    (small : Fintype.card {i // P i} ≤ 2) :
    ∃ a b : ι, a ≠ b ∧ ∀ i, i ≠ a → i ≠ b → ¬ P i := by
  classical
  rw [Fintype.card_subtype] at small
  obtain ⟨t, ht, _, he⟩ := Finset.exists_subsuperset_card_eq (Finset.filter_subset P _) small
    (show 2 ≤ (Finset.univ : Finset ι).card from Fintype.one_lt_card)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  refine ⟨a, b, hab, fun i hia hib h => ?_⟩
  have hm := ht (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  simp [hia, hib] at hm

/-- The bound holds in every real inner product space and at every support
size. The zero-potential restriction can be dropped on a common sphere. -/
theorem zero_encard_le_two (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (small : Fintype.card {i // 0 < q i} ≤ 2 ∨ Fintype.card {i // q i < 0} ≤ 2) :
    {x | Exceptional p q x ∧ potential p q x = 0}.encard ≤ 2 := by
  have marks : ∃ a b : ι, a ≠ b ∧ ∃ σ : ℝ, ∀ i, i ≠ a → i ≠ b → 0 < σ * q i := by
    rcases small with h | h
    · obtain ⟨a, b, hab, hs⟩ := pair_cover h
      exact ⟨a, b, hab, -1, fun i hi hj => by
        rw [neg_one_mul, neg_pos]
        exact lt_of_le_of_ne (le_of_not_gt (hs i hi hj)) (hq i)⟩
    · obtain ⟨a, b, hab, hs⟩ := pair_cover h
      exact ⟨a, b, hab, 1, fun i hi hj => by
        rw [one_mul]
        exact lt_of_le_of_ne (le_of_not_gt (hs i hi hj)) (hq i).symm⟩
  obtain ⟨a, b, hab, σ, hs⟩ := marks
  let S := {x | Exceptional p q x ∧ potential p q x = 0}
  change S.encard ≤ 2
  rcases Set.eq_empty_or_nonempty S with he | ⟨x, hx, ux⟩
  · simp [he]
  have lift (y : V) (hy : y ∈ S) (hne : y ≠ x) :
      ∃ c, Center p c ∧ y = inversion c (dist c (p a)) x :=
    sphere_of_ratio span hx.1.1 hne (ratio_of_two hp hq hx hy.1 ux hy.2 hab hs) a
  by_cases sphere : ∃ c, Center p c
  · obtain ⟨c, hc⟩ := sphere
    have sub : S ⊆ {x, inversion c (dist c (p a)) x} := by
      intro y hy
      by_cases h : y = x
      · exact Or.inl h
      obtain ⟨d, hd, h'⟩ := lift y hy h
      rw [hc.unique hd span] at h'
      exact Or.inr h'
    exact (Set.encard_mono sub).trans
      ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))
  have sub : S ⊆ {x} := by
    intro y hy
    by_contra h
    obtain ⟨d, hd, _⟩ := lift y hy h
    exact sphere ⟨d, hd⟩
  exact (Set.encard_mono sub).trans (by rw [Set.encard_singleton]; norm_num)

/-- An infinite cospherical exceptional set requires at least three charges
of each sign. No arc selection or derivative hypothesis is needed. -/
theorem three_each (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) {o : V} (ho : Center p o)
    (inf : Set.Infinite {x | Exceptional p q x}) :
    3 ≤ Fintype.card {i // 0 < q i} ∧ 3 ≤ Fintype.card {i // q i < 0} := by
  have sub : {x | Exceptional p q x} ⊆ {x | Exceptional p q x ∧ potential p q x = 0} := by
    intro x hx
    change Exceptional p q x at hx
    obtain ⟨a⟩ := (inferInstance : Nonempty ι)
    refine ⟨hx, ?_⟩
    rw [← second_moment hx o]
    simp only [dist_comm _ o, ho _ a, ← Finset.mul_sum, hx.2, mul_zero]
  by_contra! h
  have small : Fintype.card {i // 0 < q i} ≤ 2 ∨ Fintype.card {i // q i < 0} ≤ 2 := by omega
  have bound := (Set.encard_mono sub).trans (zero_encard_le_two hp hq span small)
  rw [inf.encard_eq] at bound
  simp at bound

/-- Seven sites leave only the 3 + 4 split, up to global sign reversal. -/
theorem seven_split (size : Fintype.card ι = 7)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) {o : V} (ho : Center p o)
    (inf : Set.Infinite {x | Exceptional p q x}) :
    (Fintype.card {i // 0 < q i} = 3 ∧ Fintype.card {i // q i < 0} = 4) ∨
    (Fintype.card {i // 0 < q i} = 4 ∧ Fintype.card {i // q i < 0} = 3) := by
  have both := three_each hp hq span ho inf
  have hsum := Fintype.card_subtype_compl (fun i => 0 < q i)
  have he : Fintype.card {i // ¬ 0 < q i} = Fintype.card {i // q i < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
      not_lt.trans ⟨fun h => lt_of_le_of_ne h (hq i), le_of_lt⟩)
  omega

end SevenFrontier

end
end Max.Hypotheses.Electrostatics
