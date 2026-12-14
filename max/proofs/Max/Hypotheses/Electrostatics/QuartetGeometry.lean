import Max.Hypotheses.Electrostatics.TripleLocus

/-! # A common sphere or plane from unrelated distance ratios

Center the two quadratic equations at a sample. A small displacement
transverse to both zero sets supplies a common auxiliary site. Each
equation gives a partner for that site. If the partners differ, the
three-site locus already confines the samples to a line or circle.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

open Filter Topology Module

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n m w o a b : V} {r s u : ℝ} {S : Set V}

private theorem transverse_direction (hn : n ≠ 0) (hm : m ≠ 0) :
    ∃ v, inner ℝ v n ≠ 0 ∧ inner ℝ v m ≠ 0 := by
  by_cases h : inner ℝ n m = 0
  · refine ⟨n + m, ?_, ?_⟩
    · rw [inner_add_left, real_inner_comm n m, h, add_zero]
      exact mt inner_self_eq_zero.mp hn
    · rw [inner_add_left, h, zero_add]
      exact mt inner_self_eq_zero.mp hm
  exact ⟨n, mt inner_self_eq_zero.mp hn, h⟩

private theorem displaced {v : V} (hn : n ≠ 0) (hv : inner ℝ v n ≠ 0) (r : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), n - r • (t • v) ≠ 0 ∧
      r * ‖t • v‖ ^ 2 - 2 * inner ℝ (t • v) n ≠ 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have normal := ((ht.smul_const v).const_smul r).const_sub n
  have slope := (((ht.const_mul r).mul_const (‖v‖ ^ 2)).sub_const (2 * inner ℝ v n))
  simp only [zero_smul, smul_zero, sub_zero, mul_zero, zero_mul, zero_sub] at normal slope
  filter_upwards [normal.eventually_ne hn, slope.eventually_ne
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hv)), self_mem_nhdsWithin] with t h₁ h₂ h₃
  refine ⟨h₁, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    show r * (t ^ 2 * ‖v‖ ^ 2) - 2 * (t * inner ℝ v n) =
      t * (r * t * ‖v‖ ^ 2 - 2 * inner ℝ v n) by ring]
  exact mul_ne_zero h₃ h₂

private theorem partner (o : V) (h : n - r • w ≠ 0)
    (h' : r * ‖w‖ ^ 2 - 2 * inner ℝ w n ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ o + w ≠ o + w + k • (n - r • w) ∧
      ∀ x : V, r * ‖x - o‖ ^ 2 = 2 * inner ℝ (x - o) n →
        dist x (o + w + k • (n - r • w)) ^ 2 = (1 - k * r) * dist x (o + w) ^ 2 := by
  let k := (r * ‖w‖ ^ 2 - 2 * inner ℝ w n) / ‖n - r • w‖ ^ 2
  have nz := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  have hk : k ≠ 0 := div_ne_zero h' nz
  refine ⟨k, hk, ?_, ?_⟩
  · exact fun e => smul_ne_zero hk h (add_left_cancel (e.symm.trans (add_zero _).symm))
  intro x hx
  have eq : k * ‖n - r • w‖ ^ 2 = r * ‖w‖ ^ 2 - 2 * inner ℝ w n :=
    div_mul_cancel₀ _ nz
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub, ← sub_sub, norm_sub_sq_real,
    norm_sub_sq_real (x - o) w, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, inner_sub_left (x - o) w n, inner_sub_left (x - o) w w,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination k * eq + k * hx

/-- Two planes or spheres through o coincide if their common samples
are infinite and escape every line and circle. -/
theorem normal_unique [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3)
    (inf : S.Infinite) (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T)) (ho : o ∈ S)
    (hn : n ≠ 0) (hm : m ≠ 0)
    (left : ∀ x ∈ S, r * ‖x - o‖ ^ 2 = 2 * inner ℝ (x - o) n)
    (right : ∀ x ∈ S, s * ‖x - o‖ ^ 2 = 2 * inner ℝ (x - o) m) :
    ∃ k : ℝ, k ≠ 0 ∧ s = k * r ∧ m = k • n := by
  obtain ⟨v, hv, hv'⟩ := transverse_direction hn hm
  obtain ⟨t, ⟨hn₁, hn₂⟩, hm₁, hm₂⟩ :=
    ((displaced hn hv r).and (displaced hm hv' s)).exists
  let w := t • v
  obtain ⟨i, hi, ha, h₁⟩ := partner o hn₁ hn₂
  obtain ⟨j, hj, hb, h₂⟩ := partner o hm₁ hm₂
  have same : o + w + i • (n - r • w) = o + w + j • (m - s • w) := by
    by_contra ne
    exact escape (triple_locus dim ha hb ne inf
      (fun x hx => h₁ x (left x hx)) (fun x hx => h₂ x (right x hx)))
  have nz : o ≠ o + w := by
    intro e
    have zero : t • v = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    simp [zero] at hn₂
  have same_sq := ((h₁ o (left o ho)).symm.trans
    (congrArg (fun y => dist o y ^ 2) same)).trans (h₂ o (right o ho))
  have eq := sub_right_inj.mp (mul_right_cancel₀ (pow_ne_zero 2 (dist_ne_zero.mpr nz)) same_sq)
  have dir := add_left_cancel same
  rw [smul_sub, smul_sub, smul_smul i r w, smul_smul j s w, eq] at dir
  refine ⟨i / j, div_ne_zero hi hj, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq, mul_div_cancel_left₀ _ hj]
  · rw [div_eq_inv_mul, mul_smul, sub_left_inj.mp dir, inv_smul_smul₀ hj]


/-- A frozen pair of distinct physical sites, with squared distance ratio u. -/
structure FixedRatio (S : Set V) (a b : V) (u : ℝ) : Prop where
  distinct : a ≠ b
  positive : 0 < u
  law : ∀ x ∈ S, dist x b ^ 2 = u * dist x a ^ 2

namespace FixedRatio

omit [InnerProductSpace ℝ V] in
/-- A weight ratio alone suffices. No equilibrium equations are used. -/
theorem of_weight {ι : Type*} {p : ι → V} {q : ι → ℝ} {i j : ι}
    (ne : p i ≠ p j) (qi : q i ≠ 0) (qj : q j ≠ 0) (ho : o ∈ S)
    (away : ∀ x ∈ S, x ≠ p i ∧ x ≠ p j)
    (fixed : ∀ x ∈ S, weight p q x j / weight p q x i = weight p q o j / weight p q o i) :
    FixedRatio S (p i) (p j) ((dist o (p j) / dist o (p i)) ^ 2) := by
  have hi := dist_pos.mpr (away o ho).1
  have hj := dist_pos.mpr (away o ho).2
  refine ⟨ne, by positivity, ?_⟩
  intro x hx
  have h := fixed x hx
  rw [← mul_pow]
  congr 1
  apply (Odd.pow_inj (by decide : Odd 3)).mp
  have xi := dist_ne_zero.mpr (away x hx).1
  have xj := dist_ne_zero.mpr (away x hx).2
  rw [mul_pow, div_pow]
  simp only [weight] at h
  field_simp [hi.ne', hj.ne', xi, xj, qi, qj] at h ⊢
  linear_combination -h

theorem normal (h : FixedRatio S a b u) (ho : o ∈ S) :
    (b - o) - u • (a - o) ≠ 0 := by
  intro he
  have eq := sub_eq_zero.mp he
  have d := h.law o ho
  rw [dist_comm o b, dist_comm o a, dist_eq_norm, dist_eq_norm, eq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at d
  have nz : a - o ≠ 0 := by
    intro e
    rw [e, smul_zero] at eq
    exact h.distinct (sub_left_inj.mp (e.trans eq.symm))
  have e := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)) d
  have one := mul_left_cancel₀ h.positive.ne' (show u * u = u * 1 by rw [← sq, e, mul_one])
  rw [one, one_smul] at eq
  exact h.distinct (sub_left_inj.mp eq.symm)

private theorem residual (h : FixedRatio S a b u) (ho : o ∈ S) (x : V) :
    dist x b ^ 2 - u * dist x a ^ 2 =
      (1 - u) * ‖x - o‖ ^ 2 - 2 * inner ℝ (x - o) ((b - o) - u • (a - o)) := by
  have e := h.law o ho
  rw [dist_comm o b, dist_comm o a, dist_eq_norm, dist_eq_norm] at e
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right x b o,
    ← sub_sub_sub_cancel_right x a o, norm_sub_sq_real, norm_sub_sq_real (x - o) (a - o),
    inner_sub_right (x - o) (b - o) (u • (a - o)), real_inner_smul_right]
  linear_combination e

theorem equation (h : FixedRatio S a b u) (ho : o ∈ S) (x : V) (hx : x ∈ S) :
    (1 - u) * ‖x - o‖ ^ 2 = 2 * inner ℝ (x - o) ((b - o) - u • (a - o)) := by
  apply sub_eq_zero.mp
  rw [← h.residual ho x, h.law x hx, sub_self]

private theorem inverted {c : V} (h : FixedRatio S a b u) (ho : o ∈ S)
    (hu : 1 - u ≠ 0) (dir : (b - o) - u • (a - o) = (1 - u) • (c - o)) :
    dist o c ^ 2 = u * dist a c ^ 2 ∧ b = EuclideanGeometry.inversion c (dist o c) a := by
  have delta : b - c = u • (a - c) := by
    rw [sub_smul, one_smul] at dir
    rw [← sub_sub_sub_cancel_right b c o, ← sub_sub_sub_cancel_right a c o, smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp dir
  have away : a ≠ c := by
    intro e
    rw [e, sub_self, smul_zero] at delta
    exact h.distinct (e.trans (sub_eq_zero.mp delta).symm)
  have rad : dist o c ^ 2 = u * dist a c ^ 2 := by
    have eq := h.law o ho
    rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right o b c,
      ← sub_sub_sub_cancel_right o a c, delta, norm_sub_sq_real, norm_sub_sq_real (o - c) (a - c),
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at eq
    rw [dist_eq_norm, dist_eq_norm]
    apply mul_left_cancel₀ hu
    linear_combination eq
  have inv := EuclideanGeometry.inversion_vsub_center c (dist o c) a
  rw [vsub_eq_sub, vsub_eq_sub, div_pow, rad,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (dist_ne_zero.mpr away))] at inv
  exact ⟨rad, sub_left_inj.mp (delta.trans inv.symm)⟩

/-- One frozen pair determines the same reflection or inversion for
every frozen pair. No common denominator or support sphere is needed. -/
theorem common_symmetry [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3)
    (inf : S.Infinite) (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T))
    (h : FixedRatio S a b u) :
    (∃ o ∈ S, ∃ n : V, n ≠ 0 ∧ (∀ x ∈ S, inner ℝ (x - o) n = 0) ∧
      ∀ c d v, FixedRatio S c d v → v = 1 ∧ (ℝ ∙ n)ᗮ.reflection (c - o) = d - o) ∨
    (∃ z : V, ∃ R : ℝ, 0 < R ∧ (∀ x ∈ S, dist x z = R) ∧
      ∀ c d v, FixedRatio S c d v →
        R ^ 2 = v * dist c z ^ 2 ∧ d = EuclideanGeometry.inversion z R c) := by
  obtain ⟨o, ho⟩ := inf.nonempty
  let n := (b - o) - u • (a - o)
  have hn : n ≠ 0 := h.normal ho
  have dir (c d v) (e : FixedRatio S c d v) :=
    normal_unique dim inf escape ho hn (e.normal ho) (h.equation ho) (e.equation ho)
  by_cases hu : 1 - u = 0
  · left
    refine ⟨o, ho, n, hn, ?_, ?_⟩
    · intro x hx
      have q := h.equation ho x hx
      rw [hu, zero_mul] at q
      exact (mul_eq_zero.mp q.symm).resolve_left (by norm_num)
    intro c d v e
    obtain ⟨k, hk, hv, he⟩ := dir c d v e
    rw [hu, mul_zero, sub_eq_zero] at hv
    refine ⟨hv.symm, ?_⟩
    rw [← hv, one_smul] at he
    have span : ℝ ∙ n = ℝ ∙ ((c - o) - (d - o)) := by
      apply Submodule.span_singleton_eq_span_singleton.mpr
      exact ⟨Units.mk0 (-k) (neg_ne_zero.mpr hk), by
        change (-k) • n = _
        rw [neg_smul, ← he, neg_sub]⟩
    have eq := e.law o ho
    rw [← hv, one_mul, sq_eq_sq₀ dist_nonneg dist_nonneg, dist_comm o d,
      dist_comm o c, dist_eq_norm, dist_eq_norm] at eq
    simpa only [span] using Submodule.reflection_sub eq.symm
  right
  let z := o + (1 - u)⁻¹ • n
  have center : (1 - u) • (z - o) = n := by
    rw [show z - o = (1 - u)⁻¹ • n by exact add_sub_cancel_left _ _, smul_inv_smul₀ hu]
  have pos : o ≠ z := by
    intro hz
    rw [← hz, sub_self, smul_zero] at center
    exact hn center.symm
  refine ⟨z, dist o z, dist_pos.mpr pos, ?_, ?_⟩
  · intro x hx
    have eq := h.equation ho x hx
    change (1 - u) * ‖x - o‖ ^ 2 = 2 * inner ℝ (x - o) n at eq
    rw [← center, real_inner_smul_right] at eq
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_comm o z, dist_eq_norm, dist_eq_norm,
      ← sub_sub_sub_cancel_right x z o, norm_sub_sq_real]
    apply mul_left_cancel₀ hu
    linear_combination eq
  intro c d v e
  obtain ⟨k, hk, hv, he⟩ := dir c d v e
  apply e.inverted ho (by rw [hv]; exact mul_ne_zero hk hu)
  rw [he, hv, mul_smul, center]

variable [FiniteDimensional ℝ V] {c d : V} {v : ℝ}

/-- Every two frozen pairs are coplanar, including pairs from different blocks. -/
theorem coplanar (dim : finrank ℝ V = 3) (inf : S.Infinite)
    (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T))
    (h : FixedRatio S a b u) (g : FixedRatio S c d v) : Coplanar ℝ ({a, b, c, d} : Set V) := by
  obtain ⟨o, ho⟩ := inf.nonempty
  obtain ⟨k, _, hv, he⟩ := normal_unique dim inf escape ho (h.normal ho) (g.normal ho)
    (h.equation ho) (g.equation ho)
  have tr : (1 - v) • (a - o) = k • ((1 - u) • (a - o)) := by rw [hv, mul_smul]
  have dir : d - a = v • (c - a) + k • (b - a) := by
    linear_combination (norm := module) he - tr
  let P := affineSpan ℝ ({a, b, c} : Set V)
  have ha : a ∈ P := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ P := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ P := subset_affineSpan ℝ _ (by simp)
  have hd : d ∈ P := by
    have mem : d - a ∈ P.direction := by
      rw [dir]
      exact P.direction.add_mem (P.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hc ha))
        (P.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hb ha))
    simpa using AffineSubspace.vadd_mem_of_mem_direction mem ha
  have same : ({a, b, c, d} : Set V) = insert d {a, b, c} := by
    ext i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [same, Coplanar, vectorSpan_insert_eq_vectorSpan hd]
  exact coplanar_triple ℝ a b c

/-- Cross distances recover the scale factors without a center calculation. -/
theorem cross (dim : finrank ℝ V = 3) (inf : S.Infinite)
    (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T))
    (h : FixedRatio S a b u) (g : FixedRatio S c d v) :
    dist b d ^ 2 = u * v * dist a c ^ 2 ∧ v * dist b c ^ 2 = u * dist a d ^ 2 := by
  obtain ⟨o, ho⟩ := inf.nonempty
  obtain ⟨k, hk, hv, he⟩ := normal_unique dim inf escape ho (h.normal ho) (g.normal ho)
    (h.equation ho) (g.equation ho)
  have eq (x) : dist x d ^ 2 - v * dist x c ^ 2 =
      k * (dist x b ^ 2 - u * dist x a ^ 2) := by
    rw [g.residual ho, h.residual ho, hv, he, real_inner_smul_right]
    ring
  have ea := eq a
  have eb := eq b
  have ec := eq c
  have ed := eq d
  rw [dist_comm b a] at eb
  rw [dist_comm c b, dist_comm c a] at ec
  rw [dist_comm d c, dist_comm d b, dist_comm d a] at ed
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, zero_sub] at ea eb ec ed
  constructor <;> apply mul_left_cancel₀ hk
  · linear_combination (k * u * ea + k * eb - v * ec - ed) / 2
  · linear_combination (-k * u * ea - k * eb - v * ec - ed) / 2

theorem scale (dim : finrank ℝ V = 3) (inf : S.Infinite)
    (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T))
    (h : FixedRatio S a b u) (g : FixedRatio S c d v) :
    dist b c ^ 2 * dist b d ^ 2 = u ^ 2 * (dist a c ^ 2 * dist a d ^ 2) := by
  obtain ⟨bd, bc⟩ := cross dim inf escape h g
  rw [bd]
  linear_combination u * dist a c ^ 2 * bc

/-- A polynomial obstruction in the six sites alone. -/
theorem six_sites {e f : V} {t : ℝ} (dim : finrank ℝ V = 3) (inf : S.Infinite)
    (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T))
    (h : FixedRatio S a b u) (g : FixedRatio S c d v) (j : FixedRatio S e f t) :
    dist b c ^ 2 * dist b d ^ 2 * (dist a e ^ 2 * dist a f ^ 2) =
      dist b e ^ 2 * dist b f ^ 2 * (dist a c ^ 2 * dist a d ^ 2) := by
  rw [scale dim inf escape h g, scale dim inf escape h j]
  ring

end FixedRatio
end Max.Hypotheses.Electrostatics.Quartet
