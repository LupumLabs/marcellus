import Max.Hypotheses.Electrostatics.AffineLayer
import Max.Hypotheses.Electrostatics.Kelvin
import Max.Hypotheses.Electrostatics.SevenSystem
import Max.Hypotheses.Electrostatics.SpanningSites
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The zero-potential relations of seven sites

Require affine cancellation and vanishing second moment about every point.
On a common sphere the second condition is automatic. In dimension three
a spanning support of seven sites leaves at most three degrees of freedom.
Testing at the sites forces each nonzero relation to have support at least four.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open AffineSubspace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Componentwise complexification of a real space of scalar profiles. -/
def complexify (U : Submodule ℝ (ι → ℝ)) : Submodule ℂ (ι → ℂ) where
  carrier := {w | (fun i => (w i).re) ∈ U ∧ (fun i => (w i).im) ∈ U}
  zero_mem' := ⟨U.zero_mem, U.zero_mem⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨U.add_mem hv.1 hw.1, U.add_mem hv.2 hw.2⟩
  smul_mem' := by
    intro c v hv
    exact ⟨U.sub_mem (U.smul_mem c.re hv.1) (U.smul_mem c.im hv.2),
      U.add_mem (U.smul_mem c.re hv.2) (U.smul_mem c.im hv.1)⟩

private def splitParts (U : Submodule ℝ (ι → ℝ)) : complexify U ≃ₗ[ℝ] U × U where
  toFun w := (⟨fun i => (w.val i).re, w.property.1⟩, ⟨fun i => (w.val i).im, w.property.2⟩)
  invFun w := ⟨fun i => ⟨w.1.val i, w.2.val i⟩, w.1.property, w.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r z := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · exact Complex.smul_re r (z.val i)
    · exact Complex.smul_im r (z.val i)

theorem finrank_complexify (U : Submodule ℝ (ι → ℝ)) :
    Module.finrank ℂ (complexify U) = Module.finrank ℝ U := by
  have h := (splitParts U).finrank_eq
  rw [finrank_real_of_complex, Module.finrank_prod] at h
  omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {c : V}

/-- The affine moment map, including the constant coordinate. -/
def moments (p : ι → V) : (ι → ℝ) →ₗ[ℝ] ℝ × V where
  toFun w := (∑ i, w i, ∑ i, w i • p i)
  map_add' := by
    intro v w
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk]
  map_smul' := by
    intro a w
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.mul_sum, ← Finset.smul_sum,
      RingHom.id_apply, Prod.smul_mk]

theorem mem_moments {w : ι → ℝ} : w ∈ LinearMap.ker (moments p) ↔ Relation p w := by
  rw [LinearMap.mem_ker]
  exact Prod.mk.injEq .. ▸ Iff.rfl

theorem range_moments (span : affineSpan ℝ (Set.range p) = ⊤) (a : ι) :
    LinearMap.range (moments p) = ⊤ := by
  classical
  let R := LinearMap.range (moments p)
  have site (i : ι) : ((1 : ℝ), p i) ∈ R := by
    refine ⟨Pi.single i 1, ?_⟩
    simp [moments, Pi.single_apply]
  have h : vectorSpan ℝ (Set.range p) ≤ R.comap (LinearMap.inr ℝ ℝ V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change ((0 : ℝ), p i - p j) ∈ R
    simpa using R.sub_mem (site i) (site j)
  rw [← direction_affineSpan, span, direction_top] at h
  apply top_unique
  rintro ⟨s, v⟩ _
  have hv : ((0 : ℝ), v - s • p a) ∈ R := h (Submodule.mem_top)
  simpa [R] using R.add_mem hv (R.smul_mem s (site a))

/-- Include the squared-distance test before complexification. -/
def zeroRelations (p : ι → V) : Submodule ℝ (ι → ℝ) where
  carrier := {w | w ∈ LinearMap.ker (moments p) ∧ ∀ x : V, ∑ i, w i * dist x (p i) ^ 2 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := fun hv hw => ⟨Submodule.add_mem _ hv.1 hw.1, fun x => by
    simp [add_mul, Finset.sum_add_distrib, hv.2 x, hw.2 x]⟩
  smul_mem' := fun c _ hw => ⟨Submodule.smul_mem _ c hw.1, fun x => by
    simp [mul_assoc, ← Finset.mul_sum, hw.2 x]⟩

def relations (p : ι → V) := complexify (zeroRelations p)

theorem finrank_affine [FiniteDimensional ℝ V] (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤) :
    Module.finrank ℝ (LinearMap.ker (moments p)) = 3 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have eq := (moments p).finrank_range_add_finrank_ker
  rw [range_moments span a, finrank_top, Module.finrank_prod, Module.finrank_self,
    dim, Module.finrank_pi, size] at eq
  omega

/-- On a common sphere, squared distances annihilate all affine relations. -/
theorem dist_sq_relation (hc : Center p c) {w : ι → ℝ} (hw : Relation p w) (x : V) :
    ∑ i, w i * dist x (p i) ^ 2 = 0 := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp
  obtain ⟨a⟩ := hne
  have expand (i : ι) :
      w i * dist x (p i) ^ 2 =
        w i * (‖x - c‖ ^ 2 + 2 * inner ℝ (x - c) c + dist c (p a) ^ 2) -
          2 * inner ℝ (x - c) (w i • p i) := by
    rw [dist_eq_norm, ← sub_add_sub_cancel x c (p i), norm_add_sq_real,
      ← dist_eq_norm c (p i), hc i a, inner_sub_right, real_inner_smul_right]
    ring
  simp only [expand, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← inner_sum, hw.1, hw.2, inner_zero_right, zero_mul, mul_zero, sub_zero]

theorem sphere_relations (hc : Center p c) :
    zeroRelations p = LinearMap.ker (moments p) :=
  le_antisymm (fun _ h => h.1) fun _ h => ⟨h, dist_sq_relation hc (mem_moments.mp h)⟩

theorem dist_sq_complex {w : ι → ℂ} (hw : w ∈ relations p) (x : V) :
    ∑ i, w i * (dist x (p i) : ℂ) ^ 2 = 0 := by
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] using
        hw.1.2 x
  · simpa only [Complex.im_sum, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, Complex.zero_im] using
        hw.2.2 x

private theorem four_sites (hp : Function.Injective p)
    {w : ι → ℝ} (hw : w ∈ zeroRelations p) (ne : w ≠ 0) :
    4 ≤ (Finset.univ.filter fun i => w i ≠ 0).card := by
  let s := Finset.univ.filter fun i => w i ≠ 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have pos : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  rw [← show s.attach.card = s.card from Finset.card_attach]
  refine AffineLayer.four_le (p := fun i : s => p i) (q := fun i => w i)
    (Finset.attach_nonempty_iff.mpr pos) (hp.comp Subtype.val_injective)
    (fun i => (Finset.mem_filter.mp i.property).2) ?_ ?_
  · rw [Finset.sum_attach s w]
    exact (Finset.sum_filter_of_ne (fun _ _ h => h)).trans (mem_moments.mp hw.1).1
  · intro x
    simp_rw [dist_comm _ x]
    rw [Finset.sum_attach s (fun i => w i * dist x (p i) ^ 2)]
    exact (Finset.sum_filter_of_ne (fun _ _ h => left_ne_zero_of_mul h)).trans
      (hw.2 x)

/-- Real and imaginary parts separately satisfy the second-moment test. -/
theorem support_four (hp : Function.Injective p) {w : ι → ℂ} (hw : w ∈ relations p)
    (ne : w ≠ 0) : 4 ≤ (Finset.univ.filter fun i => w i ≠ 0).card := by
  have part : (fun i => (w i).re) ≠ 0 ∨ (fun i => (w i).im) ≠ 0 := by
    by_contra! h
    exact ne (funext fun i => Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  rcases part with re | im
  · apply (four_sites hp hw.1 re).trans
    apply Finset.card_le_card
    exact Finset.monotone_filter_right _ fun i _ h e => h (by simp [e])
  · apply (four_sites hp hw.2 im).trans
    apply Finset.card_le_card
    exact Finset.monotone_filter_right _ fun i _ h e => h (by simp [e])

theorem sparse_relations (size : Fintype.card ι = 7)
    (hp : Function.Injective p) : Sparse (relations p) := by
  intro w hw ne
  have n := support_four hp hw ne
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i = 0)
  rw [Finset.card_univ, size] at hn
  simp only [ne_eq] at n
  omega

variable {q : ι → ℝ} {x y : V}

theorem distance_ratio (hq : ∀ i, q i ≠ 0) {i k : ι}
    (hx : Exceptional p q x) (hy : Exceptional p q y)
    (hi : weight p q y i / weight p q y k = weight p q x i / weight p q x k) :
    dist y (p i) / dist x (p i) = dist y (p k) / dist x (p k) := by
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  have hx' (j : ι) := dist_ne_zero.mpr (hx.1.1 j)
  have hy' (j : ι) := dist_ne_zero.mpr (hy.1.1 j)
  simp only [weight] at hi
  rw [div_pow, div_pow]
  field_simp [hx', hy', hq] at hi ⊢
  linear_combination -hi

/-- An infinite exceptional set supplies infinitely many values of a
single coordinate ratio, for any fixed denominator site. -/
theorem infinite_ratio (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    {S : Set V} (ex : ∀ x ∈ S, Exceptional p q x) (inf : S.Infinite) (k : ι) :
    ∃ j, ((fun x => weight p q x j / weight p q x k) '' S).Infinite := by
  let F (x : V) (j : ι) := weight p q x j / weight p q x k
  by_contra! finite
  have each (j : ι) : ((fun x => F x j) '' S).Finite := finite j
  have image : (F '' S).Finite := by
    apply (Set.Finite.pi' each).subset
    rintro _ ⟨x, hx, rfl⟩ j
    exact ⟨x, hx, rfl⟩
  apply inf
  refine Set.Finite.of_finite_fibers F image ?_
  rintro _ ⟨x, hx, rfl⟩
  have partner (y : V) (hy : y ∈ S) (eq : F y = F x) (hne : y ≠ x) :
      ∃ c, Center p c ∧ y = EuclideanGeometry.inversion c (dist c (p k)) x := by
    have h (i : ι) := distance_ratio hq (ex x hx) (ex y hy) (congrFun eq i)
    exact sphere_of_ratio span (ex x hx).1.1 hne (fun i j => (h i).trans (h j).symm) k
  by_cases sphere : ∃ c, Center p c
  · obtain ⟨c, hc⟩ := sphere
    apply ((Set.finite_singleton (EuclideanGeometry.inversion c (dist c (p k)) x)).insert x).subset
    rintro y ⟨hy, eq⟩
    by_cases h : y = x
    · exact Set.mem_insert_iff.mpr (.inl h)
    obtain ⟨a, ha, inv⟩ := partner y hy eq h
    rw [hc.unique ha span] at inv
    exact Set.mem_insert_iff.mpr (.inr inv)
  apply (Set.finite_singleton x).subset
  rintro y ⟨hy, eq⟩
  by_contra h
  obtain ⟨a, ha, _⟩ := partner y hy eq h
  exact sphere ⟨a, ha⟩

theorem weight_mem (he : Exceptional p q x) (zero : Kelvin.potential p q x = 0) :
    weight p q x ∈ zeroRelations p := by
  refine ⟨mem_moments.mpr ((exceptional_iff ..).mp he).2, fun y => ?_⟩
  simpa only [mul_comm, dist_comm] using (Kelvin.second_moment he y).trans zero

/-- Fix one cube root per charge for the whole physical family. Dividing
it by the real distance gives a solution whose cubes are the weights. -/
theorem lift_physical (he : Exceptional p q x) (zero : Kelvin.potential p q x = 0)
    {r : ι → ℂ} (hr : ∀ i, r i ^ 3 = (q i : ℂ)) (nr : ∀ i, r i ≠ 0) :
    ∃ t, Solution (relations p) (fun i => r i ^ 2) t ∧
      ∀ i, cube t i = (weight p q x i : ℂ) := by
  let t (i : ι) := r i / (dist x (p i) : ℂ)
  have d (i : ι) : (dist x (p i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (dist_ne_zero.mpr (he.1.1 i))
  have eq (i : ι) : cube t i = (weight p q x i : ℂ) := by
    rw [cube, weight, Complex.ofReal_div, Complex.ofReal_pow]
    unfold t
    rw [div_pow, hr]
  refine ⟨t, ⟨fun i => div_ne_zero (nr i) (d i), ?_, ?_⟩, eq⟩
  · change (fun i => (cube t i).re) ∈ zeroRelations p ∧
      (fun i => (cube t i).im) ∈ zeroRelations p
    simp only [eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨weight_mem he zero, (zeroRelations p).zero_mem⟩
  · intro w hw
    refine (Finset.sum_congr rfl ?_).trans (dist_sq_complex hw x)
    intro i _
    unfold t
    field_simp [nr, d]

/-- Keep the varying pair fixed when passing to complex solutions. -/
theorem lift_ratios_in (hq : ∀ i, q i ≠ 0) {S : Set V}
    (ex : ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0)
    {L : Submodule ℂ (ι → ℂ)} (sub : ∀ x ∈ S, (fun i => (weight p q x i : ℂ)) ∈ L)
    {j k : ι} (inf : ((fun x => weight p q x j / weight p q x k) '' S).Infinite) :
    ∃ a : ι → ℂ, (∀ i, a i ≠ 0) ∧
      (∀ i, a i ^ 3 = (q i : ℂ) ^ 2) ∧ (ratios (relations p) L a j k).Infinite := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (q i : ℂ) (by decide : 0 < 3)
  have nr (i : ι) : r i ≠ 0 := fun h => (Complex.ofReal_ne_zero.mpr (hq i))
    (by rw [← hr i, h, zero_pow (by decide : (3 : ℕ) ≠ 0)])
  refine ⟨fun i => r i ^ 2, fun i => pow_ne_zero 2 (nr i),
    fun i => by rw [← hr, ← pow_mul, ← pow_mul, Nat.mul_comm],
    (inf.image Complex.ofReal_injective.injOn).mono ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨t, ht, eq⟩ := lift_physical (ex x hx).1 (ex x hx).2 hr nr
  exact ⟨t, ht, (funext eq).symm ▸ sub x hx, by rw [eq, eq, Complex.ofReal_div]⟩

theorem lift_charged_ratios (hq : ∀ i, q i ≠ 0) {S : Set V}
    (ex : ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0)
    {j k : ι} (inf : ((fun x => weight p q x j / weight p q x k) '' S).Infinite) :
    ∃ a : ι → ℂ, (∀ i, a i ≠ 0) ∧
      (∀ i, a i ^ 3 = (q i : ℂ) ^ 2) ∧ (ratios (relations p) (relations p) a j k).Infinite := by
  apply lift_ratios_in hq ex _ inf
  intro x hx
  exact ⟨weight_mem (ex x hx).1 (ex x hx).2, (zeroRelations p).zero_mem⟩

theorem lift_ratios (hq : ∀ i, q i ≠ 0) {S : Set V}
    (ex : ∀ x ∈ S, Exceptional p q x ∧ Kelvin.potential p q x = 0)
    {j k : ι} (inf : ((fun x => weight p q x j / weight p q x k) '' S).Infinite) :
    ∃ a : ι → ℂ, (∀ i, a i ≠ 0) ∧ (ratios (relations p) (relations p) a j k).Infinite := by
  obtain ⟨a, ha, _, vary⟩ := lift_charged_ratios hq ex inf
  exact ⟨a, ha, vary⟩

/-- An infinite physical set at zero potential supplies a varying ratio
in the complex weight system with a single fixed coefficient vector. -/
theorem physical_reduction (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : Set.Infinite {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}) :
    ∃ a : ι → ℂ, (∀ i, a i ≠ 0) ∧ Many (relations p) (relations p) a := by
  obtain ⟨_, k, _⟩ := nonempty_of_affineSpan_eq_top ℝ V V span
  obtain ⟨j, hj⟩ := infinite_ratio hq span (fun x hx => hx.1) inf k
  obtain ⟨a, ha, many⟩ := lift_ratios hq (fun _ hx => hx) hj
  exact ⟨a, ha, j, k, many⟩

end
end Max.Hypotheses.Electrostatics.SevenSystem
