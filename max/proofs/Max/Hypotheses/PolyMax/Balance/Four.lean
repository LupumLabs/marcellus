import Max.Hypotheses.PolyMax.Axial.Orbit
import Max.Hypotheses.PolyMax.Balance.Reflection
import Max.Hypotheses.Electrostatics.InvertedSites
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # At most four noncollinear sites

When the site count exceeds the affine dimension by at most two, deleting
one site leaves an affinely independent family. The proportionality lemma
for such a deletion identifies the other exceptional points with centers
after inversion. A line of centers through any two of them gives an arc
through either point. Thus one relatively isolated exceptional point
bounds the entire exceptional locus by two.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics EuclideanGeometry AffineSubspace Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y z : V} {j : ι}

omit [InnerProductSpace ℝ V] in
theorem independent_deletion [Nonempty ι] [NormedSpace ℝ V] (hp : Function.Injective p)
    (size : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 2) :
    ∃ a : ι, AffineIndependent ℝ (fun i : {i // i ≠ a} => p i) := by
  classical
  obtain ⟨s, sub, hs, ind⟩ := exists_affineIndependent ℝ V (Set.range p)
  let f : {i // p i ∈ s} ↪ s := ⟨fun i => ⟨p i, i.property⟩,
    fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h))⟩
  have basis := ind.comp_embedding f
  have range : Set.range (Subtype.val ∘ f) = s := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩
      exact i.property
    · intro hu
      obtain ⟨i, rfl⟩ := sub hu
      exact ⟨⟨i, hu⟩, rfl⟩
  haveI : Nonempty {i // p i ∈ s} := by
    rw [← Set.range_nonempty_iff_nonempty (f := Subtype.val ∘ f), range,
      ← affineSpan_nonempty (k := ℝ), hs, affineSpan_nonempty]
    exact Set.range_nonempty p
  have card := basis.finrank_vectorSpan_add_one
  rw [range, ← direction_affineSpan, hs, direction_affineSpan] at card
  have small : Fintype.card {i // p i ∉ s} ≤ 1 := by
    rw [Fintype.card_subtype_compl (fun i => p i ∈ s), ← card]
    omega
  have covered : ∃ a, ∀ i, i ≠ a → p i ∈ s := by
    by_cases all : ∀ i, p i ∈ s
    · exact ⟨Classical.arbitrary ι, fun i _ => all i⟩
    push Not at all
    obtain ⟨a, ha⟩ := all
    exact ⟨a, fun i hi => by_contra fun h =>
      hi (congrArg Subtype.val (Fintype.card_le_one_iff.mp small ⟨i, h⟩ ⟨a, ha⟩))⟩
  obtain ⟨a, ha⟩ := covered
  let e : {i // i ≠ a} ↪ s := ⟨fun i => ⟨p i, ha i i.property⟩,
    fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h))⟩
  exact ⟨a, ind.comp_embedding e⟩

section Deletion

variable [Nontrivial ι]

/-- Under an independent deletion, an exceptional point determines
the projective distance profile of the whole exceptional set. -/
theorem exceptional_iff_ratio (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ind : AffineIndependent ℝ (fun i : {i // i ≠ j} => p i))
    (hx : Exceptional p q x) (away : ∀ i, y ≠ p i) :
    Exceptional p q y ↔
      ∀ i k, dist y (p i) / dist x (p i) = dist y (p k) / dist x (p k) := by
  by_cases h : y = x
  · subst y
    simp [hx, fun i => div_self (dist_ne_zero.mpr (away i))]
  exact (hx.iff_center hp hq ind h).trans (inverted_center_iff hx.1.1 h)

/-- Two distinct centers of the inverted sites yield an injective
exceptional path continuous at the chosen endpoint. -/
theorem exceptional_path (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ind : AffineIndependent ℝ (fun i : {i // i ≠ j} => p i))
    (hx : Exceptional p q x) (hy : Exceptional p q y) (hz : Exceptional p q z)
    (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z) :
    ∃ f : ℝ → V, f 0 = y ∧ f 1 = z ∧ ContinuousAt f 0 ∧ Function.Injective f ∧
      ∀ t, Exceptional p q (f t) := by
  have cy := (hx.iff_center hp hq ind hyx).mp hy
  have cz := (hx.iff_center hp hq ind hzx).mp hz
  have inj := inversion_injective x (one_ne_zero : (1 : ℝ) ≠ 0)
  let L : ℝ → V := AffineMap.lineMap (inversion x 1 y) (inversion x 1 z)
  have cont : Continuous L := continuous_const.lineMap continuous_const continuous_id
  have h₀ : L 0 = inversion x 1 y := by simp [L]
  have h₁ : L 1 = inversion x 1 z := by simp [L]
  refine ⟨fun t => inversion x 1 (L t), ?_, ?_, ?_,
    inj.comp (AffineMap.lineMap_injective ℝ (inj.ne hyz)),
    fun t => hx.of_center hp (cy.line cz t)⟩
  · simp only [h₀, inversion_inversion x one_ne_zero]
  · simp only [h₁, inversion_inversion x one_ne_zero]
  · refine continuousAt_const.inversion continuousAt_const cont.continuousAt ?_
    rw [h₀]
    exact (inversion_eq_center one_ne_zero).not.mpr hyx

/-- Isolation is relative only to exceptional points. One such isolated
point rules out a third point anywhere on the exceptional locus. -/
theorem encard_of_isolated (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (size : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 2)
    (hy : Exceptional p q y) (iso : ∀ᶠ z in 𝓝 y, Exceptional p q z → z = y) :
    {x | Exceptional p q x}.encard ≤ 2 := by
  obtain ⟨j, ind⟩ := independent_deletion hp size
  by_cases small : {x | Exceptional p q x}.encard ≤ 1
  · exact small.trans (by norm_num)
  obtain ⟨x, hx, hxy⟩ := Set.exists_ne_of_one_lt_encard (lt_of_not_ge small) y
  have only : {z | Exceptional p q z} ⊆ {x, y} := by
    intro z hz
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    obtain ⟨f, h₀, _, cont, inj, he⟩ :=
      exceptional_path hp hq ind hx hy hz hxy.symm h.1 (Ne.symm h.2)
    have ht : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 y) := by
      rw [← h₀]
      exact cont.continuousWithinAt
    have localEq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t = 0 :=
      (ht.eventually iso).mono fun t h => inj ((h (he t)).trans h₀.symm)
    obtain ⟨t, eq, ne⟩ := (localEq.and (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from
      self_mem_nhdsWithin)).exists
    exact ne eq
  exact (Set.encard_mono only).trans (Set.encard_pair hxy).le

/-- With one isolated off-span point the whole exceptional set is
exactly the reflected pair. In particular their distances coincide. -/
theorem reflected_pair [FiniteDimensional ℝ V] (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0)
    (size : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 2)
    (hy : Equilibrium p q y) (off : y ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ z in 𝓝 y, Exceptional p q z → z = y) :
    {x | Exceptional p q x} = {y, reflection (affineSpan ℝ (Set.range p)) y} := by
  let A := affineSpan ℝ (Set.range p)
  have ey := exceptional_of_off_span hy off
  have er : Exceptional p q (reflection A y) :=
    reflect_exceptional (fun i => mem_affineSpan ℝ (Set.mem_range_self i)) ey
  have ne : y ≠ reflection A y := Ne.symm ((reflection_eq_self_iff y).not.mpr off)
  symm
  apply ((Set.finite_singleton (reflection A y)).insert y).eq_of_subset_of_encard_le
  · exact Set.pair_subset ey er
  rw [Set.encard_pair ne]
  exact encard_of_isolated hp hq size ey iso

end Deletion

section Space

variable {p : ι → Space} {x : Space}

/-- Collinear sites cannot have even one isolated equilibrium outside
the affine span. -/
theorem noncollinear_of_isolated [Nontrivial ι] (hp : Function.Injective p)
    (hx : x ∈ isolatedLocus p q) (off : x ∉ affineSpan ℝ (Set.range p)) :
    ¬ Collinear ℝ (Set.range p) := by
  intro col
  obtain ⟨o, u, hu, a, ha⟩ := Axial.parametrize col
  have line : Collinear ℝ (Set.range (Axial.point o u)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨o, u, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨t, add_comm _ _⟩
  have sites (i : ι) : p i ∈ Set.range (Axial.point o u) := ⟨a i, (ha i).symm⟩
  have mem : x ∈ Set.range (Axial.point o u) := ⟨_, (Axial.isolated_on_axis hu ha hx).symm⟩
  obtain ⟨i, k, ne⟩ := exists_pair_ne ι
  apply off
  exact (affineSpan_mono ℝ (Set.pair_subset (Set.mem_range_self i) (Set.mem_range_self k)))
    (line.mem_affineSpan_of_mem_of_ne (sites i) (sites k) mem (hp.ne ne))

/-- No noncollinearity or regularity is needed if just one off-span
point is isolated relative to the off-span equilibria. -/
theorem pair_four [Nontrivial ι] (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ 4)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x) :
    {y | Exceptional p q y} = {x, reflection (affineSpan ℝ (Set.range p)) x} := by
  have localEq : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x := by
    have op := (affineSpan ℝ (Set.range p)).closed_of_finiteDimensional.isOpen_compl
    filter_upwards [iso, op.mem_nhds off] with y h hy
    exact fun eq => h eq hy
  have nc := noncollinear_of_isolated hp (q := q) ⟨hx, localEq⟩ off
  have h := mt collinear_iff_finrank_le_one.mpr nc
  exact reflected_pair hp hq (by omega) hx off (localEq.mono fun _ h e => h e.1)

/-- Every configuration of at most four sites has at most two off-span
equilibria if they are isolated within that locus. -/
theorem off_span_four (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (size : Fintype.card ι ≤ 4)
    (iso : ∀ x, Equilibrium p q x → x ∉ affineSpan ℝ (Set.range p) →
      ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x) :
    {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}.encard ≤ 2 := by
  rcases Set.eq_empty_or_nonempty {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}
    with empty | ⟨x, hx, off⟩
  · simp [empty]
  haveI : Nontrivial ι := by
    by_contra hn
    haveI := not_nontrivial_iff_subsingleton.mp hn
    rcases isEmpty_or_nonempty ι with h | hi
    · have eventual : ∀ᶠ y in 𝓝[≠] x, y = x := by
        have op := (affineSpan ℝ (Set.range p)).closed_of_finiteDimensional.isOpen_compl
        filter_upwards [(iso x hx off).filter_mono nhdsWithin_le_nhds,
          mem_nhdsWithin_of_mem_nhds (op.mem_nhds off)] with y hy hmem
        exact hy ⟨fun i => isEmptyElim i, by simp [field]⟩ hmem
      obtain ⟨y, ey, ne⟩ := (eventual.and
        (show ∀ᶠ y in 𝓝[≠] x, y ≠ x from self_mem_nhdsWithin)).exists
      exact ne ey
    let i : ι := Classical.arbitrary ι
    have zero := (exceptional_of_off_span hx off).2
    have only : ∀ k ∈ Finset.univ, k ≠ i → weight p q x k = 0 := by
      intro k _ ne
      exact (ne (Subsingleton.elim k i)).elim
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) only] at zero
    exact (div_ne_zero (hq i) (pow_ne_zero 3 (dist_ne_zero.mpr (hx.1 i)))) zero
  have sub : {y | Equilibrium p q y ∧ y ∉ affineSpan ℝ (Set.range p)} ⊆
      {y | Exceptional p q y} := fun _ h => exceptional_of_off_span h.1 h.2
  refine (Set.encard_mono sub).trans ?_
  rw [pair_four hp hq size hx off (iso x hx off)]
  exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)

/-- The globally regular specialization, still allowing arbitrary
nonzero signs and lower-dimensional supports. -/
theorem off_span_four_regular (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (size : Fintype.card ι ≤ 4) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}.encard ≤ 2 :=
  off_span_four hp hq size fun x hx _ =>
    (reg x hx).isolated.mono fun _ h hy _ => h hy.2

end Space
end
end Max.Hypotheses.PolyMax.Balance
