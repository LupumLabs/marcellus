import Max.Hypotheses.PolyMax.Balance.Transverse.Fibers

/-! # A second count for singular exceptional points -/

namespace Max.Hypotheses.PolyMax.Balance.Transverse

open Electrostatics Five PowerKernel Module Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {x : V}

omit [FiniteDimensional ℝ V] in
/-- Finiteness of the exceptional set isolates every off-span root
among all physical equilibria. -/
theorem isolated (fin : {y | Exceptional p q y}.Finite) (off : x ∉ affineSpan ℝ (Set.range p)) :
    ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x := by
  have op := (affineSpan ℝ (Set.range p)).closed_of_finiteDimensional.isOpen_compl
  have away := (show ({y | Exceptional p q y} \ {x}).Finite from
    fin.sdiff).isClosed.isOpen_compl
  filter_upwards [op.mem_nhds off, away.mem_nhds (show x ∉ {y | Exceptional p q y} \ {x}
    by simp)] with y out ne
  intro hy
  by_contra h
  exact ne ⟨exceptional_of_off_span hy out, h⟩

/-- At most `k + 1` parameters on each nonconstant normalized line,
with one extra count when the corresponding tangent row belongs to
the same lifted distance space. -/
def ProfileBound (p : ι → V) (q : ι → ℝ) (x : V) (k : ℕ) : Prop :=
  ∀ (j : ι) (s : ι → ℝ), s j = 0 → s ≠ 0 →
    (∀ y, combine p y (fun i => weight p q x i * s i) = 0) →
    ∀ T U : Finset ℝ, U ⊆ T → (∀ t ∈ T, ∀ i, 0 < 1 + t * s i) →
      (∀ t ∈ T, row (2 / 3) (square p x) s t ∈ LinearMap.range (lift p x)) →
      (∀ t ∈ U, tangentRow (2 / 3) (square p x) s t ∈ LinearMap.range (lift p x)) →
      T.card + U.card ≤ k + 1

private theorem finite_bound (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Exceptional p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (fin : {y | Exceptional p q y}.Finite)
    {k : ℕ} (hk : ∀ _ : ι, 0 < k) (budget : ProfileBound p q x k)
    (T Z : Finset V) (ex : ∀ y ∈ T, Exceptional p q y)
    (sub : Z ⊆ T) (sing : ∀ y ∈ Z, ¬Nondegenerate p q y) :
    T.card + Z.card ≤ 2 * (k + 1) ∧
    (∀ y ∈ Z, y ∉ affineSpan ℝ (Set.range p) → T.card ≤ 2 * k) := by
  classical
  obtain ⟨u, hu⟩ := normal off
  have iso := isolated fin off
  rcases isEmpty_or_nonempty ι with empty | inhabited
  · haveI : Subsingleton V := by
      constructor
      intro y z
      exact sub_eq_zero.mp (kernel_zero hx hu iso (v := y-z) (c := 0) (Subsingleton.elim _ _))
    have hT := Finset.card_le_one_of_subsingleton T
    have hZ := Finset.card_le_card sub
    refine ⟨by omega, fun y hy _ => ?_⟩
    exact (sing y hy ⟨(ex y (sub hy)).1, fun _ _ _ => Subsingleton.elim _ _,
      fun z => ⟨z, Subsingleton.elim _ _⟩⟩).elim
  let j := Classical.arbitrary ι
  have E : ∀ y ∈ {z | Exceptional p q z}, Exceptional p q y := fun _ h => h
  obtain ⟨s, t, d, pos, nd, eq, alt⟩ := parameters hq j E hx
    (rank_of_card size hx off iso E)
  have same (y : V) (hy : y ∈ T) (w : V) (hw : w ∈ T) (ew : t w = t y) :
      ∃ c : ℝ, square p w = c • square p y := by
    refine ⟨d w / d y, ?_⟩
    rw [eq w (ex w hw), eq y (ex y hy), ew, smul_smul, div_mul_cancel₀ _ (nd y (ex y hy))]
  let U := (Z.filter fun y => y ∉ affineSpan ℝ (Set.range p)).image t
  have mark (y : V) (hy : y ∈ Z) (out : y ∉ affineSpan ℝ (Set.range p)) : t y ∈ U :=
    Finset.mem_image_of_mem t (Finset.mem_filter.mpr ⟨hy, out⟩)
  have inc : U ⊆ T.image t := Finset.image_mono t ((Finset.filter_subset _ Z).trans sub)
  have ij := lift_injective hx hu iso
  have twice := fiber_bound j hu ij sub t U mark same
  have each := fiber_bound j hu ij (T := T) (Z := ∅) (Finset.empty_subset T) t ∅
    (by simp) same
  simp only [Finset.card_empty, add_zero] at each
  suffices h : (T.image t).card + U.card ≤ k + 1 by
    refine ⟨twice.trans (Nat.mul_le_mul_left _ h), fun y hy out => ?_⟩
    have := Finset.card_pos.mpr (show U.Nonempty from ⟨_, mark y hy out⟩)
    omega
  rcases alt with all | ⟨fixed, ne, rel⟩
  · have single : T.image t ⊆ ({0} : Finset ℝ) := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_singleton.mpr (all y (ex y hy))
    have ht := Finset.card_le_card single
    rw [Finset.card_singleton] at ht
    have := Finset.card_le_card inc
    have := hk j
    omega
  let W := LinearMap.range (lift p x)
  have positive : ∀ a ∈ T.image t, ∀ i, 0 < 1 + a * s i := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    exact pos y (ex y hy)
  have rows : ∀ a ∈ T.image t, row (2 / 3) (square p x) s a ∈ W := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have h := square_mem hu y
    rw [eq y (ex y hy)] at h
    simpa only [inv_smul_smul₀ (nd y (ex y hy))] using W.smul_mem (d y)⁻¹ h
  have marks : ∀ a ∈ U, tangentRow (2 / 3) (square p x) s a ∈ W := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hy, out⟩ := Finset.mem_filter.mp hy
    have ey := ex y (sub hy)
    exact marked_row hq size hu ey (sing _ hy) out (isolated fin out) fixed ne
      (rel y) (pos _ ey) (eq _ ey)
  exact budget j s fixed ne rel _ _ inc positive rows marks

/-- Transfer a parameter count to the entire exceptional locus,
counting singular points twice. -/
theorem of_profile (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (fin : {y | Exceptional p q y}.Finite)
    {k : ℕ} (hk : ∀ _ : ι, 0 < k) (budget : ProfileBound p q x k) :
    {y | Exceptional p q y}.encard +
      {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.encard ≤ ↑(2 * (k + 1)) ∧
    (∀ y, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) →
      ¬Nondegenerate p q y → {z | Exceptional p q z}.encard ≤ ↑(2 * k)) := by
  have fs : {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.Finite :=
    fin.subset fun _ h => h.1
  rw [fin.encard_eq_coe_toFinset_card, fs.encard_eq_coe_toFinset_card]
  have bound := finite_bound hq size (exceptional_of_off_span hx off) off fin hk budget
    fin.toFinset fs.toFinset (fun _ h => fin.mem_toFinset.mp h)
    (fun _ h => fin.mem_toFinset.mpr (fs.mem_toFinset.mp h).1)
    (fun _ h => (fs.mem_toFinset.mp h).2)
  refine ⟨by exact_mod_cast bound.1, fun y eq out sing => ?_⟩
  exact_mod_cast bound.2 y (fs.mem_toFinset.mpr ⟨exceptional_of_off_span eq out, sing⟩) out

/-- Count the entire exceptional locus, with every singular point
counted a second time. Requires just finiteness and one off-span point. -/
theorem of_finite (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (fin : {y | Exceptional p q y}.Finite) :
    {y | Exceptional p q y}.encard +
      {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.encard ≤ ↑(2 * (finrank ℝ V + 1)) ∧
    (∀ y, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) →
      ¬Nondegenerate p q y → {z | Exceptional p q z}.encard ≤ ↑(2 * finrank ℝ V)) := by
  have hk (j : ι) : 0 < finrank ℝ V := by
    letI : Nontrivial V := ⟨x, p j, hx.1 j⟩
    exact finrank_pos
  apply of_profile hq size hx off fin hk
  intro j s fixed ne rel T U inc positive rows marks
  obtain ⟨u, hu⟩ := normal off
  have iso := isolated fin off
  have bound : T.card + U.card < (Finset.univ.image s).card := by
    by_contra! many
    apply ne
    apply slope_zero hq (exceptional_of_off_span hx off) hu iso fixed rel
    intro a
    exact mem_of_marked (by norm_num : (0 : ℝ) < 2 / 3) inc positive rows marks many
      (value (2 / 3) a)
  have n := Finset.card_image_le (s := Finset.univ) (f := s)
  rw [Finset.card_univ] at n
  omega

end
end Max.Hypotheses.PolyMax.Balance.Transverse
