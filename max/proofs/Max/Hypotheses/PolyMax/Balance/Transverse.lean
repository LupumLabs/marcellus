import Max.Hypotheses.PolyMax.Balance.Transverse.Count

/-! # Automatic regularity near the off-span bound

With at most d + 2 sites in dimension d, one isolated off-span
equilibrium gives a bound of 2(d + 1) on the entire exceptional set
counting every singular point twice. If the distinct count exceeds
2d, every off-span root is regular.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics Module Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {x : V}

/-- At most one more site than the ambient dimension forces regularity
of any isolated off-span equilibrium. -/
theorem regular_of_size_one [Nonempty ι] (hq : ∀ i, q i ≠ 0)
    (size : Fintype.card ι ≤ finrank ℝ V + 1)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x) : Nondegenerate p q x := by
  have h := Transverse.nullity_bound hq hx off iso
  have zero : finrank ℝ (LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap) = 0 := by omega
  have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
  exact ⟨hx, inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- The full exceptional set with every singular point charged twice.
Only one off-span root needs to be isolated. -/
theorem exceptional_double (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x) :
    {y | Exceptional p q y}.encard +
      {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.encard ≤ ↑(2 * (finrank ℝ V + 1)) := by
  have h := Five.encard_of_size hq size hx off iso
  exact (Transverse.of_finite hq size hx off
    (Set.encard_lt_top_iff.mp (h.trans_lt (ENat.coe_lt_top _)))).1

/-- Within one point of the maximum, all off-span roots are regular.
The hypothesis on the count includes exceptional points in the span. -/
theorem regular_of_many (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x)
    (many : ↑(2 * finrank ℝ V) < {z | Exceptional p q z}.encard) :
    ∀ y, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → Nondegenerate p q y := by
  have h := Five.encard_of_size hq size hx off iso
  have fin := Set.encard_lt_top_iff.mp (h.trans_lt (ENat.coe_lt_top _))
  intro y eq out
  by_contra sing
  exact many.not_ge ((Transverse.of_finite hq size hx off fin).2 y eq out sing)

/-- At equality, every exceptional point is regular. -/
theorem regular_of_maximal (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x)
    (eq : {z | Exceptional p q z}.encard = ↑(2 * (finrank ℝ V + 1))) :
    ∀ y, Exceptional p q y → Nondegenerate p q y := by
  have h := exceptional_double hq size hx off iso
  rw [eq] at h
  have zero : {y | Exceptional p q y ∧ ¬Nondegenerate p q y}.encard ≤ 0 := by
    apply (ENat.add_le_add_iff_left (ENat.coe_lt_top (2 * (finrank ℝ V + 1))).ne).mp
    rwa [add_zero]
  intro y hy
  by_contra sing
  have bad : {z | Exceptional p q z ∧ ¬Nondegenerate p q z}.Nonempty := ⟨y, hy, sing⟩
  exact (Set.encard_pos.mpr bad).not_ge zero

section Three

variable {p : ι → Space}

/-- The five-site case, with singular points of the isolated off-span
locus counted twice. -/
theorem isolated_off_span_double_five (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ 5) :
    {y | y ∈ isolatedLocus p q ∧ y ∉ affineSpan ℝ (Set.range p)}.encard +
    {y | y ∈ isolatedLocus p q ∧ y ∉ affineSpan ℝ (Set.range p) ∧
      ¬Nondegenerate p q y}.encard ≤ 8 := by
  let A := {y | y ∈ isolatedLocus p q ∧ y ∉ affineSpan ℝ (Set.range p)}
  let B := {y | y ∈ isolatedLocus p q ∧ y ∉ affineSpan ℝ (Set.range p) ∧ ¬Nondegenerate p q y}
  change A.encard + B.encard ≤ 8
  rcases Set.eq_empty_or_nonempty A with empty | ⟨x, ⟨hx, iso⟩, off⟩
  · have sub : B ⊆ A := fun _ h => ⟨h.1, h.2.1⟩
    rw [empty] at sub
    simp [empty, Set.eq_empty_of_subset_empty sub]
  have dim : finrank ℝ Space = 3 := by simp [Space]
  have h := exceptional_double hq (by rwa [dim]) hx off (iso.mono fun _ e hy _ => e hy)
  have sub : A ⊆ {y | Exceptional p q y} :=
    fun _ h => exceptional_of_off_span h.1.1 h.2
  have mark : B ⊆ {y | Exceptional p q y ∧ ¬Nondegenerate p q y} :=
    fun _ h => ⟨sub ⟨h.1, h.2.1⟩, h.2.2⟩
  exact (add_le_add (Set.encard_mono sub) (Set.encard_mono mark)).trans (by simpa [dim] using h)

/-- Seven isolated off-span points already force regularity at
every off-span equilibrium. -/
theorem off_span_five_of_seven (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ 5)
    (many : 7 ≤ {y | y ∈ isolatedLocus p q ∧ y ∉ affineSpan ℝ (Set.range p)}.encard) :
    ∀ y, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → Nondegenerate p q y := by
  obtain ⟨x, ⟨hx, iso⟩, off⟩ := Set.encard_pos.mp (lt_of_lt_of_le (by norm_num) many)
  have dim : finrank ℝ Space = 3 := by simp [Space]
  apply regular_of_many hq (by rwa [dim]) hx off (iso.mono fun _ e hy _ => e hy)
  have sub : {y | y ∈ isolatedLocus p q ∧ y ∉ affineSpan ℝ (Set.range p)} ⊆
      {y | Exceptional p q y} := fun _ h => exceptional_of_off_span h.1.1 h.2
  exact lt_of_lt_of_le (by norm_num [dim]) (many.trans (Set.encard_mono sub))

end Three
end
end Max.Hypotheses.PolyMax.Balance
