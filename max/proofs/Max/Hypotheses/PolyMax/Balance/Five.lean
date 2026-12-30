import Max.Hypotheses.PolyMax.Balance.Five.Rank
import Max.Hypotheses.PolyMax.Balance
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Five signed sites and the off-span locus

One isolated off-span equilibrium bounds the full exceptional locus
by eight for at most five nonzero signed charges in three dimensions.
Neither site independence nor regularity is required. In particular
there are at most eight isolated off-span equilibria unconditionally.

The general theorem `Five.encard_of_weight_rank` allows any number of
nonzero charges in any finite dimension. The exceptional family must
contain an isolated off-span equilibrium and have weight rank at most two.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics Module Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {q : ι → ℝ}

/-- In dimension d, at most d + 2 sites force weight rank at most two
once an isolated off-span equilibrium exists. Isolation is relative
only to other off-span equilibria. -/
theorem Five.encard_of_size {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {p : ι → V} {x : V}
    (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ finrank ℝ V + 2)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x) :
    {y | Exceptional p q y}.encard ≤ ↑(2 * (finrank ℝ V + 1)) := by
  have localEq : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x := by
    have op := (affineSpan ℝ (Set.range p)).closed_of_finiteDimensional.isOpen_compl
    filter_upwards [iso, op.mem_nhds off] with y h hy
    exact fun eq => h eq hy
  have ex := exceptional_of_off_span hx off
  exact encard_of_weight_rank hq (fun _ h => h) ex off localEq
    (rank_of_card size ex off localEq (fun _ h => h))

variable {p : ι → Space} {x : Space}

/-- One isolated off-span root controls every exceptional point,
including those on the affine span. -/
theorem exceptional_five (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ 5)
    (hx : Equilibrium p q x) (off : x ∉ affineSpan ℝ (Set.range p))
    (iso : ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x) :
    {y | Exceptional p q y}.encard ≤ 8 := by
  have dim : finrank ℝ Space = 3 := by simp [Space]
  simpa [dim] using Five.encard_of_size hq (by rwa [dim]) hx off iso

/-- At most eight isolated off-span equilibria, also in the presence
of nonisolated equilibria elsewhere. -/
theorem isolated_off_span_five (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ 5) :
    {x | x ∈ isolatedLocus p q ∧ x ∉ affineSpan ℝ (Set.range p)}.encard ≤ 8 := by
  rcases Set.eq_empty_or_nonempty {x | x ∈ isolatedLocus p q ∧ x ∉ affineSpan ℝ (Set.range p)}
    with empty | ⟨x, ⟨hx, iso⟩, off⟩
  · simp [empty]
  exact (Set.encard_mono (fun _ h => exceptional_of_off_span h.1.1 h.2)).trans
    (exceptional_five hq size hx off (iso.mono fun _ h e _ => h e))

/-- If the off-span equilibria are relatively isolated, the full
off-span count is at most eight. -/
theorem off_span_five (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ 5)
    (iso : ∀ x, Equilibrium p q x → x ∉ affineSpan ℝ (Set.range p) →
      ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∉ affineSpan ℝ (Set.range p) → y = x) :
    {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}.encard ≤ 8 := by
  rcases Set.eq_empty_or_nonempty {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}
    with empty | ⟨x, hx, off⟩
  · simp [empty]
  exact (Set.encard_mono (fun _ h => exceptional_of_off_span h.1 h.2)).trans
    (exceptional_five hq size hx off (iso x hx off))

/-- The globally regular specialization. -/
theorem off_span_five_regular (hq : ∀ i, q i ≠ 0) (size : Fintype.card ι ≤ 5)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (Set.range p)}.encard ≤ 8 :=
  off_span_five hq size fun x hx _ => (reg x hx).isolated.mono fun _ h hy _ => h hy.2

end
end Max.Hypotheses.PolyMax.Balance
