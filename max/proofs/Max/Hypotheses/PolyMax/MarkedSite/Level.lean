import Max.Hypotheses.PolyMax.MarkedSite.Circle
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane

/-! # Finiteness on all nonzero levels without collinear triples

Invert at an active site and keep the center in the new array. On a
fixed nonzero potential level its correcting charge is active. At this
marked site a collinear triple or a concyclic quartet would pull back
to a collinear triple in the original array.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Module Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : Option ι → Space} {q : Option ι → ℝ}
  {A : Finset (Option ι)}

private theorem center (mark : none ∈ A) :
    p none ∈ correctedSites p '' (A : Set (Option ι)) :=
  ⟨none,mark,inversion_self _ _⟩

private theorem span_le (p : Option ι → Space) (mark : none ∈ A) :
    affineSpan ℝ (p '' (A : Set (Option ι))) ≤
      affineSpan ℝ (correctedSites p '' (A : Set (Option ι))) := by
  rw [affineSpan_le]
  rintro _ ⟨i,hi,rfl⟩
  have mem := mapsTo_inversion_affineSubspace_of_mem (R := 1)
    (subset_affineSpan ℝ _ (center (p := p) mark))
    (subset_affineSpan ℝ _ (mem_image_of_mem (correctedSites p) hi))
  change inversion (p none) 1 (inversion (p none) 1 (p i)) ∈ _ at mem
  rwa [inversion_inversion _ one_ne_zero] at mem

/-- Inversion preserves a line through the inversion center. -/
theorem line_pullback (mark : none ∈ A)
    (line : Collinear ℝ (correctedSites p '' (A : Set (Option ι)))) :
    Collinear ℝ (p '' (A : Set (Option ι))) := by
  have sub := AffineSubspace.direction_le (span_le p mark)
  rw [direction_affineSpan,direction_affineSpan] at sub
  exact collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono sub).trans line.finrank_le_one)

/-- A circle through the inversion center pulls back to a line off that center. -/
theorem circle_pullback [DecidableEq ι] (hp : Function.Injective p) (mark : none ∈ A)
    (other : (A.erase none).Nonempty)
    (circle : Concyclic (correctedSites p '' (A : Set (Option ι)))) :
    Collinear ℝ (p '' (↑(A.erase none) : Set (Option ι))) := by
  obtain ⟨⟨c,R,sphere⟩,plane⟩ := circle
  have radius := sphere _ (center mark)
  rw [dist_comm] at radius
  have hc : c ≠ p none := by
    intro eq
    obtain ⟨i,hi⟩ := other
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    apply (correctedSites_injective hp).ne ne
    rw [show correctedSites p none = p none from inversion_self ..,← eq]
    apply dist_eq_zero.mp
    exact (sphere _ (mem_image_of_mem _ mem)).trans (radius.symm.trans (dist_eq_zero.mpr eq))
  let H := AffineSubspace.perpBisector (p none) (inversion (p none) 1 c)
  have old : affineSpan ℝ (p '' (↑(A.erase none) : Set (Option ι))) ≤ H := by
    rw [affineSpan_le]
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    have hit := (inversion_mem_perpBisector_inversion_iff one_ne_zero
      ((correctedSites_injective hp).ne ne) (show c ≠ correctedSites p none by
        simpa [correctedSites] using hc)).mpr
      ((sphere _ (mem_image_of_mem _ mem)).trans (by simpa [correctedSites] using radius.symm))
    simp only [correctedSites,Function.comp_apply,inversion_self,
      inversion_inversion _ one_ne_zero] at hit
    exact hit
  have miss : p none ∉ H := by
    intro mem
    have eq := AffineSubspace.mem_perpBisector_iff_dist_eq.mp mem
    rw [dist_self] at eq
    exact hc ((inversion_eq_center one_ne_zero).mp (dist_eq_zero.mp eq.symm).symm)
  have strict := lt_of_le_not_ge
    ((affineSpan_mono ℝ (image_mono (show (↑(A.erase none) : Set (Option ι)) ⊆
      (A : Set (Option ι)) from Finset.erase_subset ..))).trans (span_le p mark))
    (fun rev => miss (old (rev (subset_affineSpan ℝ _ (center mark)))))
  have lower := Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty
    strict ((image_nonempty.mpr (Finset.coe_nonempty.mpr other)).affineSpan ℝ))
  rw [direction_affineSpan,direction_affineSpan] at lower
  have upper := plane.finrank_le_two
  exact collinear_iff_finrank_le_one.mpr (by omega)

private theorem finite_at_level [Fintype ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (line : ∀ A : Finset (Option ι), A.card = 3 → ¬ Collinear ℝ (p '' (A : Set (Option ι))))
    {L : ℝ} (hL : L ≠ 0) : {x | Exceptional p q x ∧ potential p q x = L}.Finite := by
  classical
  have fin := finite_circle (j := none) (correctedSites_injective hp)
    (correctedCharges_ne_zero hp hq hL)
    (fun A mark size col => line A size (line_pullback mark col)) (by
      intro A mark size circle
      have card : (A.erase none).card = 3 := by rw [Finset.card_erase_of_mem mark,size]
      exact line _ card (circle_pullback hp mark (Finset.card_pos.mp (by omega)) circle))
  refine Set.Finite.of_injOn (f := inversion (p none) 1) ?_
    (inversion_injective _ one_ne_zero).injOn fin
  rintro x ⟨hx,h⟩
  exact (transfer_corrected hp hx h).1.1

/-- A nonzero level carrying infinitely many equilibria requires a
collinear triple. The finiteness conclusion combines *all* nonzero
levels and needs no hypothesis on circles. -/
theorem finite_nonzero [Fintype ι] {p : ι → Space} {q : ι → ℝ}
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (line : ∀ A : Finset ι, A.card = 3 → ¬ Collinear ℝ (p '' (A : Set ι))) :
    {x | Equilibrium p q x ∧ potential p q x ≠ 0}.Finite := by
  classical
  rcases isEmpty_or_nonempty ι with empty|h
  · simp [potential]
  obtain ⟨j⟩ := h
  let e := Equiv.optionSubtypeNe j
  have exc : {x | Exceptional p q x ∧ potential p q x ≠ 0}.Finite := by
    by_contra inf
    obtain ⟨L,many⟩ := infinite_equilibrium_level (p := p) (q := q) (fun _ h => h.1.1) inf
    obtain ⟨_,⟨_,nz⟩,eq⟩ := many.nonempty
    have hL := eq.symm.trans_ne nz
    apply many
    apply (finite_at_level (p := p ∘ e) (q := q ∘ e) (hp.comp e.injective)
      (fun i => hq (e i)) (fun A size => by
        have col := line (A.map e.toEmbedding) (by simpa using size)
        rw [Finset.coe_map,image_image] at col
        exact col) hL).subset
    rintro x ⟨⟨hx,_⟩,lvl⟩
    exact ⟨⟨⟨fun i => hx.1.1 (e i),
      (e.sum_comp (fun i => weight p q x i • (x-p i))).trans hx.1.2⟩,
      (e.sum_comp (weight p q x)).trans hx.2⟩,
      (e.sum_comp (fun i => q i / dist x (p i))).trans lvl⟩
  refine ((finite_nonexceptional hp hq).union exc).subset ?_
  rintro x ⟨hx,h⟩
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inl ⟨hx,nz⟩
  exact .inr ⟨⟨hx,not_ne_iff.mp nz⟩,h⟩

end
end Max.Hypotheses.PolyMax.MarkedSite
