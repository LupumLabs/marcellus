import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Affine

/-! # Finite distance image across all potential levels

At nonzero level, a charged section containing the marked point
but omitting the added center would pull back to a compatible circle.
The frozen ratio to the center is the reciprocal squared distance
in the original chart, up to a positive constant.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Set Freezing

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {j : ι}

namespace Resonance

/-- A site on no circle passing the charge tests. Lines are unrestricted. -/
def Outside (p : ι → Space) (q : ι → ℝ) (j : ι) : Prop :=
  ∀ A, j ∈ A → ¬Circle p q A

theorem Outside.of_no_circle
    (h : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬Concyclic (p '' (A : Set ι))) :
    Outside p q j := by
  classical
  intro A hj circle
  obtain ⟨B,left,right,card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr hj) (by simp : ({j} : Finset ι).card ≤ 4) circle.four
  exact h _ (left (Finset.mem_singleton_self _)) card (circle.circle.subset (image_mono right))

private theorem zero_distance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (out : Outside p q j) :
    ((fun x => dist x (p j)^2) '' {x | Exceptional p q x ∧ potential p q x = 0}).Finite := by
  let e := stdOrthonormalBasis ℝ Space
  have small : {x | ∃ r u, Sheet e p q r u ∧ gap e r (p j) = x}.Finite := by
    by_contra inf
    obtain ⟨A,hj,hA,cyc⟩ := circle_of_infinite_gap e hp hq inf
    exact out A hj ⟨hA.four,cyc,hA.balance,hA.quartet hp⟩
  apply Set.Finite.of_injOn (f := Complex.ofReal) _ Complex.ofReal_injective.injOn small
  rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
  exact ⟨_,_,physical e hx hz,real_gap e x (p j)⟩

private theorem nonzero_distance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (out : Outside p q j) {L : ℝ} (ne : L ≠ 0) :
    ((fun x => dist x (p j)^2) '' {x | Exceptional p q x ∧ potential p q x = L}).Finite := by
  obtain ⟨c,off⟩ := (finite_range p).exists_notMem
  let P := correctedSites (addCenter c p)
  let Q := correctedCharges (addCenter c p) (addZero q) L
  have inj : Function.Injective P := correctedSites_injective (injective hp off)
  have act : ∀ i, Q i ≠ 0 := by
    rintro (_|i)
    · exact neg_ne_zero.mpr ne
    exact div_ne_zero (hq i) (dist_ne_zero.mpr (show p i ≠ c from fun h => off ⟨i,h⟩))
  have fix (B) (hB : ChargedRound P Q B) (hit : some j ∈ B) : none ∈ B := by
    by_contra miss
    exact out _ (Finset.mem_eraseNone.mpr hit) ((Section.of_corrected hp off hB).off miss)
  have fin := finite_ratio inj act fix
  let g (v : ℝ) := dist (p j) c ^ 2 / v
  refine ((fin.image g).insert (dist c (p j)^2)).subset ?_
  rintro _ ⟨x,⟨hx,eq⟩,rfl⟩
  by_cases xc : x = c
  · simp [xc]
  refine .inr ⟨_,⟨inversion c 1 x,transfer_at_center hp off xc hx eq,rfl⟩,?_⟩
  have pc : p j ≠ c := fun h => off ⟨j,h⟩
  change dist (p j) c ^ 2 /
    (dist (inversion c 1 x) (inversion c 1 c)^2 /
      dist (inversion c 1 x) (inversion c 1 (p j))^2) = dist x (p j)^2
  rw [inversion_self,dist_inversion_center,dist_inversion_inversion xc pc,one_pow]
  field_simp [dist_ne_zero.mpr pc,dist_ne_zero.mpr xc,dist_ne_zero.mpr (hx.1.1 j)]

end Resonance

/-- If the distance to a site varies infinitely, a compatible circle
of at least four sites passes through that site. -/
theorem finite_distance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (out : Resonance.Outside p q j) :
    ((fun x => dist x (p j)^2) '' {x | Equilibrium p q x}).Finite := by
  let f (x) := dist x (p j)^2
  let S (L) := f '' {x | Exceptional p q x ∧ potential p q x = L}
  have per (L) (_ : L ∈ potential p q '' {x | Equilibrium p q x}) : (S L).Finite := by
    by_cases zero : L = 0
    · subst L
      exact Resonance.zero_distance hp hq out
    exact Resonance.nonzero_distance hp hq out zero
  refine (((finite_nonexceptional hp hq).image f).union
    ((finite_critical_values p q).biUnion per)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inl ⟨x,⟨hx,nz⟩,rfl⟩
  exact .inr (mem_iUnion₂.mpr ⟨potential p q x,mem_image_of_mem _ hx,
    x,⟨⟨hx,not_ne_iff.mp nz⟩,rfl⟩,rfl⟩)

end
end Max.Hypotheses.PolyMax.MarkedSite
