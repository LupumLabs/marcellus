import Max.Hypotheses.PolyMax.Index.Signed.Correction
import Max.Hypotheses.PolyMax.Index.Signed.Exterior
import Max.Hypotheses.PolyMax.Lift

/-! # The signed Coulomb index with nonzero mass or dipole

For a globally regular configuration, each site contributes its charge
sign to the index of the cleared field. The total index is the mass sign,
including zero for a neutral configuration with nonzero dipole.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- The count including the added site zeros. This is where the two
possible tests at infinity enter. -/
theorem cleared_balance (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ cleared p q x = 0)
    (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ (cleared p q) x)) :
    ∑ x ∈ s, orientation (fderiv ℝ (cleared p q) x).det = orientation (∑ i, q i) := by
  by_cases mass : ∑ i, q i = 0
  · have dipole := far.resolve_left (not_not.mpr mass)
    obtain ⟨R, pos, out⟩ := dipole_exterior mass dipole
    rw [signed_count_dipole (contDiff_cleared p q) dipole pos out s zeros regular]
    simp [mass, orientation]
  obtain ⟨R, pos, out⟩ := radial_exterior p mass
  exact signed_count_radial (contDiff_cleared p q) mass pos out s zeros regular

theorem site_index (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n) :
    Function.Bijective (fderiv ℝ (cleared p q) (p i)) ∧
      orientation (fderiv ℝ (cleared p q) (p i)).det = orientation (q i) := by
  have hf : 0 < factor p (Finset.univ.erase i) (p i) :=
    Finset.prod_pos fun j hj => pow_pos (dist_pos.mpr (hp.ne (Finset.mem_erase.mp hj).1.symm)) _
  have one : (ContinuousLinearMap.id ℝ Space).det = 1 :=
    LinearMap.det_id
  rw [cleared_deriv_site, ← det_ne_iff_bijective, orientation_scale, det_scale, one, mul_one]
  refine ⟨pow_ne_zero _ (mul_ne_zero hf.ne' (hq i)), ?_⟩
  simp [orientation, mul_neg_iff, hf, hf.not_gt, not_lt.mpr zero_le_one]

theorem equilibrium_index {x : Space} (hx : Nondegenerate p q x) :
    Function.Bijective (fderiv ℝ (cleared p q) x) ∧
      orientation (fderiv ℝ (cleared p q) x).det =
        orientation (fderiv ℝ (field p q) x).det := by
  have hf := factor_pos hx.1.1
  rw [cleared_deriv hx.1, ← det_ne_iff_bijective, orientation_scale, det_scale]
  exact ⟨mul_ne_zero (pow_ne_zero _ hf.ne') ((det_ne_iff_bijective _).mpr hx.2),
    by simp [orientation, hf, hf.not_gt]⟩

/-- The signed formula on any enumeration of the full physical locus. -/
theorem signed_balance_on (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ Equilibrium p q x)
    (reg : ∀ x ∈ s, Nondegenerate p q x) :
    (∑ x ∈ s, orientation (fderiv ℝ (field p q) x).det) + (∑ i, orientation (q i)) =
      orientation (∑ i, q i) := by
  classical
  let sites := Finset.univ.image p
  have site (x : Space) : x ∈ sites ↔ x ∈ Set.range p := by simp [sites, Set.mem_range]
  have dis : Disjoint s sites := by
    rw [Finset.disjoint_left]
    intro x hx hs
    obtain ⟨i, rfl⟩ := (site x).mp hs
    exact ((zeros _).mp hx).1 i rfl
  have all (x : Space) : x ∈ s ∪ sites ↔ cleared p q x = 0 := by
    rw [Finset.mem_union, zeros, site, cleared_zero_iff, or_comm]
  have good (x : Space) (hx : x ∈ s ∪ sites) :
      Function.Bijective (fderiv ℝ (cleared p q) x) := by
    rcases Finset.mem_union.mp hx with h | h
    · exact (equilibrium_index (reg x h)).1
    obtain ⟨i, rfl⟩ := (site x).mp h
    exact (site_index hp hq i).1
  rw [← cleared_balance far _ all good, Finset.sum_union dis]
  congr 1
  · exact Finset.sum_congr rfl fun x hx => (equilibrium_index (reg x hx)).2.symm
  · unfold sites
    rw [Finset.sum_image hp.injOn]
    exact Finset.sum_congr rfl fun i _ => (site_index hp hq i).2.symm

/-- Every regular fixed mixture with nonzero mass or dipole has a finite
equilibrium set. The signed equilibrium count plus the sum of the charge
signs is the sign of the total charge. -/
theorem signed_balance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) ∧
      (∑ x ∈ s, orientation (fderiv ℝ (field p q) x).det) + (∑ i, orientation (q i)) =
        orientation (∑ i, q i) := by
  classical
  have finite := (isolated_equilibria_finite p q).1
  have zeros (x) : x ∈ finite.toFinset ↔ Equilibrium p q x := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, (reg x h).isolated.mono fun _ e he => e he.2⟩⟩
  exact ⟨_, zeros, signed_balance_on hp hq far _ zeros fun x h => reg x ((zeros x).mp h)⟩

open Finset in
/-- The two determinant classes partition any finite regular family. -/
theorem card_partition (s : Finset Space) (reg : ∀ x ∈ s, Nondegenerate p q x) :
    (s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card +
      (s.filter fun x => (fderiv ℝ (field p q) x).det < 0).card = s.card := by
  let d (x : Space) := (fderiv ℝ (field p q) x).det
  have flip : (s.filter fun x => d x < 0) = s.filter fun x => ¬ 0 < d x := by
    apply filter_congr
    intro x hx
    have ne : d x ≠ 0 := (det_ne_iff_bijective _).mpr (reg x hx).2
    exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.mp h) ne⟩
  rw [flip]
  exact card_filter_add_card_filter_not _

end
end Max.Hypotheses.PolyMax.Index
