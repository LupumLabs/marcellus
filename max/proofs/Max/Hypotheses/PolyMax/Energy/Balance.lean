import Max.Hypotheses.PolyMax.Energy.Bounds
import Max.Hypotheses.PolyMax.Energy.Orientation

/-! # Recovering an unsigned equilibrium count from one signed fiber

The index at infinity vanishes for every nonzero tilt. The sign
reversal on the level fiber then adds its signed count to the site count.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Space}

private theorem partition_sum (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ cleared p q a x = 0)
    (physical : {x | Equilibrium p q x}.Finite) (fin : (fiber p q a).Finite) :
    ∑ x ∈ s, Index.orientation (fderiv ℝ (cleared p q a) x).det =
      -(n : ℝ) + ({x | Equilibrium p q x}.ncard : ℝ) - signedFiber p q a := by
  classical
  let sites := univ.image p
  have site (x) : x ∈ sites ↔ x ∈ Set.range p := by simp [sites, Set.mem_range]
  have eq : s = sites ∪ physical.toFinset ∪ fin.toFinset := by
    ext x
    rw [zeros, cleared_zero_iff, mem_union, mem_union, site,
      physical.mem_toFinset, fin.mem_toFinset, or_assoc]
    rfl
  have noSite : Disjoint sites physical.toFinset := by
    refine disjoint_left.mpr fun x h hx => ?_
    obtain ⟨i, rfl⟩ := (site x).mp h
    exact (physical.mem_toFinset.mp hx).1 i rfl
  have dis : Disjoint (sites ∪ physical.toFinset) fin.toFinset := by
    refine disjoint_left.mpr fun x h hx => ?_
    have ht := fin.mem_toFinset.mp hx
    rcases mem_union.mp h with h | h
    · obtain ⟨i, rfl⟩ := (site x).mp h
      exact ht.1 i rfl
    exact ht.2.1 (physical.mem_toFinset.mp h).2
  let sign (x) := Index.orientation (fderiv ℝ (cleared p q a) x).det
  have charge : ∑ x ∈ sites, sign x = -(n : ℝ) := by
    unfold sites
    rw [sum_image hp.injOn]
    have h (i) : sign (p i) = -1 := by
      have lt := det_cleared_site_neg hp hq a i
      simp [sign, Index.orientation, lt, lt.not_gt]
    simp [h]
  have roots : ∑ x ∈ physical.toFinset, sign x = ({x | Equilibrium p q x}.ncard : ℝ) := by
    have h (x) (hx : x ∈ physical.toFinset) : sign x = 1 := by
      have lt := physical_sign a (reg _ (physical.mem_toFinset.mp hx))
      simp [sign, Index.orientation, lt, lt.not_gt]
    rw [sum_congr rfl h, Set.ncard_eq_toFinset_card _ physical]
    simp
  have values : ∑ x ∈ fin.toFinset, sign x = -signedFiber p q a := by
    rw [signedFiber, finsum_mem_eq_finite_toFinset_sum _ fin, ← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨c, neg, der⟩ := fiber_sign (fin.mem_toFinset.mp hx)
    have h : Index.orientation c = -1 := by simp [Index.orientation, neg, neg.not_gt]
    unfold sign
    rw [der, Index.orientation_scale, h, neg_one_mul]
  rw [eq, sum_union dis, sum_union noSite, charge, roots, values, sub_eq_add_neg]

/-- For every nonzero regular value a, the signed count on the level
fiber is exactly the excess of physical equilibria over sites. -/
theorem balance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (nz : a ≠ 0) (ha : RegularLevel p q a) :
    {x | Equilibrium p q x}.Finite ∧ (fiber p q a).Finite ∧
      ({x | Equilibrium p q x}.ncard : ℝ) = n + signedFiber p q a := by
  obtain ⟨R, pos, out⟩ := cleared_exterior far nz
  have smooth := contDiff_cleared p q a
  have good := cleared_regular hp hq reg ha
  have all := Index.finite_regular_zeros smooth (by
    refine ⟨R, fun x hx => ?_⟩
    by_contra! gt
    have h := out x gt.le
    simp [hx] at h) good
  have physical : {x | Equilibrium p q x}.Finite :=
    all.subset fun _ hx => cleared_zero_iff.mpr (.inr (.inl hx))
  have fin : (fiber p q a).Finite :=
    all.subset fun _ hx => cleared_zero_iff.mpr (.inr (.inr hx))
  have zeros (x) : x ∈ all.toFinset ↔ cleared p q a x = 0 := all.mem_toFinset
  have h := Index.signed_count_halfspace smooth nz pos out _ zeros fun x hx =>
    good x ((zeros x).mp hx)
  rw [partition_sum hp hq reg _ zeros physical fin] at h
  exact ⟨physical, fin, by linarith⟩

end
end Max.Hypotheses.PolyMax.Energy
