import Max.Hypotheses.PolyMax.MarkedSite.Physical
import Max.Hypotheses.PolyMax.MarkedSite.Avoidance

/-! # Finiteness from one marked site in space

The cone is available for all physical distance profiles. On the zero
level of the potential, the second moment equation is also available.
These arguments include singular equilibria.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {j : ι}

/-- Finiteness simultaneously for every signing of the input charges.
Only the marked charge must be active on the exceptional locus. -/
theorem finite_marked_signs {level : Prop} {d : ℕ} (hp : Function.Injective p)
    (active : q j ≠ 0) (hd : d = 3 ∨ d = 4 ∧ level)
    (line : ∀ A : Finset ι, j ∈ A → A.card = d → ¬ Collinear ℝ (p '' (A : Set ι)))
    (circle : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Concyclic (p '' (A : Set ι))) :
    {x | ∃ r : ι → ℝ, (∀ i, |r i| = |q i|) ∧ Exceptional p r x ∧
      (level → Kelvin.potential p r x = 0)}.Finite := by
  have ne := pow_ne_zero 2 active
  have safe := avoids_cone (stdOrthonormalBasis ℝ Space) (k := 2) (l := 3)
    (c := fun i => ((q i ^ 2 : ℝ) : ℂ)) hp (Complex.ofReal_ne_zero.mpr ne)
      (by decide) hd line circle
  have fin := finite_powers_of_avoids (q := fun i => q i ^ 2) safe ne (by decide) (by decide)
  apply (fin.image Prod.fst).subset
  rintro x ⟨r,sign,hx,lev⟩
  obtain ⟨off,rel⟩ := (exceptional_iff p r x).mp hx
  refine ⟨(x,‖x‖^2),⟨_,rel,fun i => ?_,fun _ => rfl,fun h => ?_⟩,rfl⟩
  · have eq : profile p (x,‖x‖^2) i = dist x (p i)^2 := by
      rw [profile,dist_eq_norm,norm_sub_sq_real]
      dsimp
      ring
    rw [eq,weight_sq (off i),← sq_abs (r i),sign,sq_abs]
  · simpa only [dist_zero_right,mul_comm (weight p r x _)] using
      (Kelvin.second_moment hx 0).trans (lev h)

private theorem finite_marked {level : Prop} {d : ℕ} (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (hd : d = 3 ∨ d = 4 ∧ level)
    (line : ∀ A : Finset ι, j ∈ A → A.card = d → ¬ Collinear ℝ (p '' (A : Set ι)))
    (circle : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Concyclic (p '' (A : Set ι))) :
    {x | Equilibrium p q x ∧ (level → Kelvin.potential p q x = 0)}.Finite := by
  have exc := finite_marked_signs hp (hq j) hd line circle
  refine ((finite_nonexceptional hp hq).union exc).subset ?_
  rintro x ⟨hx,hz⟩
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inl ⟨hx,nz⟩
  exact .inr ⟨q,fun _ => rfl,⟨hx,not_ne_iff.mp nz⟩,hz⟩

/-- For sites anywhere in space, only one marked site must avoid
collinear triples and concyclic quartets. -/
theorem finite_circle (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (line : ∀ A : Finset ι, j ∈ A → A.card = 3 → ¬ Collinear ℝ (p '' (A : Set ι)))
    (circle : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Concyclic (p '' (A : Set ι))) :
    {x | Equilibrium p q x}.Finite := by
  simpa only [IsEmpty.forall_iff,and_true] using
    finite_marked (level := False) hp hq (.inl rfl) line circle

/-- At zero potential one may allow collinear triples at the marked site. -/
theorem finite_zero (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (line : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Collinear ℝ (p '' (A : Set ι)))
    (circle : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Concyclic (p '' (A : Set ι))) :
    {x | Equilibrium p q x ∧ Kelvin.potential p q x = 0}.Finite := by
  simpa only [true_implies] using
    finite_marked (level := True) hp hq (.inr ⟨rfl,trivial⟩) line circle

end
end Max.Hypotheses.PolyMax.MarkedSite
