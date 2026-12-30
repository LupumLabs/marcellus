import Max.Hypotheses.PolyMax.Challenge.Lattice
import Max.Hypotheses.PolyMax.Challenge.Sites
import Max.Hypotheses.PolyMax.Challenge.Strengths
import Max.Hypotheses.PolyMax.Realization.Integer

/-! # Integer tests in general position

One model preserves the given integer strengths exactly. The other
preserves their signs and excludes any prescribed finite range of
integer relations. Both preserve the site count and an isolated lower
bound. The global geometric conditions are proved separately from the
finite certificate test.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open Realization

set_option autoImplicit false
noncomputable section

variable {n m h : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

structure RegularPosition (p : Fin n → Space) (q : Fin n → ℝ) : Prop where
  injective : Function.Injective p
  active : ∀ i, q i ≠ 0
  position : GeneralPosition p
  dipole : ∑ i, q i • p i ≠ 0
  regular : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x

abbrev sites (C : Certificate n m) := latticeSite ∘ C.sites
abbrev charges (C : Certificate n m) := fun i => (C.charges i : ℝ)

theorem RegularPosition.of_regular (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (gp : GeneralPosition p) (dip : ∑ i, q i • p i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    RegularPosition p q :=
  ⟨hp,hq,gp,dip,fun x hx => (mem_nondegenerate_iff.mpr (reg x (mem_iff.mp hx))).2⟩

theorem RegularPosition.nondegenerate (r : RegularPosition p q) (x : Space)
    (hx : Equilibrium p q x) : Nondegenerate p q x :=
  mem_nondegenerate_iff.mp ⟨mem_iff.mpr hx,r.regular x (mem_iff.mpr hx)⟩

/-- Independent changes of length and charge units preserve regular position. -/
theorem RegularPosition.smul (r : RegularPosition p q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RegularPosition (a • p) (b • q) := by
  refine RegularPosition.of_regular ((smul_right_injective Space ha.ne').comp r.injective)
    (fun i => mul_ne_zero hb.ne' (r.active i)) (r.position.smul ha.ne') ?_
    (dilate_regular ha hb.ne' r.nondegenerate)
  have eq : ∑ i, (b • q) i • (a • p) i = a • b • ∑ i, q i • p i := by
    simp only [Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm]
  rw [eq]
  exact smul_ne_zero ha.ne' (smul_ne_zero hb.ne' r.dipole)

/-- Integral strengths, including balanced unit signs, need no rescaling. -/
theorem model_fixed (hn : 0 < n) (hp : Function.Injective p)
    {c : Fin n → ℤ} (nz : ∀ i, c i ≠ 0)
    (a : Fin m ↪ isolatedLocus p (fun i => (c i : ℝ))) :
    ∃ C : Certificate n m, C.Valid ∧ C.charges = c ∧ RegularPosition (sites C) (charges C) := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hq (i) : (c i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (nz i)
  obtain ⟨b,inj,gp,rat,dip,reg,y,hy,roots⟩ := rational_sites hn hp hq a
  have one : (fun i => (c i : ℝ)) = ((1 : ℕ) : ℝ) • (fun i => (c i : ℝ)) := by simp
  obtain ⟨C,s,pass,hs,site,charge⟩ := lattice_certificate_at inj hq rat zero_lt_one one hy roots
  refine ⟨C,pass,charge,?_⟩
  have base := RegularPosition.of_regular inj hq gp dip reg
  have same : charges C = (fun i => (c i : ℝ)) :=
    congrArg (fun w : Fin n → ℤ => fun i => (w i : ℝ)) charge
  rw [sites,site,same]
  simpa only [one_smul] using base.smul (Nat.cast_pos.mpr hs) zero_lt_one

/-- The coefficient cutoff can be chosen independently of the configuration. -/
theorem model (h : ℕ) (hn : 0 < n) (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (a : Fin m ↪ isolatedLocus p q) :
    ∃ C : Certificate n m, C.Valid ∧ RegularPosition (sites C) (charges C) ∧
      DistinctSums h (charges C) ∧ ∀ i, 0 < charges C i * q i := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u,r,hu,sign,sums,rq,⟨e⟩⟩ := rational_charges h hn hp nz a
  have hr (i) := left_ne_zero_of_mul (sign i).ne'
  obtain ⟨v,hv,gp,rp,dip,reg,y,hy,roots⟩ := rational_sites hn hu hr e
  obtain ⟨C,s,t,valid,hs,ht,site,charge⟩ := lattice_certificate hv hr rp rq hy roots
  refine ⟨C,valid,?_,?_,?_⟩
  · rw [sites,site,show charges C = (t : ℝ) • r from charge]
    exact (RegularPosition.of_regular hv hr gp dip reg).smul
      (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr ht)
  · rw [show charges C = (t : ℝ) • r from charge]
    exact sums.smul (Nat.cast_pos.mpr ht).ne'
  · intro i
    rw [show charges C = (t : ℝ) • r from charge,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact mul_pos (Nat.cast_pos.mpr ht) (sign i)

end
end Max.Hypotheses.PolyMax.Challenge
