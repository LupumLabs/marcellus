import Max.Hypotheses.PolyMax.Scratch.SignSpread.InfinityCap
import Max.Hypotheses.PolyMax.Scratch.SignSpread.PoleCap
import Max.Hypotheses.PolyMax.Challenge.Position

/-! # The two boundary conditions are jointly generic

For fixed distinct sites the background field and the centered dipole
at each label are nonzero linear maps of the strengths. Nonvanishing
of all of them is dense there. At every such configuration both tests
survive small simultaneous motions of strengths and sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Residual

open Set Filter Topology Electrostatics Challenge Pole InfinityCap

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def sumMap (w : Fin n → Space) : (Fin n → ℝ) →L[ℝ] Space :=
  ∑ j, (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (w j)

theorem eval (w : Fin n → Space) (q : Fin n → ℝ) :
    sumMap w q = ∑ j, q j • w j := by
  simp [sumMap]

theorem general {w : Fin n → Space} {j : Fin n} (ne : w j ≠ 0) :
    Dense {q | sumMap w q ≠ 0} := by
  intro a
  rw [mem_closure_iff_frequently]
  by_contra bad
  have eq : sumMap w =ᶠ[𝓝 a] fun _ => (0 : Space) := by
    simpa only [not_frequently,mem_setOf_eq,not_ne_iff,EventuallyEq] using bad
  have an : AnalyticOnNhd ℝ (sumMap w) univ := fun x _ => (sumMap w).analyticAt x
  have zero := congrFun (an.eq_of_eventuallyEq analyticOnNhd_const eq) (Pi.single j 1)
  simp [eval,Pi.single_apply,ite_smul] at zero
  exact ne zero

def force (p : Fin n → Space) (i j : Fin n) :=
  (dist (p i) (p j)^3)⁻¹ • (p i - p j)

theorem field_at (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    sumMap (force p i) q = bg p q i 0 := by
  rw [eval,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp [force,bg,smul_smul,div_eq_mul_inv]

theorem dipole_at (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    sumMap (sites p i) q = moment p q i := eval _ _

def Clear (p : Fin n → Space) (q : Fin n → ℝ) :=
  ∀ i, bg p q i 0 ≠ 0 ∧ moment p q i ≠ 0

theorem dense (hn : 2 ≤ n) (inj : Function.Injective p) : Dense {q | Clear p q} := by
  let A (i : Fin n) := {q | sumMap (force p i) q ≠ 0} ∩ {q | sumMap (sites p i) q ≠ 0}
  have op (w : Fin n → Space) : IsOpen {q | sumMap w q ≠ 0} :=
    isOpen_ne_fun (sumMap w).continuous continuous_const
  have large (i : Fin n) : Dense (A i) := by
    letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,ne⟩ := exists_ne i
    have off := inj.ne ne
    have f : force p i j ≠ 0 := smul_ne_zero
      (inv_ne_zero (pow_ne_zero _ (dist_ne_zero.mpr off.symm))) (sub_ne_zero.mpr off.symm)
    have d : sites p i j ≠ 0 := sub_ne_zero.mpr off
    exact (general f).inter_of_isOpen_left (general d) (op _)
  have all := dense_iInter_of_isOpen (fun _ => (op _).inter (op _)) large
  exact all.mono fun r hr i => by
    simpa only [A,mem_inter_iff,mem_setOf_eq,field_at,dipole_at] using mem_iInter.mp hr i

theorem stable (inj : Function.Injective p) (ok : Clear p q) :
    ∀ᶠ a : Path.P n in 𝓝 (p,q), Clear a.1 a.2 := by
  refine eventually_all.mpr fun i => ?_
  have c : ContinuousAt (fun a : Path.P n => bg a.1 a.2 i 0) (p,q) := by
    simp only [bg,add_zero]
    rw [ContinuousAt]
    refine tendsto_finsetSum _ fun j hj => ?_
    have ne := inj.ne (Finset.mem_erase.mp hj).1.symm
    have left : Continuous (fun a : Path.P n => a.1 i) := (continuous_apply i).comp continuous_fst
    have right : Continuous (fun a : Path.P n => a.1 j) := (continuous_apply j).comp continuous_fst
    have s : Continuous (fun a : Path.P n => a.2 j) := (continuous_apply j).comp continuous_snd
    exact (s.continuousAt.div ((left.dist right).pow 3).continuousAt
      (pow_ne_zero _ (dist_ne_zero.mpr ne))).smul (left.sub right).continuousAt
  have d : Continuous (fun a : Path.P n => moment a.1 a.2 i) := by
    unfold moment InfinityCap.sites
    fun_prop
  exact (c.eventually_ne (ok i).1).and (d.continuousAt.eventually_ne (ok i).2)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Residual
