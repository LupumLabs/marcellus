import Max.Hypotheses.PolyMax.Challenge.Position
import Max.Hypotheses.PolyMax.Index
import Max.Hypotheses.PolyMax.NeutralStability
import Max.Hypotheses.PolyMax.Persistence
import Max.Hypotheses.PolyMax.Exterior

/-! # Preserving a count under a change of sites alone

A nonzero dipole prevents escape to infinity in the neutral case.
Together with one-site regularization this permits rational positions
with all tetrahedra nonflat, even at fixed real strengths.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- At fixed active strengths a nonzero dipole and global regularity
persist under small site perturbations, including at zero total charge. -/
theorem eventually_dipole_regular [NeZero n] (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (dip : ∑ i, q i • p i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∀ᶠ u in 𝓝 p, (∑ i, q i • u i) ≠ 0 ∧ ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  have near : ∀ᶠ u in 𝓝 p, (∑ i, q i • u i) ≠ 0 :=
    (show Continuous (fun u : Fin n → Space => ∑ i, q i • u i) by fun_prop).continuousAt.eventually_ne dip
  refine near.and ?_
  by_cases mass : ∑ i, q i = 0
  · exact (neutral_stability hp nz mass dip reg).2.mono fun _ h => h.2.2
  obtain ⟨_,_,bound⟩ := exterior_exclusion p mass
  have fix : ContinuousAt (fun u => (u,q)) p := continuousAt_id.prodMk continuousAt_const
  exact (site_stability_of_bound hp nz (fix.eventually bound) reg).2.mono fun _ h => h.2.2

/-- The strength vector can be fixed, including arbitrary neutral data. -/
theorem rational_sites (hn : 0 < n) (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (a : Fin m ↪ isolatedLocus p q) :
    ∃ b : Fin n → Space, Function.Injective b ∧ GeneralPosition b ∧
      (∃ v : Fin n → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = b i j) ∧
      (∑ i, q i • b i) ≠ 0 ∧ (∀ x, Equilibrium b q x → Nondegenerate b q x) ∧
      ∃ y : Fin m → Space, Function.Injective y ∧ ∀ j, Nondegenerate b q (y j) := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h,_,_,inj,dip,s,all,reg,_,x,hx,roots⟩ :=
    Index.regularize 0 hp nz zero_lt_one (U := univ) (fun _ _ => univ_mem)
  let v := OneSite.move p 0 h
  have fix : ContinuousAt (fun u => (u,q)) v := continuousAt_id.prodMk continuousAt_const
  have good := eventually_dipole_regular inj nz dip (fun y hy => reg y ((all y).mpr hy))
  have selected := fix.eventually (regular_persistence inj nz (hx.comp a.injective)
    (fun j => reg _ (roots (a j)).2))
  obtain ⟨b,⟨gp,rat⟩,⟨ne,regular⟩,hb,_,found⟩ :=
    ((GeneralPosition.frequently_rational v).and_eventually (good.and selected)).exists
  exact ⟨b,hb,gp,rat,ne,regular,found⟩

end
end Max.Hypotheses.PolyMax.Challenge
