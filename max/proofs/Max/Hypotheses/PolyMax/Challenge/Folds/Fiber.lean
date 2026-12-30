import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Max.Hypotheses.PolyMax.Challenge.Folds.Chart

/-! # At most two roots near an isolated event -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path Set

private theorem separated {a b c : ℝ} {f : ℝ → ℝ}
    (nice : ∀ r ∈ Ioo a b, ContinuousAt f r ∧ (deriv f r = 0 → r = c))
    {r q : ℝ} (hr : r ∈ Ioo a b) (hq : q ∈ Ioo a b) (eq : f r = f q)
    (side : (r ≤ c ∧ q ≤ c) ∨ (c ≤ r ∧ c ≤ q)) : r = q := by
  have between {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
      (lt : u < v) (same : f u = f v) : u < c ∧ c < v := by
    have sub : Icc u v ⊆ Ioo a b :=
      fun _ h => ⟨hu.1.trans_le h.1,h.2.trans_lt hv.2⟩
    obtain ⟨w,hw,dw⟩ := exists_deriv_eq_zero lt
      (fun y hy => (nice y (sub hy)).1.continuousWithinAt) same
    rwa [← (nice w (sub (Ioo_subset_Icc_self hw))).2 dw]
  rcases lt_trichotomy r q with h|h|h
  · obtain ⟨l,g⟩ := between hr hq h eq
    exact (side.elim (fun d => g.not_ge d.2) (fun d => l.not_ge d.1)).elim
  · exact h
  obtain ⟨l,g⟩ := between hq hr h eq.symm
  exact (side.elim (fun d => g.not_ge d.1) (fun d => l.not_ge d.2)).elim

private theorem two {S : Set Space} (A : Space → ℝ) (c : ℝ)
    (unique : ∀ y ∈ S, ∀ z ∈ S,
      ((A y ≤ c ∧ A z ≤ c) ∨ (c ≤ A y ∧ c ≤ A z)) → y = z) : S.encard ≤ 2 := by
  let L := {y ∈ S | A y ≤ c}
  let R := {y ∈ S | c ≤ A y}
  have sub : S ⊆ L ∪ R := by
    intro y hy
    exact (le_total (A y) c).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩)
  have left : L.encard ≤ 1 := encard_le_one_iff.mpr fun y z hy hz =>
    unique y hy.1 z hz.1 (Or.inl ⟨hy.2,hz.2⟩)
  have right : R.encard ≤ 1 := encard_le_one_iff.mpr fun y z hy hz =>
    unique y hy.1 z hz.1 (Or.inr ⟨hy.2,hz.2⟩)
  exact (encard_mono sub).trans ((encard_union_le _ _).trans
    ((add_le_add left right).trans (by norm_num)))

variable {n : ℕ} {path : ℝ → P n} {t : ℝ} {x v : Space}

/-- Shrink in space and time so that the central fiber has only the
given root and nearby punctured fibers have at most two, both regular. -/
theorem Simple.fiber (simple : Simple path t) (sm : ContDiff ℝ 1 path)
    (crit : Critical (path t) x v) :
    ∃ U ∈ 𝓝 x, (∀ y ∈ U, Equilibrium (path t).1 (path t).2 y → y = x) ∧
      ∀ᶠ s in 𝓝[≠] t,
        (∀ y ∈ U, Equilibrium (path s).1 (path s).2 y → Nondegenerate (path s).1 (path s).2 y) ∧
        {y ∈ U | Equilibrium (path s).1 (path s).2 y}.encard ≤ 2 := by
  obtain ⟨A,γ,left,nice⟩ := simple.chart sm crit
  let c := A (t,x)
  let f (r : ℝ) := (γ r).1
  obtain ⟨a,b,hc,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp nice
  have props : ∀ r ∈ Ioo a b, ContinuousAt f r ∧ (deriv f r = 0 → r = c) :=
    fun _ h => sub h
  have near : ∀ᶠ z in 𝓝 (t,x), A z ∈ Ioo a b ∧ (force path z = 0 → γ (A z) = z) ∧
      (Equilibrium (path z.1).1 (path z.1).2 z.2 →
        ¬ Nondegenerate (path z.1).1 (path z.1).2 z.2 → z = (t,x)) :=
    (A.continuous.continuousAt.eventually (Ioo_mem_nhds hc.1 hc.2)).and
      (left.and (simple.isolated sm crit.root))
  obtain ⟨T,hT,U,hU,box⟩ := mem_nhds_prod_iff.mp near
  have unique (s : ℝ) (hs : s ∈ T) (y : Space) (hy : y ∈ U)
      (ey : Equilibrium (path s).1 (path s).2 y) (z : Space) (hz : z ∈ U)
      (ez : Equilibrium (path s).1 (path s).2 z)
      (side : (A (s,y) ≤ c ∧ A (s,z) ≤ c) ∨ (c ≤ A (s,y) ∧ c ≤ A (s,z))) : y = z := by
    obtain ⟨iy,ly,_⟩ := box (a := (s,y)) ⟨hs,hy⟩
    obtain ⟨iz,lz,_⟩ := box (a := (s,z)) ⟨hs,hz⟩
    have eq : f (A (s,y)) = f (A (s,z)) :=
      (congrArg Prod.fst (ly ey.2)).trans
        (congrArg Prod.fst (lz ez.2)).symm
    have e := separated props iy iz eq side
    exact congrArg Prod.snd ((ly ey.2).symm.trans ((congrArg γ e).trans (lz ez.2)))
  refine ⟨U,hU,fun y hy ey => unique t (mem_of_mem_nhds hT) y hy ey x
    (mem_of_mem_nhds hU) crit.root ?_,?_⟩
  · exact (le_total (A (t,y)) c).imp (fun h => ⟨h,le_rfl⟩) (fun h => ⟨h,le_rfl⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hT,self_mem_nhdsWithin] with s hs ne
  refine ⟨fun y hy ey => ?_,two (fun y => A (s,y)) c
    (fun y hy z hz => unique s hs y hy.1 hy.2 z hz.1 hz.2)⟩
  by_contra bad
  exact ne (congrArg Prod.fst ((box (a := (s,y)) ⟨hs,hy⟩).2.2 ey bad))

end
end Max.Hypotheses.PolyMax.Challenge.Folds
