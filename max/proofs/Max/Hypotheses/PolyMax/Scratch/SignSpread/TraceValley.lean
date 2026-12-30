import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Sqrt

/-! # A real coordinate near an ordinary minimum

The signed square root of the height above the minimum is one-to-one on
a fixed interval. Its square is the true height difference on that whole
interval. The proof only uses the real first and second derivatives.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceValley

open Set Filter Topology SignType

set_option autoImplicit false
noncomputable section


variable {a l r x : ℝ} {g : ℝ → ℝ}

structure Valley (g : ℝ → ℝ) (a l r : ℝ) : Prop where
  lo : l < a
  hi : a < r
  cont : ContinuousOn g (Icc l r)
  left : StrictAntiOn g (Icc l a)
  right : StrictMonoOn g (Icc a r)

theorem choose (sm : ContDiffAt ℝ 2 g a) (stat : deriv g a = 0)
    (up : 0 < deriv (deriv g) a) :
    ∃ l r, Valley g a l r := by
  have orient := eventually_nhdsWithin_sign_eq_of_deriv_pos up stat
  obtain ⟨l,r,_,near,h⟩ := exists_Icc_mem_subset_of_mem_nhds
    (orient.and (sm.eventually (by simp)))
  obtain ⟨lo,hi⟩ := Icc_mem_nhds_iff.mp near
  have c : ContinuousOn g (Icc l r) :=
    fun _ hx => (h hx).2.continuousAt.continuousWithinAt
  refine ⟨l,r,lo,hi,c,?_,?_⟩
  · have sub : Icc l a ⊆ Icc l r := Icc_subset_Icc le_rfl hi.le
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (c.mono sub)
    rw [interior_Icc]
    intro x hx
    exact sign_eq_neg_one_iff.mp ((h (sub (Ioo_subset_Icc_self hx))).1.trans
      (sign_neg (sub_neg.mpr hx.2)))
  have sub : Icc a r ⊆ Icc l r := Icc_subset_Icc lo.le le_rfl
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (c.mono sub)
  rw [interior_Icc]
  intro x hx
  exact sign_eq_one_iff.mp ((h (sub (Ioo_subset_Icc_self hx))).1.trans
    (sign_pos (sub_pos.mpr hx.1)))

def coord (g : ℝ → ℝ) (a x : ℝ) :=
  if x ≤ a then -Real.sqrt (g x-g a) else Real.sqrt (g x-g a)

theorem low (v : Valley g a l r) (h : x ∈ Icc l r) : g a ≤ g x := by
  rcases le_total x a with b|b
  · exact v.left.antitoneOn ⟨h.1,b⟩ ⟨v.lo.le,le_rfl⟩ b
  exact v.right.monotoneOn ⟨le_rfl,v.hi.le⟩ ⟨b,h.2⟩ b

theorem square (v : Valley g a l r) (h : x ∈ Icc l r) : coord g a x ^ 2 = g x - g a := by
  unfold coord
  split <;> simp [Real.sq_sqrt (sub_nonneg.mpr (low v h))]

theorem pos (v : Valley g a l r) (h : x ∈ Icc l r) (b : a < x) : 0 < coord g a x := by
  rw [coord,if_neg b.not_ge]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (v.right ⟨le_rfl,v.hi.le⟩ ⟨b.le,h.2⟩ b))

theorem nonpos (b : x ≤ a) : coord g a x ≤ 0 := by
  rw [coord,if_pos b]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)

theorem injective (v : Valley g a l r) : InjOn (coord g a) (Icc l r) := by
  intro x hx y hy e
  have k : g x = g y := sub_left_inj.mp
    ((square v hx).symm.trans ((congrArg (· ^ 2) e).trans (square v hy)))
  rcases le_or_gt x a with b|b <;> rcases le_or_gt y a with c|c
  · exact v.left.injOn ⟨hx.1,b⟩ ⟨hy.1,c⟩ k
  · exact False.elim ((pos v hy c).not_ge (e ▸ nonpos b))
  · exact False.elim ((pos v hx b).not_ge (e.symm ▸ nonpos c))
  exact v.right.injOn ⟨b.le,hx.2⟩ ⟨c.le,hy.2⟩ k

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceValley
