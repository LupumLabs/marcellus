import Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleRay

/-! # A necessary cancellation for finite separated forms

With two active sites the unweighted determinant has no finite
separation rank on the whole physical domain. For a multiplier
represented as in PoleCriterion, the numerator must vanish on a
nonempty open patch of each active one-flip diagonal. In particular
a sign-insensitive numerator and a live physical diagonal cannot work.

These tests use off-site observations, without requiring a common field
value. They do not exclude a small rank on equilibrium arrays.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleTest

open Filter Topology Signs PoleMotion PoleRay PoleResidue PoleCriterion Separation
open Collision (approach)
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
  {p : I → Space} {q : I → ℝ} {j l : I}
  {W : Roots.Domain p → Roots.Domain p → ℝ} {N D : Space → Point I → ℝ} {k : ℕ}

theorem unweighted (inj : Function.Injective p) (ne : l ≠ j)
    (hj : q j ≠ 0) (hl : q l ≠ 0) (k : ℕ) :
    ¬ Fits k (Roots.kernel p q) := by
  intro fit
  obtain ⟨t,off,h⟩ := (PoleRay.live inj ne hj hl).exists
  exact h (bare inj fit j ⟨_,off⟩)

theorem mixed (inj : Function.Injective p) (ne : l ≠ j)
    (hj : q j ≠ 0) (hl : q l ≠ 0) (w : Representation p W N D)
    (fit : Fits k (fun x y => W x y * Roots.kernel p q x y)) :
    ∀ᶠ t in approach, (∀ i, ray p j l t ≠ p i) ∧
      N (ray p j l t) (flip j (ray p j l t)) = 0 := by
  filter_upwards [PoleRay.live inj ne hj hl] with t h
  exact ⟨h.1,vanish inj w fit j ⟨_,h.1⟩ h.2⟩

theorem open_mixed (inj : Function.Injective p) (ne : l ≠ j)
    (hj : q j ≠ 0) (hl : q l ≠ 0) (w : Representation p W N D)
    (fit : Fits k (fun x y => W x y * Roots.kernel p q x y)) :
    ∃ z : Space, ∃ ε > 0, ∀ x ∈ Metric.ball z ε,
      (∀ i, x ≠ p i) ∧ residue p q j x ≠ 0 ∧ N x (flip j x) = 0 := by
  obtain ⟨t,off,h⟩ := (PoleRay.live inj ne hj hl).exists
  have sites : ∀ᶠ x in 𝓝 (ray p j l t), ∀ i, x ≠ p i :=
    eventually_all.mpr fun i => continuousAt_id.eventually_ne (off i)
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp
    (sites.and ((residue_cont q j off).eventually_ne h))
  refine ⟨ray p j l t,ε,pos,fun x hx => ?_⟩
  obtain ⟨off',h'⟩ := sub hx
  exact ⟨off',h',vanish inj w fit j ⟨_,off'⟩ h'⟩

theorem insensitive (inj : Function.Injective p) (ne : l ≠ j)
    (hj : q j ≠ 0) (hl : q l ≠ 0) (w : Representation p W N D)
    (live : ∀ x, W x x ≠ 0)
    (invariant : ∀ x : Roots.Domain p, N x.val (flip j x.val) = N x.val (physical x))
    (k : ℕ) : ¬ Fits k (fun x y => W x y * Roots.kernel p q x y) := by
  intro fit
  obtain ⟨t,off,h⟩ := (mixed inj ne hj hl w fit).exists
  let x : Roots.Domain p := ⟨_,off⟩
  exact mul_ne_zero (w.live x x) (live x)
    ((w.represents x x).symm.trans ((invariant x).symm.trans h))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleTest
