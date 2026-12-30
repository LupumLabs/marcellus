import Max.Hypotheses.PolyMax.Scratch.Diagonal.PairBlocks
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Clearing

/-! # An exponential barrier for the fully cleared physical kernel

For every array of distinct sites with at least one active charge, the
joint multiplier times the true secant determinant has separation rank
at least 2^n on the whole off-site domain. This remains true under
arbitrary nonvanishing rescalings on the left and right. Full clearing
has an upper bound 2^n times a cubic polynomial, so its exponential
factor is real, even after the repeated-column cancellations.

This is a lower bound for one choice of weighted kernel on a large
domain. The rank witness consists of ordinary physical observations,
which need not be roots. It is neither a lower bound on the number of
equilibria nor an obstruction to array-specific approximations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Barrier

open Finset Signs Collision Filter Topology Separation
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space} {q : I → ℝ}
  {j : I} {k : ℕ}

/-- Put all row labels on one side of a two-scale collision and all
column labels on the other. Every pair meets the sign guard. -/
theorem signed (inj : Function.Injective p) (charge : q j ≠ 0) :
    ∃ t : ℝ, 0 < t ∧
      (∀ s u, SignedKernel.regular p (atRay p j s t) (atRay p j u (2*t))) ∧
      (Matrix.of fun s u => SignedKernel.value p q (atRay p j s t) (atRay p j u (2*t))).det
        ≠ 0 := by
  let A (t : ℝ) := Matrix.of fun s u =>
    SignedKernel.value p q (atRay p j s t) (atRay p j u (2*t))
  have lim := Principal.det_limit (A := fun t => t^8 • A t)
    (B := Matrix.of (PairBlocks.pair p q j)) (fun s u => PairBlocks.limit inj q j s u)
  have valid := eventually_all.mpr (fun s => eventually_all.mpr (safe inj j s))
  obtain ⟨t,ht,h,nz⟩ := (Collision.pos.and (valid.and
    (lim.eventually_ne (PairBlocks.nonsingular inj charge)))).exists
  rw [Matrix.det_smul] at nz
  exact ⟨t,ht,h,right_ne_zero_of_mul nz⟩

def joint (p : I → Space) (q : I → ℝ) (x y : Roots.Domain p) :=
  Partial.weight p univ x.val y.val * Roots.kernel p q x y

/-- A physical minor of size 2^n with nonzero determinant. -/
theorem witness (inj : Function.Injective p) (charge : q j ≠ 0) :
    ∃ z w : Finset I → Roots.Domain p,
      (Matrix.of fun s u => joint p q (z s) (w u)).det ≠ 0 := by
  obtain ⟨t,_,valid,live⟩ := signed inj charge
  have h := LiftSigns.recover (X := fun s => atRay p j s t) (Y := fun u => atRay p j u (2*t))
    (SignedKernel.exchange p q) (SignedKernel.swap p) (SignedKernel.guard inj)
    (SignedKernel.formula inj q) valid live
  simpa only [joint,SignedKernel.physical_eq] using h

theorem lower (inj : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (fit : Fits k (joint p q)) : 2^Fintype.card I ≤ k := by
  obtain ⟨j,hj⟩ := active
  obtain ⟨z,w,nz⟩ := witness inj hj
  have h := matrix fit z w
  rwa [Matrix.rank_of_isUnit _ (by rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]),
    Fintype.card_finset] at h

theorem rescaling (inj : Function.Injective p) (active : ∃ i, q i ≠ 0)
    {a b : Roots.Domain p → ℝ} (ha : ∀ x, a x ≠ 0) (hb : ∀ y, b y ≠ 0)
    (fit : Fits k (fun x y => a x * b y * joint p q x y)) : 2^Fintype.card I ≤ k := by
  have h := mul (simple (fun x => (a x)⁻¹) (fun y => (b y)⁻¹)) fit
  rw [one_mul] at h
  refine lower inj active (Separation.change h fun x y => ?_)
  have ax := ha x
  have by' := hb y
  field_simp

theorem upper (p : I → Space) (q : I → ℝ) :
    Fits (Partial.budget (Fintype.card I) (Fintype.card I) 3) (joint p q) := by
  have h := Partial.fit p q (E := univ) (c := fun _ => Secant.slope) (d := 3)
    (fun t => by unfold Partial.radial; simpa only [mem_univ,if_true] using Clearing.scalar)
    (by decide)
  rw [card_univ] at h
  let f := fun x : Roots.Domain p => x.val
  refine Separation.change (precomp h f f) fun x y => ?_
  rw [Coordinates.true_det]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Barrier
