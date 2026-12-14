import Navier.Analysis.ShearFourierPlane
import Navier.Analysis.ShearFourierEmbedBase
import Navier.Analysis.ShearFourierResolvent

/-!
# From ordered triads to real form pairings

The adjoint row at l+m pairs against the coefficient at −(l+m).
The two forward orderings require different permutations of the double sum.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def planeTerm (x y z : Form) (r : K × K) : ℝ :=
  ⟪z.val (0,r.1+r.2), Bmode r.1 r.2 (x.val (0,r.1)) (y.val (0,r.2))⟫_ℝ / 2

private theorem at_neg (x : Form) (k : K) (u : Vec) :
    pair (x.val (0,-k)) u = ⟪x.val (0,k), u⟫_ℂ := by
  rw [show ((0,-k) : Wave) = -(0,k) by simp, ← form_real]
  simp [pair, PiLp.inner_apply, reflect_apply, mul_comm]

private theorem bilinear_div (x : Form) (k : K) : pair (freq k) (x.val (0,k)) = 0 := by
  have h := form_div x (0,k)
  rw [waveFreq_plane] at h
  have eq (u v : Vec) : pair (reflect u) v = ⟪u, v⟫_ℂ := by
    simp [pair, PiLp.inner_apply, reflect_apply, mul_comm]
  rwa [← eq, reflect_freq] at h

private def swapLast : K × K ≃ K × K where
  toFun r := (r.1, -(r.1+r.2))
  invFun r := (r.1, -(r.1+r.2))
  left_inv r := Prod.ext rfl (by dsimp; abel)
  right_inv r := Prod.ext rfl (by dsimp; abel)

private theorem dualTerm (x y z : Form) (l m : K) :
    ⟪x.val (0,l+m), Amode l m (y.val (0,l)) (z.val (0,m))⟫_ℝ / 2 =
      planeTerm y x z (l,-(l+m)) + planeTerm x y z (-(l+m),l) := by
  have eq := triad_adjoint l m (-(l+m)) (y.val (0,l)) (z.val (0,m)) (x.val (0,-(l+m)))
    (add_neg_cancel _) (bilinear_div y l)
  have dot (u v : Vec) : pair u v = pair v u := by simp [pair, mul_comm]
  rw [at_neg, dot _ (z.val (0,m)), dot _ (z.val (0,m))] at eq
  have hp (u : Vec) : pair (z.val (0,m)) u = ⟪z.val (0,-m), u⟫_ℂ := by
    simpa using at_neg z (-m) u
  rw [hp, hp] at eq
  unfold planeTerm
  simp only [show l + -(l+m) = -m by abel, show -(l+m) + l = -m by abel,
    real_inner_vec, eq, Complex.add_re]
  ring

variable {T : ℝ} {a b : ℝ}

theorem collect (x : Form) (s : Set.Icc (0 : ℝ) T) (f : Series T) (F : K → K → Vec)
    (hs : HasSum (fun r : K × K => ⟪x.val (0,r.1+r.2), F r.1 r.2⟫_ℝ / 2) a)
    (hf : ∀ k, HasSum (fun l => F l (k-l)) (f k s)) :
    HasSum (dtRow x.val (pressure f) s) a := by
  refine (byOutput.hasSum_iff.mpr hs).prod_fiberwise ?_
  intro k
  have h := ((hf k).mapL (innerSL ℝ (x.val (0,k)))).div_const 2
  have he : ⟪x.val (0,k), pressure f k s⟫_ℝ = ⟪x.val (0,k), f k s⟫_ℝ := by
    rw [pressure_apply, real_inner_vec, ← proj_inner, form_proj, ← real_inner_vec]
  rw [dtRow, he]
  refine h.congr_fun fun l => ?_
  change ⟪x.val (0,l+(k-l)), F l (k-l)⟫_ℝ / 2 = ⟪x.val (0,k), F l (k-l)⟫_ℝ / 2
  rw [add_sub_cancel]

theorem collect_adjoint (x y z : Form)
    (h : HasSum (planeTerm y x z) a) (g : HasSum (planeTerm x y z) b) :
    HasSum (fun r : K × K =>
      ⟪x.val (0,r.1+r.2), Amode r.1 r.2 (y.val (0,r.1)) (z.val (0,r.2))⟫_ℝ / 2) (a+b) :=
  ((swapLast.hasSum_iff.mpr h).add
    ((swapLast.trans (Equiv.prodComm _ _)).hasSum_iff.mpr g)).congr_fun
      fun r => dualTerm x y z r.1 r.2

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.collect_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.collect_adjoint
