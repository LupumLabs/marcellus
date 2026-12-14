import Mhd.Bridges.HallResidual

/-!
# A sharp endpoint test for the extracted residual weights

On the four-sample grid perturb a diagonal obstruction by 1/30.
The two nonzero residuals use all the available slack. Discarding
the w discount would make this particular check inconclusive.
-/

namespace Mhd.HallResidual.Four
noncomputable section

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResidual.hall_residual
open Mhd.Kyp.Hall.Model.Cycle Sampled Physical.Affine Physical.Affine.Adjoint
open Mhd.Kyp.Hall.Locality.CosineExchange Polynomial Real

private theorem nodes :
    gap (m := 4) 0 = 1/2 ∧ gap (m := 4) 1 = 1 := by
  have h : angle 4 0 = π/2 := by norm_num [angle]; ring
  have k : angle 4 1 = π := by norm_num [angle]; ring
  norm_num [gap,node,h,k]

private def Z : Fin 2 → Multiplier :=
  ![⟨⟨0,0,0⟩,⟨2,0,0⟩⟩,⟨⟨1,-1/30,31/30⟩,⟨0,0,1⟩⟩]

private def H : Fin 2 → Columns := ![⟨2,0,0,0⟩,⟨-1,0,0,0⟩]

private theorem two (f : Fin (4/2) → ℝ) : ∑ i, f i = f ⟨0,by decide⟩ + f ⟨1,by decide⟩ :=
  Fin.sum_univ_two f

private theorem moments : Moments 4 2 H := by
  constructor <;> intro f hf
  · have h : f.natDegree ≤ 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)]
    norm_num [two,H,nodes.1,nodes.2]
    ring
  all_goals norm_num [two,H]

private def bounds : Fin 2 → ResidualBounds :=
  ![⟨0#u64,0#u64,0#u64,0#u64⟩,⟨0#u64,1#u64,1#u64,0#u64⟩]

private def lower : Fin 2 → U32 := ![0#u32,4294967295#u32]
private def charges : Fin 2 → U128 := ![0#u128,98784247785#u128]

private theorem runs (i : Fin 2) : weighted_numerator (bounds i) (lower i) = ok (charges i) := by
  obtain ⟨out,he,hv⟩ := weighted_exact (bounds i) (lower i)
  rw [he]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hv]
  fin_cases i <;> decide

private theorem balance : 5*(scale:ℝ)*30*constant 4 Z +
    ∑ i : Fin (4/2), ((charges i).val:ℝ) = 0 := by
  norm_num [constant,two,Multiplier.constant,Z,charges,scale,nodes.1,nodes.2]

/-- The discounted error uses the last unit of slack. -/
theorem exclusion : 2 < weakRadius 4 ∧ 2 < strictRadius 4 := by
  refine radius_excluded (R := 2) (Z := Z) (by decide) ?_ ?_ moments
    (by norm_num : (0:ℝ) < 30) bounds lower charges ?_ runs ?_
  · intro i
    fin_cases i <;> norm_num [Z,Multiplier.PSD,Block.PSD]
  · norm_num [totalTrace,two,Z,Multiplier.trace,Block.trace]
  · intro i
    fin_cases i <;> constructor <;>
      norm_num [lower,bounds,scale,Adjoint.residual,columns,Z,H,Multiplier.adjoint,nodes.1,nodes.2]
  · exact balance.le

private def linear (a b : ℝ) := Polynomial.C a + X * Polynomial.C b

private theorem degree (a b : ℝ) : (linear a b).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

private def trial : Design 3 where
  u := linear (9/10) (-3/5)
  p := linear (9/5) (-6/5)
  w := linear (3/2) (-6/5)
  v := linear (-9/10) (3/5)
  hu := Or.inr (by have := degree (9/10) (-3/5); omega)
  hp := by have := degree (9/5) (-6/5); omega
  hw := by have := degree (3/2) (-6/5); omega
  hv := Or.inr (by have := degree (-9/10) (3/5); omega)

/-- The same columns fail the additional u moment at radius three.
Ignoring the radius when checking moments would reject a feasible trial. -/
theorem next_radius : Fits 4 3 ∧ ¬ Moments 4 3 H := by
  constructor
  · refine ⟨trial,fun i => ?_⟩
    fin_cases i <;> norm_num [Design.Passes,Test,trial,linear,nodes.1,nodes.2]
  intro h
  have he := h.u X (by simp)
  norm_num [two,H,nodes.1,nodes.2] at he

theorem radii : weakRadius 4 = 3 ∧ strictRadius 4 = 3 := by
  have hu : strictRadius 4 ≤ 3 :=
    Nat.sInf_le (s := {R | (localStrictRates 4 R).Nonempty}) (next_radius.1.strict (by decide))
  have hl := exclusion.1
  have h := (radius_bracket (by decide : 3 ≤ 4)).2.2.2.1
  omega

end
end Mhd.HallResidual.Four
