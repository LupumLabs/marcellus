import Mhd.Kyp.Hall.Locality.PhysicalShortcut
import Mhd.Kyp.Hall.Locality.PhysicalShortcutPrimal
import Mhd.Kyp.Hall.Locality.SampledComplementGrid

/-!
# No equal-block design at radius thirteen

The full rule times 1 - 1.847 y reproduces through degree seven.
Its variation discounted by 1 - y/10 is at most 5.9923.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
open Real Polynomial Finset Sampled Mhd.Certificates
open Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

namespace Shortcut

def weight (n j : ℕ) : Band :=
  (Band.pt (2*(-1)^j)).mul (halfCos (2*n+1) (j+1))

theorem weight_holds {n : ℕ} (i : Fin ((2*n+1)/2)) :
    (weight n i.val).Holds (topWeight (2*n+1) i) := by
  rw [topWeight_odd]
  have h : (Band.pt (2*(-1)^i.val)).Holds (2*(-1)^i.val) := by
    simpa using Band.point (2*(-1)^i.val) 1 (by decide)
  exact h.mul (halfCos_holds i)

private noncomputable def rule (i : Fin (19/2)) : ℝ :=
  topWeight 19 i * (1-1847/1000 * gap (m := 19) i)

private theorem moments : Moments 7 (node 19) rule := by
  let p : ℝ[X] := 1-Polynomial.C (1847/1000)*(Polynomial.C (1/2)*(1-X))
  have hp : p.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (by simp)))))
  have he : rule = fun i => topWeight 19 i * p.eval (node 19 i) := by
    funext i
    simp only [rule,gap,p,eval_sub,eval_mul,eval_C,eval_one,eval_X]
    ring
  rw [he]
  exact complement_moments (topWeight_moments (by decide)) hp (by simp [p])

private def budget : Fin 9 → ℤ := ![18690,15073,9999,4605,4,2996,4041,3273,1242]

private def term (j : ℕ) : Band :=
  let y := sample 19 (j+1)
  ((weight 9 j).mul ((Band.pt 1).add ((Band.pt 1847 1000).mul y).neg)).mul
    ((Band.pt 1).add ((Band.pt 1 10).mul y).neg)

private theorem checked (i : Fin 9) :
    (term i.val).inside ⟨-budget i,budget i,10000⟩ = true := by
  fin_cases i <;> decide +kernel

private theorem bound (i : Fin (19/2)) :
    |rule i| * (1-gap (m := 19) i/10) ≤ (budget i:ℝ)/10000 := by
  have h₁ : (Band.pt 1847 1000).Holds (1847/1000) := by
    simpa using Band.point 1847 1000 (by decide)
  have h₂ : (Band.pt 1 10).Holds (1/10) := by simpa using Band.point 1 10 (by decide)
  have hy := sample_holds i
  have ht := (((weight_holds (n := 9) i).mul (Band.one.sub (h₁.mul hy))).mul
    (Band.one.sub (h₂.mul hy))).widen (checked i)
  have hu : gap (m := 19) i ≤ 1 := by
    unfold gap node
    linarith only [neg_one_le_cos (angle 19 i)]
  rw [show gap (m := 19) i / 10 = 1/10*gap (m := 19) i by ring,
    ← abs_of_nonneg (by linarith only [hu] : 0 ≤ 1-1/10*gap (m := 19) i),← abs_mul]
  apply ht.bounds.abs_le <;> simp [neg_div]

private theorem total : (∑ i, |rule i| * (1-gap (m := 19) i/10)) < 6 := by
  refine lt_of_le_of_lt (sum_le_sum fun i _ => bound i) ?_
  change (∑ i : Fin 9, (budget i:ℝ)/10000) < 6
  norm_num [Fin.sum_univ_succ,budget]

theorem no_average (D : Design 13) (h : ∀ i, D.Passes (gap (m := 19) i)) :
    ¬ D.AverageFits 19 := fun hx => total.not_ge (D.average_mass (by decide) h hx moments).le

end Shortcut

/-- Every passing design needs the degree-seven term in the averaged mixed entry.
Even interpolation on the nine live points cannot remove it. -/
theorem shortcut_nineteen :
    Fits 19 13 ∧ ∀ D : Design 13, (∀ i, D.Passes (gap (m := 19) i)) →
      ¬ D.EqualBlocks 19 ∧ ¬ D.AverageFits 19 ∧ (D.u-D.p-D.v).coeff 6 ≠ 0 := by
  refine ⟨fits_nineteen,fun D h => ?_⟩
  have hn := Shortcut.no_average D h
  exact ⟨fun he => hn he.averageFits,hn,fun hc => hn (D.averageFits_iff.mpr (.inr hc))⟩

end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
