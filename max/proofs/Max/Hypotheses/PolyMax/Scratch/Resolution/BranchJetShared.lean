import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRank

/-! # Changing physical coordinates in the determinant count

A bounded linear substitution, including a shear, preserves the signed
moment bound whenever each original coordinate has cost at most one.
This permits one transverse chart and one axial variable on an entire
finite set of equilibrium observations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShared

open BranchFlatMoment BranchFlatCost BranchSectionRank HeightMomentIsolation
open Electrostatics LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v w : ι → Space} {u : ι → ℝ} {M R : ℝ}
variable {d m n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

def Maps (v w : ι → Space) := ∀ k, Cost w (fun i => v i k) 1

theorem Maps.profile (sub : Maps v w) (pos : 0 ≤ M) (h : Profile w u M) :
    Profile v u M := by
  intro e
  have cost : Cost w (fun i => mon e (v i)) 1 := by
    simpa only [mon,Fin.prod_univ_three,one_pow,mul_one] using
      (((sub 0).pow (e 0)).mul ((sub 1).pow (e 1))).mul ((sub 2).pow (e 2))
  simpa only [moment,mon_zero,mul_one,one_mul] using cost.control pos h 0

theorem Maps.box (sub : Maps v w) (box : UnitBox w) : UnitBox v :=
  fun i j => (sub j).point box i

theorem weighted (live : ∃ i, q i ≠ 0) (box : UnitBox w) (fit : Reduced w d)
    (sub : Maps v w) (one : Function.Injective w)
    (pos : 0 < R) (inj : Function.Injective (point c R v))
    (roots : ∀ i, Equilibrium p q (point c R v i))
    (tiny : ∀ a i, 64*R ≤ dist (point c R v a) (p i))
    {b : ι → ℝ} (large : ∀ i, 1 ≤ b i * |relative p q (point c R v i)|)
    (budget : 2^22 * (∑ i, |w i 0|^m * b i) ≤ 1) : Fintype.card ι ≤ d^2*m := by
  apply rank one box fit
  intro u M hm hM
  have atom (a : ι) : |u a| ≤ b a * (2^21*M) := by
    have wt := large a
    have bn := (pos_of_mul_pos_left (zero_lt_one.trans_le wt) (abs_nonneg _)).le
    have h := isolate live (sub.box box) pos inj roots a (tiny a) hm (sub.profile hm hM)
    refine (le_mul_of_one_le_right (abs_nonneg (u a)) wt).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h bn
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (atom i)
    (pow_nonneg (abs_nonneg _) m)).trans ?_
  simp only [← mul_assoc,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right budget hm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShared
