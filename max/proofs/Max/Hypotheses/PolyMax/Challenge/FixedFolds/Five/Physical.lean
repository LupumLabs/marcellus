import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Rank

/-! # Force and Jacobian variations at a moving pole -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def physical {n : ℕ} (p : Sites n) (q : Fin n → ℝ) (x v : Space) : Signal :=
  (field p q x,jacobian p q x v)

def atom (v X : Space) : Signal := ((1/‖X‖^3) • X,tidal v X)

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x v X : Space}

theorem physical_eq (p : Sites n) (q : Fin n → ℝ) (x v : Space) :
    physical p q x v = ∑ i, q i • atom v (x-p i) := by
  apply Prod.ext
  · rw [physical,Prod.fst_sum]
    change field p q x = _
    rw [field]
    exact Finset.sum_congr rfl fun i _ => by
      simp [weight,atom,smul_smul,dist_eq_norm,div_eq_mul_inv]
  rw [physical,Prod.snd_sum]
  change jacobian p q x v = _
  rw [jacobian_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = q i • tidal v (x-p i)
  rw [tidal_eq,dist_eq_norm]
  module

private theorem atom_slope (X v w : Space) (hx : X ≠ 0) :
    HasDerivAt (fun r : ℝ => atom v (X+r • w)) (signal X v w) 0 := by
  have n := norm_ne_zero_iff.mpr hx
  have dX := line X w
  have dR := dX.norm_sq.sqrt (by simpa using pow_ne_zero 2 n)
  simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero] at dR
  have d := ((hasDerivAt_const 0 (1:ℝ)).div (dR.pow 3)
    (by simpa using pow_ne_zero 3 n)).smul dX
  have first : HasDerivAt (fun r : ℝ => (1/‖X+r • w‖^3) • (X+r • w)) (tidal w X) 0 := by
    convert! d using 1
    rw [tidal_eq]
    norm_num
    match_scalars <;> field_simp
  exact HasDerivAt.prodMk first (slope (tidal v) ((tidal_source v).analytic hx).differentiableAt w)

theorem physical_slope {i : Fin n} (hx : x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    HasDerivAt (fun r : ℝ => physical (p+r • -(Pi.single i w : Sites n)) q x v)
      (q i • signal (x-p i) v w) 0 := by
  let R := ∑ j ∈ Finset.univ.erase i, q j • atom v (x-p j)
  have h := ((atom_slope (x-p i) v w (sub_ne_zero.mpr hx)).const_smul (q i)).add_const R
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  dsimp only [Pi.smul_apply]
  rw [physical_eq,← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
  congr 1
  · simp [sub_eq_add_neg,add_assoc]
    rw [add_comm (r • w)]
  exact Finset.sum_congr rfl fun j hj => by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
