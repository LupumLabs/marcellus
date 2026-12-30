import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusMixed

/-! # Local scaling by the measured second derivative

At level k>0 use failure of the second derivative test at k−1 to
bound the actual quadratic coefficient. At k=0 the unconditional
single-source estimate supplies the same form of bound. The cubic
remainder is then affordable at the radius gap/2^(k+106), even when
the inverse cost of the first derivative is 2^(2k+96).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCost

open Electrostatics Conditioned SplitScale BranchFlatMoment BranchFlatCost BranchBinarySlice
open BranchFlatDualPhysical BranchFlatField HeightMomentFrame Finset

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {ι : Type} [Fintype ι] {v : ι → Space}

def Weak (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (k : ℕ) :=
  k = 0 ∨ ¬Large p q c (k-1)

theorem Weak.rotate (h : Weak p q c k) (off : ∀ i, c ≠ p i) (U : Frame) :
    Weak (U ∘ p) q (U c) k := by
  rcases h with zero|bad
  · exact .inl zero
  right
  intro high
  apply bad
  have back := BranchBinaryFrame.large U.symm (p := U ∘ p)
    (fun i => U.injective.ne (off i)) high
  simpa [Function.comp_def] using back

theorem coefficients (v : ι → Space) (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (j : Fin 3) :
    Cost v (fun i => normalized p q c (v i) (v i) j) (9*‖normalized p q c‖) := by
  have bound (a b : Fin 3) : |tensor p q c j a b| ≤ ‖normalized p q c‖ := by
    rw [← entry off,← Real.norm_eq_abs]
    apply (PiLp.norm_apply_le _ _).trans
    apply ((normalized p q c (basis a)).le_opNorm _).trans
    rw [BranchHarmonicCubic.unit,mul_one]
    exact ((normalized p q c).le_opNorm _).trans_eq
      (by rw [BranchHarmonicCubic.unit,mul_one])
  have one (a b : Fin 3) : Cost v
      (fun i => tensor p q c j a b * v i a * v i b) ‖normalized p q c‖ := by
    apply (((coord v a).scale (tensor p q c j a b)).mul (coord v b)).mono
    simpa using bound a b
  refine ((total fun a => total (one a)).mono ?_).congr fun i => (action off q _ _ j).symm
  simp
  linarith

theorem quadratic (v : ι → Space) (live : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i)
    (weak : Weak p q c k) (j : Fin 3) :
    Cost v (fun i => term p q c (v i) j) (81 / gap p c * slope p q c / 2^k) := by
  rcases weak with zero|bad
  · simpa [zero] using BranchFlatLinear.term_cost v off q j
  by_cases z : k = 0
  · simpa [z] using BranchFlatLinear.term_cost v off q j
  have sp := slope_pos live off
  have gp := gap_pos off
  rw [large_iff live off,not_le,Nat.sub_add_cancel (by omega : 1 ≤ k)] at bad
  refine (((coefficients v off q j).scale (slope p q c / gap p c)).mono ?_).congr ?_
  · rw [abs_of_pos (by positivity : 0 < slope p q c / gap p c)]
    field_simp
    linarith only [bad]
  intro i
  rw [diagonal off,BranchFlatNormal.leading,PiLp.smul_apply,smul_eq_mul]
  field_simp

def precision (k : ℕ) := 2*k+96

def grid (k : ℕ) := k+86

def radius (p : Fin n → Space) (c : Space) (k : ℕ) := HeightMomentBox.radius p c (grid k)

theorem radius_eq (p : Fin n → Space) (c : Space) (k : ℕ) :
    radius p c k = gap p c / (2:ℝ)^(k+106) := rfl

theorem small (off : ∀ i, c ≠ p i) (k : ℕ) : 128*radius p c k ≤ gap p c :=
  HeightMomentBox.small off _

theorem price {R g s : ℝ} (gp : 0 < g) (sp : 0 < s)
    (eq : R = g / (2:ℝ)^(k+106)) :
    3*(2^precision k/s) * (R⁻¹*(65536*R^3/g^2*s + R^2*(81/g*s/2^k))) ≤ 1/2 := by
  rw [eq,precision,pow_add,pow_add _ k 106,mul_comm 2 k,pow_mul]
  field_simp
  norm_num

theorem residual (box : UnitBox v) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : Weak p q c k) (roots : ∀ i, Equilibrium p q (c + radius p c k • v i)) (j : Fin 3) :
    let R := radius p c k
    Cost v (fun i => fderiv ℝ (field p q) c (v i) j)
      (R⁻¹ * (65536*R^3/(gap p c)^2*slope p q c + R^2*(81/gap p c*slope p q c/2^k))) := by
  intro R
  have rp : 0 < R := HeightMomentBox.positive root.1 _
  have rem := expansion box root.1 rp (by linarith [small root.1 k]) q j
  have part := (quadratic v live root.1 weak j).scale (R^2)
  refine (((rem.add part).scale (-R⁻¹)).mono ?_).congr ?_
  · rw [abs_neg,abs_of_pos (inv_pos.mpr rp),abs_of_nonneg (sq_nonneg R)]
  intro i
  rw [sub_add_cancel,show field p q (c+R • v i) = 0 from (roots i).2,
    root.2,PiLp.zero_apply]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCost
