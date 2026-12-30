import Max.Hypotheses.PolyMax.Annulus.Probe.Frame
import Max.Hypotheses.PolyMax.Annulus.Physical

/-! # Recovering scaled spatial coordinates from ten physical distance ratios -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset

set_option autoImplicit false
noncomputable section

variable {M δ : ℝ} {t : Fin 10 → ℕ} {x y v : Space}

def reading (v x : Space) (u : ℕ) : ℝ := ‖x - curve u‖ / ‖x - v‖

private def mass (v x : Space) : ℝ := (‖x - v‖⁻¹)^2

private def profile (v x : Space) (j : Fin 10) : ℝ :=
  mass v x * ![‖x‖^2,-2*x 0,1-2*x 1,-2*x 2,1,0,1,0,0,0] j

private theorem squared (v x : Space) (u : ℕ) :
    ∑ j, profile v x j * (u:ℝ)^j.val = (reading v x u)^2 := by
  simp [profile,mass,reading,Fin.sum_univ_succ,div_eq_mul_inv,mul_pow,
    EuclideanSpace.norm_sq_eq,curve]
  ring

private theorem extract (big : 8 ≤ M) (inj : Function.Injective t)
    (cap : ∀ i, (t i:ℝ) ≤ M^10)
    (close : ∀ i, |(reading v x (t i))^2 - (reading v y (t i))^2| ≤ δ)
    (j : Fin 10) : |profile v x j - profile v y j| ≤ M^1120 * δ := by
  let f (k : Fin 10) : ℂ := ((profile v x k - profile v y k : ℝ):ℂ)
  have unit : 1 ≤ M := by linarith
  have hd := big.trans (le_self_pow₀ unit (show 10 ≠ 0 by decide))
  have sample (i) : ‖∑ k, f k * (t i:ℂ)^k.val‖ ≤ δ := by
    have eq : (∑ k, f k * (t i:ℂ)^k.val) =
        (((reading v x (t i))^2 - (reading v y (t i))^2:ℝ):ℂ) := by
      rw [← squared,← squared,← sum_sub_distrib]
      simp [f,sub_mul]
    rw [eq,Complex.norm_real,Real.norm_eq_abs]
    exact close i
  have h := coefficient hd inj cap f sample j
  rw [← pow_mul] at h
  simpa only [f,Complex.norm_real,Real.norm_eq_abs] using h

private theorem upper (big : 8 ≤ M) (site : ‖v‖ ≤ M) (small : ‖x‖ ≤ 2*M)
    (ne : x ≠ v) (u : ℕ) (cap : (u:ℝ) ≤ M^10) :
    reading v x u ≤ M^44 * mass v x := by
  have unit : 1 ≤ M := by linarith
  have r : 0 < ‖x - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have high := big.trans (le_self_pow₀ unit (show 10 ≠ 0 by decide))
  have rad : ‖x - v‖ ≤ M^2 :=
    (norm_sub_le _ _).trans ((add_le_add small site).trans (by nlinarith))
  have d : ‖x - curve u‖ ≤ M^42 := by
    have hi := curve_upper high cap
    rw [← pow_mul,show 10 * 4 = (40:ℕ) by decide] at hi
    refine (norm_sub_le _ _).trans ((add_le_add small hi).trans ?_)
    calc
      _ ≤ 3 * M^40 := by linarith [le_self_pow₀ unit (show 40 ≠ 0 by decide)]
      _ ≤ M^2 * M^40 := by gcongr; nlinarith
      _ = _ := by ring
  rw [reading,mass,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ r (by positivity),sq ‖x-v‖,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul d rad (norm_nonneg _) (by positivity)).trans_eq
    (by ring)) r.le

private theorem difference (big : 8 ≤ M) (site : ‖v‖ ≤ M) (sx : ‖x‖ ≤ 2*M)
    (sy : ‖y‖ ≤ 2*M) (nx : x ≠ v) (ny : y ≠ v) (u : ℕ) (cap : (u:ℝ) ≤ M^10)
    (close : |reading v x u - reading v y u| ≤ δ) :
    |(reading v x u)^2 - (reading v y u)^2| ≤ δ * (M^44 * (mass v x + mass v y)) := by
  have pos (z) : 0 ≤ reading v z u := by unfold reading; positivity
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (pos _) (pos _)),mul_add (M^44),mul_comm δ]
  exact mul_le_mul (add_le_add (upper big site sx nx u cap) (upper big site sy ny u cap))
    close (abs_nonneg _) (by unfold mass; positivity)

private theorem weighted {B : ℝ}
    (control : ∀ j, |profile v x j - profile v y j| ≤ B) (j : Fin 3) :
    |mass v x * x j - mass v y * y j| ≤ B := by
  have h := abs_le.mp (control ⟨j.val+1,by omega⟩)
  have c : |mass v x - mass v y| ≤ B := by simpa [profile] using control 4
  have d := abs_le.mp c
  fin_cases j <;> norm_num [profile] at h ⊢ <;> apply abs_le.mpr <;>
    constructor <;> linarith! only [h,d]

private theorem coord_bound {a b z w B : ℝ} (big : 8 ≤ M)
    (left : |z| ≤ 2*M) (right : |w| ≤ 2*M) (diff : |a-b| ≤ B)
    (mix : |a*z-b*w| ≤ B) :
    |z-w| * (a+b) ≤ M^2 * B := by
  have pos := (abs_nonneg _).trans diff
  have both := (abs_add_le z w).trans (add_le_add left right)
  calc
    _ ≤ |(z-w)*(a+b)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    _ = |2*(a*z-b*w) - (a-b)*(z+w)| := by ring_nf
    _ ≤ |2*(a*z-b*w)| + |(a-b)*(z+w)| := abs_sub ..
    _ ≤ 2*B + B*(2*M+2*M) := by
      rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_mul]
      exact add_le_add (by gcongr) (mul_le_mul diff both (abs_nonneg _) pos)
    _ = (2+4*M)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) pos

private theorem space_bound {B : ℝ} (pos : 0 ≤ B) (coord : ∀ j, |x j - y j| ≤ B) :
    ‖x - y‖ ≤ 3*B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have low (j) : ‖(x - y) j‖ ≤ B := by simpa using coord j
  exact (sum_le_sum (s := univ) (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (low j) 2)).trans
    (by simp; nlinarith [sq_nonneg B])

/-- The physical ratio map has a uniform inverse estimate even as one
or both points approach the marked site. -/
theorem recover (big : 8 ≤ M) (site : ‖v‖ ≤ M) (sx : ‖x‖ ≤ 2*M)
    (sy : ‖y‖ ≤ 2*M) (nx : x ≠ v) (ny : y ≠ v) (inj : Function.Injective t)
    (cap : ∀ i, (t i:ℝ) ≤ M^10)
    (close : ∀ i, |reading v x (t i) - reading v y (t i)| ≤ δ) : ‖x-y‖ ≤ M^1167 * δ := by
  let a := mass v x
  let b := mass v y
  have pos := (abs_nonneg _).trans (close 0)
  have unit : 1 ≤ M := by linarith
  have nz : 0 < a+b := by
    have h : 0 < ‖x-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr nx)
    unfold a b mass
    positivity
  have control := extract big inj cap (fun i => difference big site sx sy nx ny (t i)
    (cap i) (close i))
  have diff : |a-b| ≤ M^1120 * (δ * (M^44 * (a+b))) := by
    simpa [profile,a,b] using control 4
  have coord (j) : |x j-y j| ≤ M^1166 * δ := by
    have px : |x j| ≤ 2*M := by simpa using (PiLp.norm_apply_le x j).trans sx
    have py : |y j| ≤ 2*M := by simpa using (PiLp.norm_apply_le y j).trans sy
    apply le_of_mul_le_mul_right _ nz
    exact (coord_bound big px py diff (weighted control j)).trans_eq (by ring)
  refine (space_bound ((abs_nonneg _).trans (coord 0)) coord).trans ?_
  rw [← mul_assoc,pow_succ' M 1166]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg (zero_le_one.trans unit) _)) pos

end
end Max.Hypotheses.PolyMax.Annulus.Probe
