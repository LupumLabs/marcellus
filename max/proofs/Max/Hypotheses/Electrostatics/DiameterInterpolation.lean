import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Interpolation on a diameter

The functions (R² + t² - 2ht)^b for distinct heights h form a Chebyshev
system on (-R,R) for every negative real exponent b. Divide out one
column, differentiate and apply Rolle between consecutive samples.
Endpoints are admissible when all their bases are strictly positive.
-/

namespace Max.Hypotheses.Electrostatics.Diameter

open Set

set_option autoImplicit false
noncomputable section

def quad (R h t : ℝ) : ℝ := R ^ 2 + t ^ 2 - 2 * h * t

variable {R a h b t : ℝ}

theorem quad_pos (hh : |h| ≤ R) (ht : t ∈ Ioo (-R) R) : 0 < quad R h t := by
  have hlt := abs_lt.mpr ht
  have hmul : h * t ≤ R * |t| :=
    (le_abs_self _).trans ((abs_mul h t).le.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg t)))
  unfold quad
  nlinarith [sq_pos_of_pos (sub_pos.mpr hlt), sq_abs t]

private theorem quad_deriv (R h t : ℝ) :
    HasDerivAt (quad R h) (2 * t - 2 * h) t := by
  simpa using! (((hasDerivAt_id' t).pow 2).const_add (R ^ 2)).sub
    ((hasDerivAt_id' t).const_mul (2 * h))

private theorem column (pa : 0 < quad R a t) (ph : 0 < quad R h t) (b w : ℝ) :
    HasDerivAt (fun z => w * quad R h z ^ b / quad R a z ^ b)
      (2 * b * (R ^ 2 - t ^ 2) / (quad R a t * quad R a t ^ b) *
        ((a - h) * w * quad R h t ^ (b - 1))) t := by
  have hpow := Real.rpow_pos_of_pos pa b
  have d := (((quad_deriv R h t).rpow_const (p := b) (.inl ph.ne')).const_mul w).div
    ((quad_deriv R a t).rpow_const (p := b) (.inl pa.ne')) hpow.ne'
  convert! d using 1
  rw [Real.rpow_sub_one pa.ne', Real.rpow_sub_one ph.ne']
  field_simp
  unfold quad
  ring

private theorem between {s : Finset ℝ} {w : ℝ → ℝ} (ha : a ∈ s)
    (hs : ∀ h ∈ s, |h| ≤ R) (hb : b < 0) {x y : ℝ}
    (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (lt : x < y)
    (px : ∀ h ∈ s, 0 < quad R h x) (py : ∀ h ∈ s, 0 < quad R h y)
    (fx : ∑ h ∈ s, w h * quad R h x ^ b = 0)
    (fy : ∑ h ∈ s, w h * quad R h y ^ b = 0) :
    ∃ t ∈ Ioo x y, ∑ h ∈ s, (a - h) * w h * quad R h t ^ (b - 1) = 0 := by
  let f (z : ℝ) := ∑ h ∈ s, w h * quad R h z ^ b / quad R a z ^ b
  let g (z : ℝ) := 2 * b * (R ^ 2 - z ^ 2) / (quad R a z * quad R a z ^ b) *
    ∑ h ∈ s, (a - h) * w h * quad R h z ^ (b - 1)
  have sub : Ioo x y ⊆ Ioo (-R) R := Ioo_subset_Ioo hx.1 hy.2
  have pos (z : ℝ) (hz : z ∈ Icc x y) (i : ℝ) (hi : i ∈ s) : 0 < quad R i z := by
    rcases hz.1.eq_or_lt with rfl | left
    · exact px i hi
    rcases hz.2.eq_or_lt with rfl | right
    · exact py i hi
    exact quad_pos (hs i hi) (sub ⟨left, right⟩)
  have hd (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt f (g z) z := by
    unfold g f
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum fun i hi => column (pos z hz a ha) (pos z hz i hi) b (w i)
  obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := g) lt
    (fun z h => (hd z h).continuousAt.continuousWithinAt)
    (by simp only [f, div_eq_mul_inv, ← Finset.sum_mul, fx, fy, zero_mul])
    (fun z h => hd z (Ioo_subset_Icc_self h))
  have inside := sub hz
  have pa := quad_pos (hs a ha) inside
  have gap : 0 < R ^ 2 - z ^ 2 := by
    rw [sq_sub_sq]
    exact mul_pos (by linarith [inside.1]) (sub_pos.mpr inside.2)
  exact ⟨z, hz, (mul_eq_zero.mp eq).resolve_left
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb.ne) gap.ne') (by positivity))⟩

/-- As many distinct samples as heights determine all weights. -/
theorem interpolate (s : Finset ℝ) (hs : ∀ h ∈ s, |h| ≤ R) (hb : b < 0)
    (w : ℝ → ℝ) {n : ℕ} (size : s.card = n)
    (z : Fin n → ℝ) (inc : StrictMono z) (inside : ∀ i, z i ∈ Icc (-R) R)
    (pos : ∀ i, ∀ h ∈ s, 0 < quad R h (z i))
    (zeros : ∀ i, ∑ h ∈ s, w h * quad R h (z i) ^ b = 0) :
    ∀ h ∈ s, w h = 0 := by
  induction s using Finset.induction_on generalizing n b w with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at size
    subst n
    have lower (i : Fin s.card) :
        ∃ t ∈ Ioo (z i.castSucc) (z i.succ),
          ∑ h ∈ s, (a - h) * w h * quad R h t ^ (b - 1) = 0 := by
      obtain ⟨t, ht, eq⟩ := between (a := a) (by simp) hs hb
        (inside i.castSucc) (inside i.succ) (inc Fin.castSucc_lt_succ)
        (pos i.castSucc) (pos i.succ) (zeros i.castSucc) (zeros i.succ)
      exact ⟨t, ht, by simpa [Finset.sum_insert ha] using eq⟩
    choose u hu eq using lower
    have step : StrictMono u := fun i j hij =>
      (hu i).2.trans_le ((inc.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
        (hu j).1.le)
    have mid (i) : u i ∈ Ioo (-R) R :=
      ⟨(inside i.castSucc).1.trans_lt (hu i).1, (hu i).2.trans_le (inside i.succ).2⟩
    have rest := ih (fun h hh => hs h (Finset.mem_insert_of_mem hh))
      (show b - 1 < 0 by linarith) (fun h => (a - h) * w h) rfl u step
      (fun i => Ioo_subset_Icc_self (mid i))
      (fun i h hh => quad_pos (hs h (Finset.mem_insert_of_mem hh)) (mid i)) eq
    have vanishes (h : ℝ) (hh : h ∈ s) : w h = 0 :=
      (mul_eq_zero.mp (rest h hh)).resolve_left (sub_ne_zero.mpr (by rintro rfl; contradiction))
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hmem
    · have e := zeros 0
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by rw [vanishes i hi, zero_mul]),
        add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right
        (Real.rpow_pos_of_pos (pos 0 h hh) b).ne'
    · exact vanishes h hmem

end
end Max.Hypotheses.Electrostatics.Diameter
