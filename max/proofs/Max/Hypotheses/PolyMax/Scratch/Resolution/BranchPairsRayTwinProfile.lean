import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinData

/-! # Exact scalar count on the symmetry axis

The squared charge function is increasing and then decreasing.
The chosen level has exactly two preimages in the physical interval.
The lower one lies strictly below 1/2 and has positive axial slope.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinProfile

open BranchPairsRayTwinData Set

set_option autoImplicit false
noncomputable section


variable {A y z : ℝ}

def value (A y : ℝ) := 4*y^2*(A-y)^4 / (1+y^2)^3

def turn (A y : ℝ) := A-3*y-2*A*y^2

theorem deriv (A y : ℝ) : HasDerivAt (value A)
    (8*y*(A-y)^3 * turn A y / (1+y^2)^4) y := by
  have u := hasDerivAt_id' y
  have h := (((u.pow 2).const_mul 4).mul ((u.const_sub A).pow 4)).div
    (((u.pow 2).const_add 1).pow 3) (by change (1+y^2)^3 ≠ 0; positivity)
  convert! h using 1
  simp only [turn,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

theorem down (h : Range A) (yl : 0 ≤ y) (lt : y < z) : turn A z < turn A y := by
  unfold turn
  have pos := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt yl
    (by decide : (2:ℕ) ≠ 0)) (by linarith [h.lo] : 0 < A)
  linarith only [pos,lt]

theorem critical (h : Range A) : ∃ r ∈ Ioo (0:ℝ) 1, turn A r = 0 := by
  have c : Continuous (turn A) := by unfold turn; fun_prop
  have gt : 0 < turn A 0 := by unfold turn; linarith [h.lo]
  have lt : turn A 1 < 0 := by unfold turn; linarith [h.lo]
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
    (show (0:ℝ) ∈ Icc (turn A 1) (turn A 0) from ⟨lt.le,gt.le⟩)
  exact ⟨r,⟨lt_of_le_of_ne hr.1 fun e => gt.ne (by rw [← e] at eq; exact eq.symm),
    lt_of_le_of_ne hr.2 fun e => lt.ne (e ▸ eq)⟩,eq⟩

theorem one (A : ℝ) : value A 1 = (A-1)^4/2 := by unfold value; ring

theorem small (h : Range A) : ∃ y ∈ Ioo (0:ℝ) (1/2), value A y = value A 1 := by
  have c : Continuous (value A) := by unfold value; fun_prop (disch := intro v; positivity)
  have ap : 0 < A-1 := by linarith [h.lo]
  have low : value A 0 < value A 1 := by rw [one]; simp [value]; positivity
  have high : value A 1 < value A (1/2) := by
    rw [one,value]
    norm_num
    nlinarith only [pow_pos ap 4,pow_lt_pow_left₀ (show A-1 < A-1/2 by linarith)
      ap.le (by decide : (4:ℕ) ≠ 0)]
  obtain ⟨y,hy,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    c.continuousOn (show value A 1 ∈ Icc (value A 0) (value A (1/2)) from ⟨low.le,high.le⟩)
  exact ⟨y,⟨lt_of_le_of_ne hy.1 fun e => low.ne (e ▸ eq),
    lt_of_le_of_ne hy.2 fun e => high.ne' (e ▸ eq)⟩,eq⟩

theorem inventory (h : Range A) :
    ∃ y ∈ Ioo (0:ℝ) (1/2), value A y = value A 1 ∧ 0 < turn A y ∧
      ∀ z ∈ Ioo (0:ℝ) A, value A z = value A 1 → z = y ∨ z = 1 := by
  obtain ⟨y,hy,eq⟩ := small h
  obtain ⟨r,hr,zero⟩ := critical h
  have ra : r < A := by linarith [hr.2,h.lo]
  have c : Continuous (value A) := by unfold value; fun_prop (disch := intro v; positivity)
  have up : StrictMonoOn (value A) (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) c.continuousOn
    rw [interior_Icc]
    intro z hz
    rw [(deriv A z).deriv]
    have pos := zero.symm.trans_lt (down h hz.1.le hz.2)
    have zp := hz.1
    have za := sub_pos.mpr (hz.2.trans ra)
    positivity
  have fall : StrictAntiOn (value A) (Icc r A) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) c.continuousOn
    rw [interior_Icc]
    intro z hz
    rw [(deriv A z).deriv]
    have zn := (down h hr.1.le hz.1).trans_eq zero
    have zp := hr.1.trans hz.1
    have za := sub_pos.mpr hz.2
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) zn) (by positivity)
  have on : 1 ∈ Icc r A := ⟨hr.2.le,by linarith [h.lo]⟩
  have yr : y < r := by
    by_contra! le
    have ne := fall ⟨le,by linarith [hy.2,h.lo]⟩ on (by linarith [hy.2])
    exact ne.ne' eq
  refine ⟨y,hy,eq,zero ▸ down h hy.1.le yr,?_⟩
  intro z hz eqz
  rcases le_total z r with le|le
  · exact Or.inl (up.injOn ⟨hz.1.le,le⟩ ⟨hy.1.le,yr.le⟩ (eqz.trans eq.symm))
  exact Or.inr (fall.injOn ⟨le,hz.2.le⟩ on eqz)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinProfile
