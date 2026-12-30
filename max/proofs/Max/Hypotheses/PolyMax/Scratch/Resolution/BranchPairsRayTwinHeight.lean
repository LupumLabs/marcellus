import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinWeights

/-! # A quantitative exclusion away from the axis

The equal unit charges at (±1,0) are opposed by a positive charge
at height A. Write b=1/A. The pitchfork height T is the positive
solution of T²+3bT=2. If b is just above 1/3, the charge for an
off-axis equilibrium is strictly above the charge producing the
chosen axial equilibrium at height one.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinHeight

open BranchPairsRayTwinWeights

set_option autoImplicit false
noncomputable section


variable {b T t y U W R w : ℝ}

structure Pitch (b T : ℝ) : Prop where
  bp : 0 < b
  bs : b < 1
  tp : 0 < T
  ts : T < 1
  eq : T^2 + 3*b*T = 2

theorem exists_pitch (low : 1/3 < b) (hi : b < 1) : ∃ T, Pitch b T := by
  have ct : Continuous (fun y : ℝ => y^2 + 3*b*y) := by fun_prop
  obtain ⟨T,tp,eq⟩ := intermediate_value_Icc zero_le_one ct.continuousOn
    (show (2:ℝ) ∈ Set.Icc (0^2+3*b*0) (1^2+3*b*1) from
      ⟨by norm_num,by linarith⟩)
  change T^2 + 3*b*T = 2 at eq
  exact ⟨T,by linarith,hi,lt_of_le_of_ne tp.1 fun h => by rw [← h] at eq; norm_num at eq,
    lt_of_le_of_ne tp.2 fun h => by rw [h] at eq; linarith,eq⟩

theorem band (p : Pitch b T) (yp : 0 < y) (up : 0 < U) (rel : U = 1-b*y)
    (h : Shape y t U W R w) : (1-t^2)*T ≤ y ∧ y ≤ T := by
  have bp := p.bp
  have tp := p.tp
  have ts := p.ts
  have s := range h
  have sp := sub_pos.mpr s
  obtain ⟨lo,hi⟩ := height h up
  rw [rel] at lo hi
  constructor
  · by_contra! bad
    have high : (1+t^2*b^2)*((1-t^2)*T)^2 + 3*b*(1-t^2)*((1-t^2)*T) ≤
        2*(1-t^2) := by
      have bt : b*T ≤ 1 := mul_le_one₀ p.bs.le tp.le ts.le
      have bound : (1-t^2)*((b*T)^2) ≤ 2 := by
        exact (mul_le_one₀ (by linarith [sq_nonneg t]) (sq_nonneg _)
          (pow_le_one₀ (by positivity) bt)).trans (by norm_num)
      linear_combination (1-t^2)^2*p.eq + (1-t^2)*t^2*bound
    have lt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bad yp.le
      (by decide : (2:ℕ) ≠ 0)) (by positivity : 0 < 1+t^2*b^2)
    linarith only [lt,high,lo,mul_lt_mul_of_pos_left bad
      (by positivity : 0 < 3*b*(1-t^2))]
  · by_contra! bad
    nlinarith only [p.eq,hi,sq_nonneg (t*(1-b*y)),mul_pos bp (sub_pos.mpr bad),
      pow_lt_pow_left₀ bad tp.le (by decide : (2:ℕ) ≠ 0)]

theorem gap (p : Pitch b T) : 27*(1-b)^4 < 8*T^2*(1-b*T) := by
  have tp := p.tp
  have ts := p.ts
  have low : 1-b < 2*T/3 := by
    apply lt_of_mul_lt_mul_left _ tp.le
    nlinarith only [p.eq,mul_pos (sub_pos.mpr ts) (show 0 < 2-T by linarith)]
  have sq := pow_lt_pow_left₀ low (sub_nonneg.mpr p.bs.le) (by decide : (4:ℕ) ≠ 0)
  have hi := mul_nonneg (sq_nonneg T)
    (show 0 ≤ 1-T^2 by nlinarith only [tp,ts])
  linear_combination 27*sq + 8/3*T^2*p.eq + 8/3*hi

theorem exclude (p : Pitch b T) (yp : 0 < y) (up : 0 < U) (rel : U = 1-b*y)
    (h : Shape y t U W R w)
    (charge : (1-b)^4 = 2*W^2*y^2*U^4*(1+b^2*t^2)^3) : False := by
  have tp := p.tp
  have bp := p.bp
  have sp := sub_pos.mpr (range h)
  obtain ⟨lo,hi⟩ := band p yp up rel h
  have low : 8*T^2*(1-b*T) ≤ 27*(1-b)^4 := calc
    _ ≤ 8*T^2*U := by
      rw [rel]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hi bp.le) _) (by positivity)
    _ ≤ 2*T^2*U*(27*W^2*(1-t^2)^2*U^3) :=
      (show 8*T^2*U = 2*T^2*U*4 by ring).trans_le
        (mul_le_mul_of_nonneg_left (mass h) (by positivity))
    _ = 27*(2*W^2*((1-t^2)*T)^2*U^4*1) := by ring
    _ ≤ 27*(2*W^2*y^2*U^4*(1+b^2*t^2)^3) := by
      gcongr
      exact one_le_pow₀ (by nlinarith only [sq_nonneg (b*t)])
    _ = _ := by rw [charge]
  exact (gap p).not_ge low

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinHeight
