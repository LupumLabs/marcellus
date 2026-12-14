import Mhd.Frontiers.RankOneKypRecoveryBounds

/-! A uniform lower bound for the sum of the terminal pencils at distinct frequencies. -/

namespace Mhd.RankOneKypDistinctGap

open Matrix RankOneKypTraceGap RankOneKypPerspective RankOneKypRecoveryBounds

private abbrev Vec4 := Fin 4 → ℝ

private def bil (A : Mat4) (x y : Vec4) : ℝ := x ⬝ᵥ (A *ᵥ y)

private theorem bil_comm {A : Mat4} (hA : A.IsHermitian) (x y : Vec4) :
    bil A x y = bil A y x := by
  simpa only [bil, (isHermitian_iff_isSymm.mp hA).eq] using dotProduct_transpose_mulVec A x y

private theorem bil_nonneg {A : Mat4} (hA : A.PosSemidef) (v : Vec4) : 0 ≤ bil A v v := by
  simpa only [bil, star_trivial] using hA.dotProduct_mulVec_nonneg v

private theorem dot_self_nonneg (v : Vec4) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

private theorem bil_le_budget {A : Mat4} (hA : A.PosSemidef) (htrace : A.trace ≤ 4 / 5)
    (v : Vec4) : bil A v v ≤ (4 / 5) * (v ⬝ᵥ v) := by
  have h := bil_nonneg (posSemidef_trace_smul_one_sub hA) v
  simp only [bil, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h
  exact h.trans (mul_le_mul_of_nonneg_right htrace (dot_self_nonneg v))

private theorem bil_shift_nonneg {A : Mat4} (hA : A.PosSemidef) (u v : Vec4) (c : ℝ) :
    0 ≤ bil A v v + 2 * c * bil A u v + c ^ 2 * bil A u u := by
  calc
    0 ≤ bil A (v + c • u) (v + c • u) := bil_nonneg hA _
    _ = _ := by
      have h := bil_comm hA.1 v u
      simp only [bil, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at h ⊢
      rw [h]
      ring

/-- Flip the signs of the two coordinates of the upper physical block. -/
private def reflect (v : Vec4) : Vec4 := ![-v 0, -v 1, v 2, v 3]

private theorem reflect_dot_self (v : Vec4) : reflect v ⬝ᵥ reflect v = v ⬝ᵥ v := by
  norm_num [reflect, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three]

private theorem defect_bil_lower {N : Mat4} (hN : N.PosSemidef) (htrace : N.trace ≤ 4 / 5)
    (v : Vec4) : (3 / 5) * (v ⬝ᵥ v) ≤ bil (J0 - N) (reflect v) v := by
  let x : Vec4 := ![v 0, v 1, 0, 0]
  let y : Vec4 := ![0, 0, v 2, v 3]
  have hv : x + y = v := by
    ext i
    fin_cases i <;> norm_num [x, y, cons_val_two, cons_val_three] <;> rfl
  have hr : reflect v = y - x := by
    ext i
    fin_cases i <;> norm_num [reflect, x, y, cons_val_two, cons_val_three]
  have hnorm : v ⬝ᵥ v = (x ⬝ᵥ x) + (y ⬝ᵥ y) := by
    norm_num [x, y, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three]
    ring
  have hx : bil J0 x x = -(x ⬝ᵥ x) := by
    norm_num [bil, J0, x, dotProduct, mulVec_diagonal, Fin.sum_univ_four, cons_val_two,
      cons_val_three]
    ring
  have hy : bil J0 y y = (7 / 5) * (y ⬝ᵥ y) := by
    norm_num [bil, J0, y, dotProduct, mulVec_diagonal, Fin.sum_univ_four, cons_val_two,
      cons_val_three]
    ring
  have hs : (J0 - N).IsHermitian := (isHermitian_diagonal _).sub hN.1
  -- The upper–lower cross terms cancel when the upper block is reflected.
  have hsplit : bil (J0 - N) (reflect v) v = bil (J0 - N) y y - bil (J0 - N) x x := by
    rw [hr, ← hv]
    have hcross := bil_comm hs y x
    simp only [bil, mulVec_add, dotProduct_add, sub_dotProduct] at hcross ⊢
    rw [hcross]
    ring
  have hsub (z : Vec4) : bil (J0 - N) z z = bil J0 z z - bil N z z := by
    simp only [bil, sub_mulVec, dotProduct_sub]
  rw [hsplit, hsub, hsub, hx, hy, hnorm]
  linarith only [bil_nonneg hN x, bil_le_budget hN htrace y, dot_self_nonneg x]

/-- Positive semidefinite terminal endpoints with `1 < ρ < 7/5` have a sum bounded below
by `(45/296)(ρ - 1)²` times the identity matrix. -/
theorem terminal_endpoint_sum_gap {U : Mat4} {a b W ρ : ℝ}
    (_hs : U.IsSymm) (hρ : 1 < ρ) (hρ' : ρ < 7 / 5)
    (hX : (pencil U a b W (4 / 3)).PosSemidef)
    (hY : (pencil U a b (ρ * W) (4 / 3)).PosSemidef) :
    (pencil U a b W (4 / 3) + pencil U a b (ρ * W) (4 / 3) -
      ((45 / 296) * (ρ - 1) ^ 2) • 1).PosSemidef := by
  let X := pencil U a b W (4 / 3)
  let Y := pencil U a b (ρ * W) (4 / 3)
  let N := terminalPenalty U
  let δ := ρ - 1
  let k := (75 / 296 : ℝ) * δ
  have hδ : 0 ≤ δ := sub_nonneg.mpr hρ.le
  have hk : 0 ≤ k := by positivity
  have hN := terminalPenalty_posSemidef U
  have htraceX : X.trace = 4 / 5 - N.trace := trace_pencil_terminal U a b W
  have htraceY : Y.trace = 4 / 5 - N.trace := trace_pencil_terminal U a b (ρ * W)
  have hbudgetN : N.trace ≤ 4 / 5 := by linarith only [htraceX, hX.trace_nonneg]
  have hbudgetX : X.trace ≤ 4 / 5 := by linarith only [htraceX, hN.trace_nonneg]
  have hbudgetY : Y.trace ≤ 4 / 5 := by linarith only [htraceY, hN.trace_nonneg]
  have hdefect : ρ • X - Y = δ • (J0 - N) := by
    simp only [X, Y, δ, N, pencil_terminal_eq, drift]
    module
  have hρsq : ρ ^ 2 + 1 ≤ 74 / 25 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hρ'.le) (show 0 ≤ 7 / 5 + ρ by linarith only [hρ])]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((hX.1.add hY.1).sub (isHermitian_one.smul (IsSelfAdjoint.all _))) ?_
  intro v
  let u := reflect v
  have hu : u ⬝ᵥ u = v ⬝ᵥ v := reflect_dot_self v
  have hcross : ρ * bil X u v - bil Y u v = δ * bil (J0 - N) u v := by
    simpa only [bil, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
      using congrArg (fun A => bil A u v) hdefect
  -- Complete the square using the two PSD forms with opposite shifts of the same vector.
  have hcombined : 0 ≤ bil X v v + bil Y v v - 2 * k * δ * bil (J0 - N) u v +
      k ^ 2 * (ρ ^ 2 * bil X u u + bil Y u u) := by
    rw [mul_assoc (2 * k), ← hcross]
    nlinarith only [add_nonneg (bil_shift_nonneg hX u v (-k * ρ)) (bil_shift_nonneg hY u v k)]
  have hlinear : 2 * k * δ * ((3 / 5) * (v ⬝ᵥ v)) ≤ 2 * k * δ * bil (J0 - N) u v :=
    mul_le_mul_of_nonneg_left (defect_bil_lower hN hbudgetN v) (by positivity)
  have hquadX : bil X u u ≤ (4 / 5) * (v ⬝ᵥ v) := by
    simpa only [hu] using bil_le_budget hX hbudgetX u
  have hquadY : bil Y u u ≤ (4 / 5) * (v ⬝ᵥ v) := by
    simpa only [hu] using bil_le_budget hY hbudgetY u
  have hquadratic : k ^ 2 * (ρ ^ 2 * bil X u u + bil Y u u) ≤
      k ^ 2 * ((74 / 25) * ((4 / 5) * (v ⬝ᵥ v))) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
    calc
      _ ≤ ρ ^ 2 * ((4 / 5) * (v ⬝ᵥ v)) + (4 / 5) * (v ⬝ᵥ v) :=
        add_le_add (mul_le_mul_of_nonneg_left hquadX (sq_nonneg ρ)) hquadY
      _ = (ρ ^ 2 + 1) * ((4 / 5) * (v ⬝ᵥ v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hρsq (mul_nonneg (by norm_num) (dot_self_nonneg v))
  have hconstant : 2 * k * δ * ((3 / 5) * (v ⬝ᵥ v)) -
      k ^ 2 * ((74 / 25) * ((4 / 5) * (v ⬝ᵥ v))) = (45 / 296) * δ ^ 2 * (v ⬝ᵥ v) := by
    dsimp [k]
    ring
  simp only [star_trivial, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul]
  change 0 ≤ bil X v v + bil Y v v - (45 / 296) * δ ^ 2 * (v ⬝ᵥ v)
  rw [← hconstant]
  linarith only [hcombined, hlinear, hquadratic]

end Mhd.RankOneKypDistinctGap
