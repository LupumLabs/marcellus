import Max.Fracture.FrozenPatchRationalHeatWitness

/-! # Exact heat membership with the fixed drives `1/4` and `1` -/

namespace Max.FrozenPatchTwoAnchorHeat

open Max.FrozenPatchRationalHeatWitness
set_option autoImplicit false

def nodes (middle : ℚ) : Fin 3 → ℚ := ![1 / 4, middle, 1]

def atoms (middle : ℚ) : Fin 3 → Atom := fun i =>
  ⟨nodes middle i, ![(3 * middle - 11 / 8) / ((3 / 4) * (middle - 1 / 4)),
    (5 / 8) / ((middle - 1 / 4) * (1 - middle)),
    (19 / 8 - 3 * middle) / ((3 / 4) * (1 - middle))] i⟩

def targetAt (middle : ℚ) : ℚ := (80 * middle^2 + 100 * middle + 519) / 256

private theorem moments {b : ℚ} (left : 1 / 4 < b) (right : b < 1) :
    moment (atoms b) 0 = 8 ∧ moment (atoms b) 1 = 5 ∧ moment (atoms b) 2 = 29 / 8 ∧
    moment (atoms b) 4 = 29 / 4 - 2 * targetAt b := by
  have lne := (sub_pos.mpr left).ne'
  have rne := (sub_pos.mpr right).ne'
  have lne' : -1 + b * 4 ≠ 0 := by linarith only [left]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [FrozenPatchReachableSummary.moment, atoms, nodes, targetAt, Fin.sum_univ_three] <;>
    field_simp [lne, rne] <;> ring_nf <;> field_simp [lne'] <;> ring

private theorem ordered {b : ℚ} (left : 1 / 4 < b) (right : b < 1) :
    StrictMono (nodes b) := by
  intro i j order
  fin_cases i <;> fin_cases j <;> simp [nodes] at order ⊢ <;>
    linarith only [left, right]

theorem fits_at {b : ℚ} (lower : 11 / 24 < b) (upper : b < 19 / 24) :
    Fits (atoms b) (targetAt b) := by
  have left : 1 / 4 < b := by linarith only [lower]
  have right : b < 1 := by linarith only [upper]
  have posLeft := sub_pos.mpr left
  have posRight := sub_pos.mpr right
  refine ⟨ordered left right, ?_, moments left right⟩
  intro i
  fin_cases i
  · exact ⟨by norm_num [atoms, nodes], by norm_num [atoms, nodes],
      div_pos (by linarith only [lower]) (mul_pos (by norm_num) posLeft)⟩
  · exact ⟨by change -1 ≤ b; linarith only [left], right.le,
      div_pos (by norm_num) (mul_pos posLeft posRight)⟩
  · exact ⟨by norm_num [atoms, nodes], by norm_num [atoms, nodes],
      div_pos (by linarith only [upper]) (mul_pos (by norm_num) posRight)⟩

/-- The three low moments fix all three weights once the middle drive is given. -/
theorem parameters_of_fit {candidate : Fin 3 → Atom} {b target : ℚ}
    (locations : ∀ i, (candidate i).drive = nodes b i) (fit : Fits candidate target) :
    11 / 24 < b ∧ b < 19 / 24 ∧ target = targetAt b ∧ candidate = atoms b := by
  have left : 1 / 4 < b := by
    simpa [locations, nodes] using fit.1 (show (0 : Fin 3) < 1 by decide)
  have right : b < 1 := by
    simpa [locations, nodes] using fit.1 (show (1 : Fin 3) < 2 by decide)
  obtain ⟨_, valid, mass, first, second, fourth⟩ := fit
  simp [FrozenPatchReachableSummary.moment, Fin.sum_univ_three, locations, nodes] at mass first second
  have w0 : ((3 / 4) * (b - 1 / 4)) * (candidate 0).weight = 3 * b - 11 / 8 := by
    linear_combination second - (b + 1) * first + b * mass
  have w1 : ((b - 1 / 4) * (1 - b)) * (candidate 1).weight = 5 / 8 := by
    linear_combination -second + (5 / 4) * first - mass / 4
  have w2 : ((3 / 4) * (1 - b)) * (candidate 2).weight = 19 / 8 - 3 * b := by
    linear_combination second - (1 / 4 + b) * first + (b / 4) * mass
  have factor0 := mul_pos (by norm_num : (0 : ℚ) < 3 / 4) (sub_pos.mpr left)
  have factor1 := mul_pos (sub_pos.mpr left) (sub_pos.mpr right)
  have factor2 := mul_pos (by norm_num : (0 : ℚ) < 3 / 4) (sub_pos.mpr right)
  have positive0 := w0 ▸ mul_pos factor0 (valid 0).2.2
  have positive2 := w2 ▸ mul_pos factor2 (valid 2).2.2
  have equal : candidate = atoms b := by
    funext i
    apply congrArg₂ Atom.mk (locations i)
    fin_cases i
    · exact (eq_div_iff factor0.ne').mpr ((mul_comm _ _).trans w0)
    · exact (eq_div_iff factor1.ne').mpr ((mul_comm _ _).trans w1)
    · exact (eq_div_iff factor2.ne').mpr ((mul_comm _ _).trans w2)
  rw [equal, (moments left right).2.2.2] at fourth
  exact ⟨by linarith only [positive0], by linarith only [positive2], by linarith only [fourth], equal⟩

def Possible (target : ℚ) : Prop :=
  ∃ (b : ℚ) (candidate : Fin 3 → Atom),
    (∀ i, (candidate i).drive = nodes b i) ∧ Fits candidate target

def radicand (target : ℚ) : ℚ := (1024 * target - 1951) / 5

private theorem radicand_at (b : ℚ) : radicand (targetAt b) = (8 * b + 5)^2 := by
  unfold radicand targetAt
  ring

private theorem targetAt_increasing : StrictMonoOn targetAt (Set.Ici (0 : ℚ)) := by
  intro a ha b hb order
  have positive := mul_pos (sub_pos.mpr order)
    (show 0 < 80 * (a + b) + 100 by linarith only [ha.out, hb.out])
  unfold targetAt
  nlinarith only [positive]

private theorem middle_of_square {target : ℚ} (lower : 20939 / 9216 < target)
    (upper : target < 23339 / 9216) (square : Rat.sqrt (radicand target)^2 = radicand target) :
    let b := (Rat.sqrt (radicand target) - 5) / 8
    11 / 24 < b ∧ b < 19 / 24 ∧ target = targetAt b := by
  let r := Rat.sqrt (radicand target)
  change 11 / 24 < (r - 5) / 8 ∧ (r - 5) / 8 < 19 / 24 ∧ target = targetAt ((r - 5) / 8)
  have rn := Rat.sqrt_nonneg (radicand target)
  change 0 ≤ r at rn
  change r^2 = (1024 * target - 1951) / 5 at square
  have rl : (26 / 3 : ℚ)^2 < r^2 := by linarith only [lower, square]
  have ru : r^2 < (34 / 3 : ℚ)^2 := by linarith only [upper, square]
  have lowerRoot := (sq_lt_sq₀ (by norm_num) rn).mp rl
  have upperRoot := (sq_lt_sq₀ rn (by norm_num)).mp ru
  exact ⟨by linarith only [lowerRoot], by linarith only [upperRoot], by
    unfold targetAt
    nlinarith only [square]⟩

theorem possible_iff (target : ℚ) :
    Possible target ↔ 20939 / 9216 < target ∧ target < 23339 / 9216 ∧
      Rat.sqrt (radicand target)^2 = radicand target := by
  constructor
  · rintro ⟨b, candidate, locations, fit⟩
    obtain ⟨lo, hi, rfl, _⟩ := parameters_of_fit locations fit
    have nonneg : 0 ≤ b := by linarith only [lo]
    refine ⟨?_, ?_, ?_⟩
    · have bound := targetAt_increasing (by norm_num) nonneg lo
      norm_num [targetAt] at bound ⊢
      exact bound
    · have bound := targetAt_increasing nonneg (by norm_num) hi
      norm_num [targetAt] at bound ⊢
      exact bound
    · simpa only [pow_two] using (Rat.exists_mul_self (radicand (targetAt b))).mp
        ⟨8 * b + 5, by rw [radicand_at, pow_two]⟩
  · rintro ⟨lo, hi, square⟩
    obtain ⟨lower, upper, equal⟩ := middle_of_square lo hi square
    let b := (Rat.sqrt (radicand target) - 5) / 8
    refine ⟨b, atoms b, fun _ => rfl, ?_⟩
    simpa only [← equal, b] using fits_at lower upper

/-- Replay the candidate computed using the nonnegative rational square root. -/
def checkTarget (target : ℚ) : Bool :=
  check (atoms ((Rat.sqrt (radicand target) - 5) / 8)) target

theorem checkTarget_iff (target : ℚ) : checkTarget target = true ↔ Possible target := by
  constructor
  · intro ok
    exact ⟨_, atoms _, fun _ => rfl, check_iff.mp ok⟩
  · intro possible
    obtain ⟨lo, hi, square⟩ := (possible_iff target).mp possible
    obtain ⟨lower, upper, equal⟩ := middle_of_square lo hi square
    exact check_iff.mpr (by simpa only [← equal] using fits_at lower upper)

end Max.FrozenPatchTwoAnchorHeat
