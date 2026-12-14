import Max.Remeshing.RemeshingProjectionFiniteGain
import Max.Remeshing.RemeshingProjectionPalindrome
import Max.Remeshing.RemeshingProjectionNestedControls

/-! # Controls for the finite-family bound

`twoLines 0` and `twoLines 1` project the plane onto the lines through `(10, 1)` and `(10, -1)`.
`twoMeet A` is the identity for `A = ∅`, `twoLines i` for `A = {i}` and zero for `A = {0, 1}`.
`twoLines_regular_iff`: `MeetRegular twoLines twoMeet b` holds exactly when `0 ≤ b` and
`101 ≤ b ^ 2`. `twoLines_dist_fails`: `firstVisit 1 2 = 3`, the word `[0, 1]` at `x = (1, 0)` has
`2 * loss = 50201 / 1030301`, and the conclusion of `dist_meet_le` with `b = 1`, where regularity
fails, is false there.

`shrinkMeet A` moves `y` one tenth of the way to the line `1` if `1 ∈ A`, to the line `0` if only
`0 ∈ A`, and fixes `y` if `A = ∅`. `shrink_reg`: the second field of `MeetRegular` holds with
`b = 1/10`. `shrink_not_fix`: the first field fails. `shrink_dist_fails`: `firstVisit (1/10) 2 =
3/25`, the word `[0, 1]` at `x = (10, 3)` has `2 * loss = 8324000 / 1030301`, the squared
distance from `x` to `shrinkMeet {0, 1} x` is `16 / 101`, and the conclusion of `dist_meet_le`
with `b = 1/10` is false there. So `dist_meet_le` needs the first field.

`id_read_fails`: for the single letter `axisLine` and `E A = id`, the second field of
`MeetRegular` holds with `b = 1`, the first fails, and the conclusion of `read_sq_le_of_regular`
fails at the read and input `(0, 1)` for the word `[0]`.

`planes` are the projections `planeXY`, `planeXZ`, `planeDiag` of
`Max.RemeshingProjectionPalindrome` onto the planes `z = 0`, `y = 0` and `x = y` of
three-dimensional Euclidean space. `planeMeet A` is given in coordinates; by the first field of
`planes_regular` it maps into the meet of the planes of `A`. Each pair of planes contains a common
nonzero vector and only `0` lies in all three (`planes_meets`). `planes_regular`:
`MeetRegular planes planeMeet 3`. `planes_read_sq_le`: every word over the three
planes, every read `g` and every input `x` give
`⟪g, W x - x⟫_ℝ ^ 2 ≤ 66564 * ‖g - planeMeet w.toFinset g‖ ^ 2 * (2 * loss (w.map planes) x)`,
since `4 * firstVisit 3 3 ^ 2 = 66564`. Lean proves no lower bound near this constant.
-/

namespace Max.RemeshingProjectionFiniteGainControls

open RemeshingProjectionCycle RemeshingProjectionReturnControls RemeshingProjectionFiniteGain
open RemeshingProjectionConeOrderControls RemeshingProjectionNestedControls
open RemeshingProjectionPalindrome
open scoped InnerProductSpace

set_option autoImplicit false

private theorem norm_le_of_sq {d : ℝ} {m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c)
    (h : d ^ 2 ≤ c ^ 2 * m ^ 2) : d ≤ c * m := by
  have hcm : 0 ≤ c * m := mul_nonneg hc hm
  nlinarith [sq_nonneg (d - c * m), sq_nonneg (d + c * m)]

private theorem sq_le_of_norm {d m : ℝ} (hd : 0 ≤ d) (h : d ≤ m) : d ^ 2 ≤ m ^ 2 :=
  pow_le_pow_left₀ hd h 2

section TwoLines

/-- The projections onto the lines through `(10, 1)` and `(10, -1)`. -/
noncomputable def twoLines : Fin 2 → Projection Plane :=
  ![hyperplane (vec 1 (-10)) (by rw [vec_inner]; norm_num),
    hyperplane (vec 1 10) (by rw [vec_inner]; norm_num)]

theorem twoLines_zero (u v : ℝ) :
    twoLines 0 (vec u v) = vec ((100 * u + 10 * v) / 101) ((10 * u + v) / 101) := by
  simp only [twoLines, Matrix.cons_val_zero]
  rw [hyperplane_vec]
  congr 1 <;> ring

theorem twoLines_one (u v : ℝ) :
    twoLines 1 (vec u v) = vec ((100 * u - 10 * v) / 101) ((-10 * u + v) / 101) := by
  simp only [twoLines, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hyperplane_vec]
  congr 1 <;> ring

private theorem dist_zero_sq (u v : ℝ) :
    ‖vec u v - twoLines 0 (vec u v)‖ ^ 2 = (u - 10 * v) ^ 2 / 101 := by
  rw [twoLines_zero, vec_sub, vec_norm_sq]
  ring

private theorem dist_one_sq (u v : ℝ) :
    ‖vec u v - twoLines 1 (vec u v)‖ ^ 2 = (u + 10 * v) ^ 2 / 101 := by
  rw [twoLines_one, vec_sub, vec_norm_sq]
  ring

/-- The projection onto the meet of the lines of `A`. -/
noncomputable def twoMeet (A : Finset (Fin 2)) (y : Plane) : Plane :=
  if (0 : Fin 2) ∈ A then (if (1 : Fin 2) ∈ A then 0 else twoLines 0 y)
  else (if (1 : Fin 2) ∈ A then twoLines 1 y else y)

private theorem twoLines_fix : ∀ (A : Finset (Fin 2)), ∀ i ∈ A, ∀ z,
    twoLines i (twoMeet A z) = twoMeet A z := by
  intro A i hi z
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
    simp only [twoMeet, h0, h1, if_true, if_false, map_zero]
  · fin_cases i
    · exact (twoLines 0).idempotent z
    · exact absurd hi h1
  · fin_cases i
    · exact absurd hi h0
    · exact (twoLines 1).idempotent z
  · fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1

/-- `MeetRegular twoLines twoMeet b` holds exactly when `0 ≤ b` and `101 ≤ b ^ 2`. -/
theorem twoLines_regular_iff (b : ℝ) :
    MeetRegular twoLines twoMeet b ↔ 0 ≤ b ∧ 101 ≤ b ^ 2 := by
  constructor
  · intro R
    have hb := R.nonneg
    refine ⟨hb, ?_⟩
    set m := ‖vec 1 0 - twoLines 0 (vec 1 0)‖
    have hm2 : m ^ 2 = 1 / 101 := by rw [dist_zero_sq]; norm_num
    have h1 : ‖vec 1 0 - twoLines 1 (vec 1 0)‖ ≤ m := by
      have e : ‖vec 1 0 - twoLines 1 (vec 1 0)‖ ^ 2 = m ^ 2 := by
        rw [dist_one_sq, hm2]; norm_num
      nlinarith [norm_nonneg (vec 1 0 - twoLines 1 (vec 1 0)), norm_nonneg
        (vec 1 0 - twoLines 0 (vec 1 0))]
    have key := R.reg {0, 1} (vec 1 0) m (norm_nonneg _) (by
      intro i hi
      fin_cases i
      · exact le_rfl
      · exact h1)
    have e : twoMeet {0, 1} (vec 1 0) = 0 := by simp [twoMeet]
    rw [e, sub_zero] at key
    have one : ‖vec (1 : ℝ) 0‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), vec_norm_sq]; norm_num
    rw [one] at key
    have hbm : 0 ≤ b * m := le_trans zero_le_one key
    have sq := pow_le_pow_left₀ zero_le_one key 2
    rw [mul_pow, hm2] at sq
    linarith
  · rintro ⟨hb, hb2⟩
    have b1 : 1 ≤ b := by nlinarith
    refine ⟨twoLines_fix, ?_⟩
    intro A x m hm h
    have hx := vec_eta x
    rw [hx]
    set u := x 0
    set v := x 1
    have d0 : (0 : Fin 2) ∈ A → (u - 10 * v) ^ 2 / 101 ≤ m ^ 2 := fun h0 => by
      rw [← dist_zero_sq]
      exact sq_le_of_norm (norm_nonneg _) (by rw [← hx]; exact h 0 h0)
    have d1 : (1 : Fin 2) ∈ A → (u + 10 * v) ^ 2 / 101 ≤ m ^ 2 := fun h1 => by
      rw [← dist_one_sq]
      exact sq_le_of_norm (norm_nonneg _) (by rw [← hx]; exact h 1 h1)
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
      simp only [twoMeet, h0, h1, if_true, if_false]
    · rw [sub_zero]
      have := d0 h0
      have := d1 h1
      refine norm_le_of_sq hm hb ?_
      rw [vec_norm_sq]
      nlinarith
    · rw [← hx]
      nlinarith [h 0 h0]
    · rw [← hx]
      nlinarith [h 1 h1]
    · rw [sub_self, norm_zero]
      positivity

/-- `firstVisit 1 2 = 3`, the word `[0, 1]` at `(1, 0)` has `2 * loss = 50201 / 1030301`, and the
conclusion of `dist_meet_le` with `b = 1` fails there. -/
theorem twoLines_dist_fails :
    firstVisit 1 2 = 3 ∧
      2 * loss (([0, 1] : List (Fin 2)).map twoLines) (vec 1 0) = 50201 / 1030301 ∧
      ¬ (‖vec 1 0 - twoMeet ([0, 1] : List (Fin 2)).toFinset (vec 1 0)‖ ≤
        firstVisit 1 ([0, 1] : List (Fin 2)).toFinset.card *
          Real.sqrt (2 * loss (([0, 1] : List (Fin 2)).map twoLines) (vec 1 0))) := by
  have hset : ([0, 1] : List (Fin 2)).toFinset = {0, 1} := by decide
  have hm : twoMeet {0, 1} (vec 1 0) = 0 := by simp [twoMeet]
  have twice : 2 * loss (([0, 1] : List (Fin 2)).map twoLines) (vec 1 0) = 50201 / 1030301 := by
    rw [word_loss]
    simp only [List.map_cons, List.map_nil, wordMap_cons, wordMap_nil, twoLines_zero,
      twoLines_one, vec_norm_sq]
    norm_num
  have hv : firstVisit 1 2 = 3 := by norm_num [firstVisit]
  refine ⟨hv, twice, ?_⟩
  rw [hset, hm, sub_zero, Finset.card_pair (by decide), hv, twice]
  intro h
  have one : ‖vec (1 : ℝ) 0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), vec_norm_sq]; norm_num
  rw [one] at h
  have sq := pow_le_pow_left₀ zero_le_one h 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at sq
  norm_num at sq

/-- Move one tenth of the way to the line `1` if `1 ∈ A`, else to the line `0` if `0 ∈ A`. -/
noncomputable def shrinkMeet (A : Finset (Fin 2)) (y : Plane) : Plane :=
  if (1 : Fin 2) ∈ A then y - (1 / 10 : ℝ) • (y - twoLines 1 y)
  else if (0 : Fin 2) ∈ A then y - (1 / 10 : ℝ) • (y - twoLines 0 y) else y

/-- The second field of `MeetRegular twoLines shrinkMeet (1 / 10)` holds. -/
theorem shrink_reg : ∀ (A : Finset (Fin 2)) (x : Plane) (m : ℝ), 0 ≤ m →
    (∀ i ∈ A, ‖x - twoLines i x‖ ≤ m) → ‖x - shrinkMeet A x‖ ≤ 1 / 10 * m := by
  intro A x m hm h
  by_cases h1 : (1 : Fin 2) ∈ A
  · simp only [shrinkMeet, h1, if_true, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (h 1 h1) (by norm_num)
  · by_cases h0 : (0 : Fin 2) ∈ A
    · simp only [shrinkMeet, h1, h0, if_true, if_false, sub_sub_cancel, norm_smul,
        Real.norm_eq_abs]
      rw [abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (h 0 h0) (by norm_num)
    · simp only [shrinkMeet, h1, h0, if_false, sub_self, norm_zero]
      positivity

/-- The first field of `MeetRegular twoLines shrinkMeet b` fails. -/
theorem shrink_not_fix :
    ¬ ∀ (A : Finset (Fin 2)), ∀ i ∈ A, ∀ z, twoLines i (shrinkMeet A z) = shrinkMeet A z := by
  intro h
  have e := h {1} 1 (Finset.mem_singleton_self 1) (vec 10 3)
  simp only [shrinkMeet, Finset.mem_singleton_self, if_true, twoLines_one, vec_sub, vec_smul]
    at e
  have := congrArg (fun z : Plane => z 0) e
  norm_num [vec] at this

/-- `firstVisit (1/10) 2 = 3/25`, the word `[0, 1]` at `(10, 3)` has
`2 * loss = 8324000 / 1030301`, `‖x - shrinkMeet {0, 1} x‖ ^ 2 = 16 / 101`, and the conclusion of
`dist_meet_le` with `b = 1/10` fails there. -/
theorem shrink_dist_fails :
    firstVisit (1 / 10) 2 = 3 / 25 ∧
      2 * loss (([0, 1] : List (Fin 2)).map twoLines) (vec 10 3) = 8324000 / 1030301 ∧
      ‖vec 10 3 - shrinkMeet {0, 1} (vec 10 3)‖ ^ 2 = 16 / 101 ∧
      ¬ (‖vec 10 3 - shrinkMeet ([0, 1] : List (Fin 2)).toFinset (vec 10 3)‖ ≤
        firstVisit (1 / 10) ([0, 1] : List (Fin 2)).toFinset.card *
          Real.sqrt (2 * loss (([0, 1] : List (Fin 2)).map twoLines) (vec 10 3))) := by
  have hset : ([0, 1] : List (Fin 2)).toFinset = {0, 1} := by decide
  have twice : 2 * loss (([0, 1] : List (Fin 2)).map twoLines) (vec 10 3) =
      8324000 / 1030301 := by
    rw [word_loss]
    simp only [List.map_cons, List.map_nil, wordMap_cons, wordMap_nil, twoLines_zero,
      twoLines_one, vec_norm_sq]
    norm_num
  have left : ‖vec 10 3 - shrinkMeet {0, 1} (vec 10 3)‖ ^ 2 = 16 / 101 := by
    simp only [shrinkMeet, Finset.mem_insert, Finset.mem_singleton, or_true, if_true,
      sub_sub_cancel, twoLines_one, vec_sub, vec_smul, vec_norm_sq]
    norm_num
  have hv : firstVisit (1 / 10) 2 = 3 / 25 := by norm_num [firstVisit]
  refine ⟨hv, twice, left, ?_⟩
  rw [hset, Finset.card_pair (by decide), hv, twice]
  intro h
  have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [left, mul_pow, Real.sq_sqrt (by norm_num)] at sq
  norm_num at sq

/-- For the letter `axisLine` and `E A = id`, the second field of `MeetRegular` holds with
`b = 1`, the first fails, and the conclusion of `read_sq_le_of_regular` fails at the read and
input `(0, 1)` for the word `[0]`. -/
theorem id_read_fails :
    let P : Fin 1 → Projection Plane := fun _ => axisLine
    let E : Finset (Fin 1) → Plane → Plane := fun _ y => y
    (∀ (A : Finset (Fin 1)) (x : Plane) (m : ℝ), 0 ≤ m → (∀ i ∈ A, ‖x - P i x‖ ≤ m) →
        ‖x - E A x‖ ≤ 1 * m) ∧
      ¬ (∀ (A : Finset (Fin 1)), ∀ i ∈ A, ∀ z, P i (E A z) = E A z) ∧
      ¬ (⟪vec 0 1, wordMap (([0] : List (Fin 1)).map P) (vec 0 1) - vec 0 1⟫_ℝ ^ 2 ≤
        4 * firstVisit 1 ([0] : List (Fin 1)).toFinset.card ^ 2 *
          ‖vec 0 1 - E ([0] : List (Fin 1)).toFinset (vec 0 1)‖ ^ 2 *
            (2 * loss (([0] : List (Fin 1)).map P) (vec 0 1))) := by
  intro P E
  refine ⟨fun A x m hm _ => by simp [E, hm], fun h => ?_, ?_⟩
  · have e := h {0} 0 (Finset.mem_singleton_self 0) (vec 0 1)
    simp only [P, E, axisLine_vec] at e
    have := congrArg (fun z : Plane => z 1) e
    norm_num [vec] at this
  · simp only [P, E, List.map_cons, List.map_nil, wordMap_cons, wordMap_nil, axisLine_vec,
      sub_self, norm_zero, vec_sub, vec_inner]
    norm_num

end TwoLines

section Planes

/-- `planeXY`, `planeXZ`, `planeDiag`: the planes `z = 0`, `y = 0`, `x = y`. -/
noncomputable def planes : Fin 3 → Projection Space := ![planeXY, planeXZ, planeDiag]

/-- The projection onto the meet of the planes of `A`, in coordinates. -/
noncomputable def planeMeet (A : Finset (Fin 3)) (y : Space) : Space :=
  vec3 (if (1 : Fin 3) ∈ A then (if (2 : Fin 3) ∈ A then 0 else y 0)
      else (if (2 : Fin 3) ∈ A then (y 0 + y 1) / 2 else y 0))
    (if (1 : Fin 3) ∈ A then 0 else (if (2 : Fin 3) ∈ A then (y 0 + y 1) / 2 else y 1))
    (if (0 : Fin 3) ∈ A then 0 else y 2)

private theorem vec3_apply_zero (a b c : ℝ) : (vec3 a b c) 0 = a := rfl
private theorem vec3_apply_one (a b c : ℝ) : (vec3 a b c) 1 = b := rfl
private theorem vec3_apply_two (a b c : ℝ) : (vec3 a b c) 2 = c := rfl

/-- Each pair of planes meets in a line, and only `0` lies in all three. -/
theorem planes_meets :
    (planeXY (vec3 1 0 0) = vec3 1 0 0 ∧ planeXZ (vec3 1 0 0) = vec3 1 0 0) ∧
      (planeXY (vec3 1 1 0) = vec3 1 1 0 ∧ planeDiag (vec3 1 1 0) = vec3 1 1 0) ∧
      (planeXZ (vec3 0 0 1) = vec3 0 0 1 ∧ planeDiag (vec3 0 0 1) = vec3 0 0 1) ∧
      ∀ y : Space, planeXY y = y → planeXZ y = y → planeDiag y = y → y = 0 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [planeXY_apply]
  · rw [planeXZ_apply]
  · rw [planeXY_apply]
  · rw [planeDiag_apply]; norm_num
  · rw [planeXZ_apply]
  · rw [planeDiag_apply]; norm_num
  · intro y h1 h2 h3
    rw [vec3_eta y] at h1 h2 h3 ⊢
    rw [planeXY_apply] at h1
    rw [planeXZ_apply] at h2
    rw [planeDiag_apply] at h3
    have c0 := congrArg (fun z : Space => z 2) h1
    have b0 := congrArg (fun z : Space => z 1) h2
    have a0 := congrArg (fun z : Space => z 0) h3
    simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two] at c0 b0 a0
    have e : vec3 (y 0) (y 1) (y 2) = vec3 0 0 0 := by
      congr 1 <;> linarith
    rw [e]
    ext i
    fin_cases i <;> rfl

private theorem planes_fix : ∀ (A : Finset (Fin 3)), ∀ i ∈ A, ∀ z,
    planes i (planeMeet A z) = planeMeet A z := by
  intro A i hi z
  fin_cases i
  · change planeXY (planeMeet A z) = planeMeet A z
    have h0 : (0 : Fin 3) ∈ A := hi
    simp only [planeMeet, h0, if_true, planeXY_apply]
  · change planeXZ (planeMeet A z) = planeMeet A z
    have h1 : (1 : Fin 3) ∈ A := hi
    simp only [planeMeet, h1, if_true, planeXZ_apply]
  · change planeDiag (planeMeet A z) = planeMeet A z
    have h2 : (2 : Fin 3) ∈ A := hi
    by_cases h1 : (1 : Fin 3) ∈ A <;>
      simp only [planeMeet, h1, h2, if_true, if_false, planeDiag_apply] <;>
      congr 1 <;> ring

/-- `MeetRegular planes planeMeet 3`. -/
theorem planes_regular : MeetRegular planes planeMeet 3 := by
  refine ⟨planes_fix, ?_⟩
  intro A x m hm h
  have hx := vec3_eta x
  rw [hx]
  set u := x 0
  set v := x 1
  set w := x 2
  have d0 : (0 : Fin 3) ∈ A → w ^ 2 ≤ m ^ 2 := fun h0 => by
    have e : ‖vec3 u v w - planeXY (vec3 u v w)‖ ^ 2 = w ^ 2 := by
      rw [planeXY_apply, vec3_sub, vec3_norm_sq]; ring
    rw [← e]
    exact sq_le_of_norm (norm_nonneg _) (by rw [← hx]; exact h 0 h0)
  have d1 : (1 : Fin 3) ∈ A → v ^ 2 ≤ m ^ 2 := fun h1 => by
    have e : ‖vec3 u v w - planeXZ (vec3 u v w)‖ ^ 2 = v ^ 2 := by
      rw [planeXZ_apply, vec3_sub, vec3_norm_sq]; ring
    rw [← e]
    exact sq_le_of_norm (norm_nonneg _) (by rw [← hx]; exact h 1 h1)
  have d2 : (2 : Fin 3) ∈ A → (u - v) ^ 2 / 2 ≤ m ^ 2 := fun h2 => by
    have e : ‖vec3 u v w - planeDiag (vec3 u v w)‖ ^ 2 = (u - v) ^ 2 / 2 := by
      rw [planeDiag_apply, vec3_sub, vec3_norm_sq]; ring
    rw [← e]
    exact sq_le_of_norm (norm_nonneg _) (by rw [← hx]; exact h 2 h2)
  refine norm_le_of_sq hm (by norm_num) ?_
  have hm2 := sq_nonneg m
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
    by_cases h2 : (2 : Fin 3) ∈ A <;>
    simp only [planeMeet, h0, h1, h2, if_true, if_false, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two, vec3_sub, vec3_norm_sq]
  · have := d0 h0; have := d1 h1; have := d2 h2
    nlinarith [sq_nonneg (u - 2 * v), sq_nonneg (u + v)]
  · have := d0 h0; have := d1 h1
    nlinarith
  · have := d0 h0; have := d2 h2
    nlinarith
  · have := d0 h0
    nlinarith
  · have := d1 h1; have := d2 h2
    nlinarith [sq_nonneg (u - 2 * v), sq_nonneg (u + v)]
  · have := d1 h1
    nlinarith
  · have := d2 h2
    nlinarith
  · nlinarith

/-- `4 * firstVisit 3 3 ^ 2 = 66564`. -/
theorem planes_constant : 4 * firstVisit 3 (Fintype.card (Fin 3)) ^ 2 = 66564 := by
  norm_num [firstVisit]

/-- Every word `w` over the three planes, every read `g` and every input `x` give
`⟪g, W x - x⟫_ℝ ^ 2 ≤ 66564 * ‖g - planeMeet w.toFinset g‖ ^ 2 * (2 * loss (w.map planes) x)`.
-/
theorem planes_read_sq_le (w : List (Fin 3)) (g x : Space) :
    ⟪g, wordMap (w.map planes) x - x⟫_ℝ ^ 2 ≤
      66564 * ‖g - planeMeet w.toFinset g‖ ^ 2 * (2 * loss (w.map planes) x) := by
  have h := finite_read_sq_le planes_regular w g x
  rwa [planes_constant] at h

end Planes

end Max.RemeshingProjectionFiniteGainControls

/-- info: 'Max.RemeshingProjectionFiniteGainControls.twoLines_regular_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGainControls.twoLines_regular_iff

/-- info: 'Max.RemeshingProjectionFiniteGainControls.twoLines_dist_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGainControls.twoLines_dist_fails

/-- info: 'Max.RemeshingProjectionFiniteGainControls.shrink_dist_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGainControls.shrink_dist_fails

/-- info: 'Max.RemeshingProjectionFiniteGainControls.id_read_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGainControls.id_read_fails

/-- info: 'Max.RemeshingProjectionFiniteGainControls.planes_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionFiniteGainControls.planes_read_sq_le
