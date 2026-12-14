import Max.Remeshing.SimplexBernstein

/-!
# Controls and a realistic acceptance for simplex Bernstein certificates

`steep`, `1 - 3x^2`, shows that `le_eval_of_bernstein` needs its hypothesis `Fits d P`: in degree
`1` its table has only entries `1` (`steep_bernstein_one`), while `steep` is `-2` at `(1, 0)`
(`steep_eval`). `Fits 1 steep` fails and `certify 1 steep 0` is `false`. With the forms of `x` and
`z` over `e = 2`, `bernsteinAffine` returns the same table (`steep_bernsteinAffine_one`) while the
substituted polynomial is `-2` at `(1, 0)` (`steep_affine_eval`), and `certifyAffine` with the bound
`0` is `false`.

`cubeSum`, `1 - 3x + 3x^2 = x^3 + (1 - x)^3`, is at least `1/4` on the real line, and
`hypotenuse`, `1 - x - z + x^2 - xz + z^2`, is at least `1/4` on the closed triangle. For each,
the table `bernstein 2` has the entry `-1/2`, the least entry of `bernstein d` is `0` for
`d = 3` and `d = 4` and `1/10` for `d = 5`, and `certify 5` accepts the bound `1/10`.

`edgeZero`, `z ((2x - 1)^2 + z)`, is nonnegative on the closed triangle and vanishes on the edge
`z = 0` (`edgeZero_eval`). `certify d edgeZero 0` is `false` for every `d` (`edgeZero_certify`), and
`bernstein d edgeZero` has a negative entry for every `d ≥ 3` (`edgeZero_bernstein`). By
`certify_false_of_zero`, `certify d P m` is `false` for every `d` and every `m > 0` when `P`
vanishes at a point of the closed triangle.

The remaining data are three polynomials in parameters `(s, t)`, transcribed with exact
rational coefficients. In doubled coordinates `Y ∈ [0, 1]`, `w ∈ [-1, 1]` on the lower half of the
diamond, let `F = [(1, 0), (0, 1), (-Y, w Y)]`, `M(a) = ∫_a^1 ∫_0^1 Y Fᵀ F dY dw`,
`N_a = [[1, 0], [-a, 0], [0, 1]]`, and for `s ≤ t` let
`G(s, t) = N_sᵀ (M(t) - M(s) M(-1)⁻¹ M(t)) N_t`, with `G_a = G(a, a)`. Put
`u_a = (-41/60 + a^2/8, -1)` and `v_a = R(G_a u_a)` with `R(p, q) = (-q, p)`. Then `cross22` is
`v_sᵀ G(s, t) v_t`, of degree `20`, `cross12Undivided` is `u_sᵀ G(s, t) v_t`, of degree `14`,
and `cross12` is its exact quotient by `t - s`, of degree `13`. Lean checks only statements
about the literal data, not this construction.

`cross22_pos` shows that `cross22` is at least `10444733/77309411328` at every point of
`0 ≤ s ≤ t ≤ 1/4`. By `cross22_least` the bound is the least entry of
`bernsteinAffine 20 4 (0, 1, 0) (0, 1, 1) cross22`, and by `cross22_attained` it is the value at
`(0, 1/4)`. `cross12_pos` shows that `cross12` is at least `15837919/274877906944` at every point
of the same triangle; the bound is the least entry of the corresponding table in degree `13`
(`cross12_least`) and the value at `(1/4, 1/4)` (`cross12_attained`). `cross12Undivided_eq` shows
that `cross12Undivided` equals `(t - s)` times `cross12` at every real point, and
`cross12Undivided_ge` that `cross12Undivided` is at least `15837919/274877906944 * (t - s)` on the
same triangle. `certifyAffine 14 4 (0, 1, 0) (0, 1, 1) cross12Undivided 0` is `true`
(`cross12Undivided_certify_zero`), and since `cross12Undivided` vanishes at `s = t`,
`certifyAffine d 4 (0, 1, 0) (0, 1, 1) cross12Undivided m` is `false` for every `d` and every
`m > 0` (`cross12Undivided_not_positive`).
-/

namespace Max.SimplexBernsteinControls

open Max.SimplexBernstein

set_option autoImplicit false

/-- The least entry of a table. For `bernstein d P` it is a lower bound for `P` on the closed
triangle only under `Fits d P` (`le_eval_of_bernstein`); `steep_bernstein_one` shows the failure
without it. -/
def least (T : List (List ℚ)) : Option ℚ := T.flatten.min?

theorem le_of_least {T : List (List ℚ)} {m : ℚ} (h : least T = some m) :
    ∀ r ∈ T, ∀ b ∈ r, m ≤ b :=
  fun r hr b hb => (List.le_min?_iff h).1 le_rfl b (List.mem_flatten.2 ⟨r, hr, hb⟩)

/-- `certify d P m` is `false` for every `d` when `0 < m` and `P` vanishes at a point of the closed
triangle. -/
theorem certify_false_of_zero {d : ℕ} {P : List (List ℚ)} {m : ℚ} (hm : 0 < m) {x z : ℝ}
    (tri : InTriangle x z) (zero : eval P x z = 0) : certify d P m = false := by
  by_contra h
  have := le_eval_of_certify (Bool.eq_true_of_not_eq_false h) tri
  rw [zero] at this
  have : (0 : ℝ) < m := by exact_mod_cast hm
  linarith

/-! ## The degree hypothesis -/

/-- `1 - 3x^2`. -/
def steep : List (List ℚ) := [[1], [0], [-3]]

theorem steep_bernstein_one : bernstein 1 steep = [[1, 1], [1]] := by decide +kernel

theorem steep_eval : eval steep 1 0 = -2 := by
  norm_num [eval, evalWith, rowEval, steep]

theorem steep_not_fits : ¬ Fits 1 steep := by decide

theorem steep_certify_one : certify 1 steep 0 = false := by decide +kernel

/-- The same failure for `bernsteinAffine`, with the forms of `x` and `z` over `e = 2`. -/
theorem steep_bernsteinAffine_one :
    bernsteinAffine 1 2 (0, 2, 0) (0, 0, 2) steep = [[1, 1], [1]] := by decide +kernel

theorem steep_affine_eval : eval steep (affine (0, 2, 0) 2 1 0) (affine (0, 0, 2) 2 1 0) = -2 := by
  norm_num [affine, eval, evalWith, rowEval, steep]

theorem steep_certifyAffine_one : certifyAffine 1 2 (0, 2, 0) (0, 0, 2) steep 0 = false := by
  decide +kernel

/-! ## Positive polynomials with a negative coefficient in their own degree -/

/-- `1 - 3x + 3x^2`, also `x^3 + (1 - x)^3`. -/
def cubeSum : List ℚ := [1, -3, 3]

theorem cubeSum_ge (x : ℝ) : 1 / 4 ≤ rowEval (Rat.castHom ℝ) cubeSum x := by
  simp only [cubeSum, rowEval, map_one, map_neg, map_ofNat, mul_zero, add_zero]
  nlinarith [sq_nonneg (x - 1 / 2)]

theorem cubeSum_bernstein_two :
    bernstein 2 (ofUnivariate cubeSum) = [[1, 1, 1], [-1 / 2, -1 / 2], [1]] := by decide +kernel

/-- `1 - x - z + x^2 - xz + z^2`. -/
def hypotenuse : List (List ℚ) := [[1, -1, 1], [-1, -1], [1]]

theorem hypotenuse_ge {x z : ℝ} (tri : InTriangle x z) : 1 / 4 ≤ eval hypotenuse x z := by
  obtain ⟨hx, hz, hxz⟩ := tri
  simp only [hypotenuse, eval, evalWith, rowEval, map_one, map_neg, mul_zero, add_zero]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x - z)
    (by linarith : (0 : ℝ) ≤ 3 - x - z), sq_nonneg (x - z)]

theorem hypotenuse_bernstein_two :
    bernstein 2 hypotenuse = [[1, 1 / 2, 1], [1 / 2, -1 / 2], [1]] := by decide +kernel

/-! ## Degree elevation -/

theorem cubeSum_least_three : least (bernstein 3 (ofUnivariate cubeSum)) = some 0 := by
  decide +kernel

theorem cubeSum_least_four : least (bernstein 4 (ofUnivariate cubeSum)) = some 0 := by
  decide +kernel

theorem cubeSum_least_five : least (bernstein 5 (ofUnivariate cubeSum)) = some (1 / 10) := by
  decide +kernel

theorem hypotenuse_least_three : least (bernstein 3 hypotenuse) = some 0 := by decide +kernel

theorem hypotenuse_least_four : least (bernstein 4 hypotenuse) = some 0 := by decide +kernel

theorem hypotenuse_least_five : least (bernstein 5 hypotenuse) = some (1 / 10) := by
  decide +kernel

theorem cubeSum_certify_five : certify 5 (ofUnivariate cubeSum) (1 / 10) = true := by
  decide +kernel

theorem hypotenuse_certify_five : certify 5 hypotenuse (1 / 10) = true := by decide +kernel

/-! ## A zero on an edge -/

/-- `z ((2x - 1)^2 + z)`. -/
def edgeZero : List (List ℚ) := [[0, 1, 1], [0, -4], [0, 4]]

theorem edgeZero_eval (x z : ℝ) : eval edgeZero x z = z * ((2 * x - 1) ^ 2 + z) := by
  simp only [edgeZero, eval, evalWith, rowEval, map_zero, map_one, map_neg, map_ofNat]
  ring

theorem edgeZero_nonneg {x z : ℝ} (tri : InTriangle x z) : 0 ≤ eval edgeZero x z := by
  rw [edgeZero_eval]
  have := tri.2.1
  positivity

private theorem edgeZero_clear : clearWith 1 edgeZero = [[0, 1, 1], [0, -4], [0, 4]] := by
  decide +kernel

private theorem edgeZero_denLcm : denLcm edgeZero = 1 := by decide +kernel

private theorem edgeZero_not_entryBound (d : ℕ) :
    ¬ EntryBound d (homogenize d (clearWith 1 edgeZero)) 1 0 := by
  intro bound
  rw [edgeZero_clear] at bound
  set F : List (List ℤ) := homogenize d [[0, 1, 1], [0, -4], [0, 4]]
  have nonneg : ∀ i j, 0 ≤ entry F i j := fun i j => by simpa using bound i j
  have corner : entry F 0 1 = 1 := by
    simp [F, homogenize_cons, homogenizeRow_cons, entry_add, entry_smul, entry_simplexPow]
  set ε : ℝ := (1 / 4) ^ (d + 1)
  have εpos : 0 < ε := by positivity
  have εle : ε ≤ 1 / 4 :=
    calc ε = (1 / 4) ^ (d + 1) := rfl
      _ ≤ (1 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := pow_one _
  have value :
      evalWith (Int.castRingHom ℝ) [[0, 1, 1], [0, -4], [0, 4]] (1 / 2) ε = ε * ε := by
    simp only [evalWith, rowEval, eq_intCast]
    push_cast
    ring
  have term := entry_mul_le_form d F 0 1 (x := 1 / 2) (z := ε) (y := 1 / 2 - ε) (by norm_num)
    εpos.le (by linarith) nonneg
  rw [form_homogenize _ _ _ (by ring), corner, value, Nat.sub_zero] at term
  simp only [Int.cast_one, pow_zero, pow_one, one_mul, mul_one] at term
  have key : (1 / 2 - ε) ^ (d - 1) ≤ ε := by
    have : ε * (1 / 2 - ε) ^ (d - 1) ≤ ε * ε := by nlinarith
    exact le_of_mul_le_mul_left this εpos
  have lower : (1 / 4 : ℝ) ^ (d - 1) ≤ (1 / 2 - ε) ^ (d - 1) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have strict : (1 / 4 : ℝ) ^ (d + 1) < (1 / 4) ^ (d - 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- `certify d edgeZero 0` is `false` for every `d`. -/
theorem edgeZero_certify (d : ℕ) : certify d edgeZero 0 = false := by
  by_contra h
  have bound := entryBound_of_certifyInt (Bool.eq_true_of_not_eq_false h)
  rw [edgeZero_denLcm] at bound
  exact edgeZero_not_entryBound d (by exact_mod_cast bound)

/-- For every `d ≥ 3`, `bernstein d edgeZero` has a negative entry. -/
theorem edgeZero_bernstein (d : ℕ) (hd : 3 ≤ d) :
    ∃ r ∈ bernstein d edgeZero, ∃ b ∈ r, b < 0 := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have vanish : Vanishes d (homogenize d (clearWith (denLcm edgeZero) edgeZero)) := by
    apply vanishes_homogenize
    rw [edgeZero_denLcm, edgeZero_clear]
    exact vanishes_mono (vanishes_of_fits 3 _ (by decide)) hd
  have bound := entryBound_of_bernsteinInt vanish (by rw [edgeZero_denLcm]; norm_num) h
  rw [edgeZero_denLcm] at bound
  exact edgeZero_not_entryBound d (by exact_mod_cast bound)

theorem edgeZero_not_positive (d : ℕ) {m : ℚ} (hm : 0 < m) : certify d edgeZero m = false :=
  certify_false_of_zero hm (x := 0) (z := 0) ⟨le_rfl, le_rfl, by norm_num⟩ (by
    rw [edgeZero_eval]; ring)

/-! ## A realistic acceptance -/

/-- `v_sᵀ G(s, t) v_t`. -/
def cross22 : List (List ℚ) :=
  [[401 / 2073600, -89 / 460800, -449 / 2073600, 221 / 1036800, 101 / 1382400, -221 / 3317760,
    -227 / 3317760, 529 / 8294400, 161 / 8294400, -19 / 1105920, -1 / 1105920],
   [89 / 460800, -611 / 5529600, -1607 / 4147200, 9581 / 33177600, 2639 / 16588800,
    -739 / 3686400, -1 / 115200, 2431 / 33177600, 17 / 614400, -113 / 2211840, 1 / 61440],
   [-449 / 2073600, 1607 / 4147200, -539 / 6635520, -4589 / 33177600, 1451 / 13271040,
    -3589 / 22118400, 2551 / 16588800, -733 / 16588800, 379 / 66355200, -7 / 163840, 1 / 34560],
   [-221 / 1036800, 9581 / 33177600, 4589 / 33177600, -1183 / 4423680, 91 / 4423680,
    533 / 22118400, 3107 / 66355200, -3211 / 66355200, 299 / 66355200, 13 / 4423680, 13 / 4423680],
   [101 / 1382400, -2639 / 16588800, 1451 / 13271040, -91 / 4423680, -7663 / 132710400,
    17327 / 132710400, -293 / 2764800, 7 / 414720, 341 / 132710400, 19 / 589824, -47 / 2211840],
   [221 / 3317760, -739 / 3686400, 3589 / 22118400, 533 / 22118400, -17327 / 132710400,
    9371 / 66355200, -7979 / 132710400, -203 / 66355200, -2653 / 132710400, 169 / 4423680,
    -161 / 8847360],
   [-227 / 3317760, 1 / 115200, 2551 / 16588800, -3107 / 66355200, -293 / 2764800,
    7979 / 132710400, 6527 / 132710400, -1333 / 33177600, -1843 / 66355200, 161 / 8847360,
    -7 / 8847360],
   [-529 / 8294400, 2431 / 33177600, 733 / 16588800, -3211 / 66355200, -7 / 414720,
    -203 / 66355200, 1333 / 33177600, -1433 / 66355200, -43 / 5529600, -1 / 4423680, 1 / 245760],
   [161 / 8294400, -17 / 614400, 379 / 66355200, -299 / 66355200, 341 / 132710400,
    2653 / 132710400, -1843 / 66355200, 43 / 5529600, 581 / 132710400, 13 / 2949120, -19 / 4423680],
   [19 / 1105920, -113 / 2211840, 7 / 163840, 13 / 4423680, -19 / 589824, 169 / 4423680,
    -161 / 8847360, -1 / 4423680, -13 / 2949120, 1 / 98304, -1 / 196608],
   [-1 / 1105920, -1 / 61440, 1 / 34560, -13 / 4423680, -47 / 2211840, 161 / 8847360,
    -7 / 8847360, -1 / 245760, -19 / 4423680, 1 / 196608, -1 / 589824]]

theorem cross22_fits : Fits 20 cross22 := by decide +kernel

theorem cross22_least :
    least (bernsteinAffine 20 4 (0, 1, 0) (0, 1, 1) cross22) = some (10444733 / 77309411328) := by
  decide +kernel

theorem cross22_pos {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    10444733 / 77309411328 ≤ eval cross22 s t := by
  have := le_eval_param_of_bernstein cross22_fits (le_of_least cross22_least) hs hst ht
  push_cast at this
  exact this

theorem cross22_attained : eval cross22 0 (1 / 4) = 10444733 / 77309411328 := by
  have h : evalRat cross22 0 (1 / 4) = 10444733 / 77309411328 := by decide +kernel
  have := eval_ratCast cross22 0 (1 / 4)
  rw [h] at this
  push_cast at this
  exact this

/-- `u_sᵀ G(s, t) v_t / (t - s)`. -/
def cross12 : List (List ℚ) :=
  [[1 / 17280, 571 / 691200, -377 / 230400, 581 / 1382400, 1559 / 1382400, -77 / 57600,
    77 / 345600, 17 / 55296, 7 / 30720, -1 / 4608],
   [-43 / 57600, 389 / 172800, -83 / 43200, -299 / 691200, 97 / 51200, -2171 / 1382400,
    137 / 691200, 17 / 86400, 53 / 92160, -41 / 92160],
   [-139 / 172800, 271 / 276480, 221 / 1382400, -197 / 307200, 307 / 552960, -263 / 1382400,
    -47 / 691200, 73 / 921600, 29 / 184320, -7 / 30720],
   [-1 / 23040, -19 / 23040, 31 / 30720, 13 / 30720, -149 / 184320, 17 / 61440, 1 / 5120,
    1 / 23040, -13 / 36864, 1 / 12288],
   [-1 / 23040, -7 / 18432, 13 / 23040, 13 / 61440, -11 / 18432, 43 / 184320, 11 / 46080,
    -3 / 20480, -1 / 6144, 1 / 12288]]

/-- `u_sᵀ G(s, t) v_t`. -/
def cross12Undivided : List (List ℚ) :=
  [[0, 1 / 17280, 571 / 691200, -377 / 230400, 581 / 1382400, 1559 / 1382400, -77 / 57600,
    77 / 345600, 17 / 55296, 7 / 30720, -1 / 4608],
   [-1 / 17280, -1087 / 691200, 2687 / 691200, -1079 / 460800, -719 / 460800, 1489 / 460800,
    -2479 / 1382400, -151 / 1382400, -43 / 1382400, 73 / 92160, -41 / 92160],
   [43 / 57600, -11 / 3600, 1337 / 460800, 91 / 153600, -779 / 307200, 653 / 307200,
    -179 / 460800, -61 / 230400, -457 / 921600, 37 / 61440, -7 / 30720],
   [139 / 172800, -283 / 276480, -1361 / 1382400, 169 / 102400, -73 / 552960, -1709 / 2764800,
    953 / 2764800, 107 / 921600, -7 / 61440, -23 / 184320, 1 / 12288],
   [1 / 23040, 1 / 1280, -1 / 720, 13 / 92160, 47 / 46080, -161 / 184320, 7 / 184320, 1 / 5120,
    19 / 92160, -1 / 4096, 1 / 12288],
   [1 / 23040, 7 / 18432, -13 / 23040, -13 / 61440, 11 / 18432, -43 / 184320, -11 / 46080,
    3 / 20480, 1 / 6144, -1 / 12288]]

theorem cross12_certified :
    certifyAffine 13 4 (0, 1, 0) (0, 1, 1) cross12 (15837919 / 274877906944) = true := by
  decide +kernel

theorem cross12_least :
    least (bernsteinAffine 13 4 (0, 1, 0) (0, 1, 1) cross12) = some (15837919 / 274877906944) := by
  decide +kernel

theorem cross12_pos {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    15837919 / 274877906944 ≤ eval cross12 s t := by
  have := le_eval_param cross12_certified hs hst ht
  push_cast at this
  exact this

theorem cross12_attained : eval cross12 (1 / 4) (1 / 4) = 15837919 / 274877906944 := by
  have h : evalRat cross12 (1 / 4) (1 / 4) = 15837919 / 274877906944 := by decide +kernel
  have := eval_ratCast cross12 (1 / 4) (1 / 4)
  rw [h] at this
  push_cast at this
  exact this

theorem cross12Undivided_eq (s t : ℝ) :
    eval cross12Undivided s t = (t - s) * eval cross12 s t := by
  have h : zeroTable (add (mulAffine (0, -1, 1) cross12) (smul (-1) cross12Undivided)) = true := by
    decide +kernel
  rw [← eval_eq_of_zeroTable h, eval_mulAffine]
  push_cast
  ring

theorem cross12Undivided_ge {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    15837919 / 274877906944 * (t - s) ≤ eval cross12Undivided s t := by
  rw [cross12Undivided_eq]
  have := cross12_pos hs hst ht
  nlinarith

theorem cross12Undivided_certify_zero :
    certifyAffine 14 4 (0, 1, 0) (0, 1, 1) cross12Undivided 0 = true := by
  decide +kernel

theorem cross12Undivided_not_positive (d : ℕ) {m : ℚ} (hm : 0 < m) :
    certifyAffine d 4 (0, 1, 0) (0, 1, 1) cross12Undivided m = false := by
  by_contra h
  have := le_eval_param (Bool.eq_true_of_not_eq_false h) (s := 0) (t := 0) le_rfl le_rfl
    (by norm_num)
  rw [cross12Undivided_eq] at this
  have : (0 : ℝ) < m := by exact_mod_cast hm
  linarith

end Max.SimplexBernsteinControls

/-- info: 'Max.SimplexBernsteinControls.hypotenuse_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.hypotenuse_ge

/-- info: 'Max.SimplexBernsteinControls.cubeSum_least_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.cubeSum_least_five

/-- info: 'Max.SimplexBernsteinControls.hypotenuse_least_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.hypotenuse_least_five

/-- info: 'Max.SimplexBernsteinControls.edgeZero_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.edgeZero_certify

/-- info: 'Max.SimplexBernsteinControls.edgeZero_bernstein' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.edgeZero_bernstein

/-- info: 'Max.SimplexBernsteinControls.cross22_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.cross22_pos

/-- info: 'Max.SimplexBernsteinControls.cross22_least' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.cross22_least

/-- info: 'Max.SimplexBernsteinControls.cross22_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.cross22_attained

/-- info: 'Max.SimplexBernsteinControls.cross12_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.cross12_pos

/-- info: 'Max.SimplexBernsteinControls.cross12Undivided_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.cross12Undivided_ge

/-- info: 'Max.SimplexBernsteinControls.cross12Undivided_not_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinControls.cross12Undivided_not_positive
