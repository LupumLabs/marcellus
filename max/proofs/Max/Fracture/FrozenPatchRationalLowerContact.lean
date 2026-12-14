import Max.Fracture.FrozenPatchRationalHeatWitness

/-! # Separation from the lower heat contact at bounded denominators

A drive outside the two-point contact set contributes a positive amount to
the physical quartic slack. Its size depends quadratically on the drive
denominator cap and linearly on the positive weight denominator cap.
With exactly three rows, the capture excludes simultaneous contact at both
drives and gives a quadratic gap from the drive cap alone. Four fixed rational
drives can approach the lower heat as their weights vary.
-/

namespace Max.FrozenPatchRationalLowerContact

open Max.FrozenPatchRationalHeatWitness Max.FrozenPatchUnknownSupport
open scoped BigOperators
set_option autoImplicit false

/-- Distinct reduced rationals are separated by the reciprocal product of
their denominators. A larger cap may replace the first denominator. -/
private theorem grid_separation {x : ℚ} {D : ℕ} (cap : x.den ≤ D) (r : ℚ) (hne : x ≠ r) :
    1 / ((r.den : ℚ) * D) ≤ |x - r| := by
  have hx : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hr : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hD : (x.den : ℚ) ≤ D := by exact_mod_cast cap
  let z := x.num * (r.den : ℤ) - r.num * (x.den : ℤ)
  have scaled : (x - r) * ((r.den : ℚ) * x.den) = (z : ℚ) := by
    dsimp [z]
    push_cast
    rw [(div_eq_iff hx.ne').mp x.num_div_den, (div_eq_iff hr.ne').mp r.num_div_den]
    ring
  have hz : z ≠ 0 := by
    intro zero
    rw [zero, Int.cast_zero] at scaled
    exact (mul_ne_zero (sub_ne_zero.mpr hne) (mul_pos hr hx).ne') scaled
  have one : (1 : ℤ) ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr hz)
  calc
    _ ≤ 1 / ((r.den : ℚ) * x.den) :=
      one_div_le_one_div_of_le (mul_pos hr hx) (mul_le_mul_of_nonneg_left hD hr.le)
    _ ≤ _ := by
      apply (div_le_iff₀ (mul_pos hr hx)).mpr
      have h := congrArg abs scaled
      rw [abs_mul, abs_of_pos (mul_pos hr hx), ← Int.cast_abs] at h
      rw [h]
      exact_mod_cast one

/-- A noncontact row has a quadratic drive-denominator gap. Splitting at
`1/2` separates the two roots of the lower slack. -/
private theorem drive_slack {x : ℚ} {D : ℕ} (cap : x.den ≤ D) (bounds : x ∈ Set.Icc (-1 : ℚ) 1)
    (left : x ≠ 11 / 24) (right : x ≠ 1) :
    29 / (27648 * (D : ℝ) ^ 2) ≤ lowerSlack.eval (x : ℝ) := by
  have hD : 1 ≤ D := x.den_pos.trans_le cap
  have hD' : (1 : ℚ) ≤ D := by exact_mod_cast hD
  have Dpos : 0 < (D : ℚ) := lt_of_lt_of_le (by norm_num) hD'
  have bound : 29 / (27648 * (D : ℚ) ^ 2) ≤
      1 / 2 * (1 - x) * (x - 11 / 24) ^ 2 * (x + 23 / 12) := by
    by_cases branch : x ≤ 1 / 2
    · have sep : 1 / (24 * (D : ℚ)) ≤ |x - 11 / 24| := by
        have h := grid_separation cap (11 / 24) left
        rwa [show ((11 / 24 : ℚ).den : ℚ) = 24 by decide +kernel] at h
      have square : (1 / (24 * (D : ℚ))) ^ 2 ≤ (x - 11 / 24) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) sep 2
      have other : 29 / 24 ≤ (1 - x) * (x + 23 / 12) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr branch)
          (show 0 ≤ x + 17 / 12 by linarith only [bounds.1])]
      calc
        _ = (1 / 2) * ((1 / (24 * (D : ℚ))) ^ 2 * (29 / 24)) := by ring
        _ ≤ (1 / 2) * ((x - 11 / 24) ^ 2 * ((1 - x) * (x + 23 / 12))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul square other (by norm_num) (sq_nonneg _)) (by norm_num)
        _ = _ := by ring
    · have endgap : 1 / (D : ℚ) ≤ 1 - x := by
        have sep := grid_separation cap 1 right
        change 1 / (1 * (D : ℚ)) ≤ |x - 1| at sep
        rw [one_mul, abs_of_nonpos (sub_nonpos.mpr bounds.2)] at sep
        linarith only [sep]
      have endgap' : 1 / (D : ℚ) ^ 2 ≤ 1 - x :=
        (one_div_le_one_div_of_le Dpos (by nlinarith only [mul_le_mul_of_nonneg_left hD' Dpos.le])).trans endgap
      have square : (1 / 24 : ℚ) ^ 2 ≤ (x - 11 / 24) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [lt_of_not_ge branch]) 2
      have other : 29 / 24 ≤ x + 23 / 12 := by linarith only [lt_of_not_ge branch]
      calc
        _ = ((1 / 2) * (1 / (D : ℚ) ^ 2)) * (1 / 24) ^ 2 * (29 / 24) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left endgap' (by norm_num))
          square (sq_nonneg _) (by nlinarith only [bounds.2])) other (by norm_num)
          (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr bounds.2)) (sq_nonneg _))
  simp only [lowerSlack, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_add]
  have casted := (Rat.cast_le (K := ℝ)).mpr bound
  push_cast at casted
  exact casted

private theorem noncontact {n : ℕ} {atoms : Fin n → Atom} {target : ℚ}
    (fit : Fits atoms target) (count : 2 < n) :
    ∃ i, (atoms i).drive ≠ 11 / 24 ∧ (atoms i).drive ≠ 1 := by
  by_contra h
  have all (i) : drives atoms i = 11 / 24 ∨ drives atoms i = 1 := by
    by_cases left : (atoms i).drive = 11 / 24
    · left
      simp [drives, left]
    · right
      have eq : (atoms i).drive = 1 := by
        by_contra right
        exact h ⟨i, left, right⟩
      simp [drives, eq]
  have equality := (heat_eq_lower_iff (capture_of_fits fit) (bounds_of_fits fit)
    (positive_of_fits fit)).mpr all
  rw [heat_of_fits fit] at equality
  exact (strict_bounds fit count).1.ne equality.symm

private theorem lower_gap_of_weight_floor {n D : ℕ} {atoms : Fin n → Atom} {target w : ℚ}
    (fit : Fits atoms target) (count : 2 < n) (drivesCap : ∀ i, (atoms i).drive.den ≤ D)
    (weightFloor : ∀ i, w ≤ (atoms i).weight) :
    w * (29 / (27648 * (D : ℚ) ^ 2)) ≤ target - 20939 / 9216 := by
  obtain ⟨i, left, right⟩ := noncontact fit count
  have wtr : (w : ℝ) ≤ weights atoms i := (Rat.cast_le (K := ℝ)).mpr (weightFloor i)
  have sl := drive_slack (drivesCap i) ⟨(fit.2.1 i).1, (fit.2.1 i).2.1⟩ left right
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  change _ ≤ (target : ℝ) - lowerHeat
  rw [← heat_of_fits fit, heat_sub_lower (capture_of_fits fit),
    FrozenPatchMomentCertificates.weightedEval_apply]
  calc
    _ ≤ weights atoms i * lowerSlack.eval (drives atoms i) :=
      mul_le_mul wtr sl (by positivity) (positive_of_fits fit i).le
    _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (positive_of_fits fit j).le
      (lowerSlack_nonneg (bounds_of_fits fit j))) (Finset.mem_univ i)

/-- A uniform lower-contact exclusion band for every number of rows above two.
Both caps bound reduced denominators, and the conclusion is an exact rational inequality. -/
theorem lower_gap_of_denominators {n D W : ℕ} {atoms : Fin n → Atom} {target : ℚ}
    (fit : Fits atoms target) (count : 2 < n) (drivesCap : ∀ i, (atoms i).drive.den ≤ D)
    (weightsCap : ∀ i, (atoms i).weight.den ≤ W) :
    29 / (27648 * (W : ℚ) * (D : ℚ) ^ 2) ≤ target - 20939 / 9216 := by
  calc
    _ = (1 / (W : ℚ)) * (29 / (27648 * (D : ℚ) ^ 2)) := by ring
    _ ≤ _ := lower_gap_of_weight_floor fit count drivesCap (fun i => by
      have wt := grid_separation (weightsCap i) 0 (fit.2.1 i).2.2.ne'
      change 1 / (1 * (W : ℚ)) ≤ |(atoms i).weight - 0| at wt
      simpa only [one_mul, sub_zero, abs_of_pos (fit.2.1 i).2.2] using wt)

private theorem isolated_weight_floor {a b c w : ℚ} {D : ℕ} (ha : a ∈ Set.Icc (-1 : ℚ) 1)
    (hb : b ∈ Set.Icc (-1 : ℚ) 1) (hc : c ∈ Set.Icc (-1 : ℚ) 1)
    (hab : a ≠ b) (hac : a ≠ c) (hw : 0 < w) (bd : b.den ≤ D) (cd : c.den ≤ D)
    (isolated : w * ((a - b) * (a - c)) = 29 / 8 - 5 * (b + c) + 8 * b * c) :
    1 / (32 * (D : ℚ) ^ 2) ≤ w := by
  let z : ℤ := 29 * b.den * c.den - 40 * (b.num * c.den + c.num * b.den) + 64 * b.num * c.num
  have bpos : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  have cpos : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have bcap : (b.den : ℚ) ≤ D := by exact_mod_cast bd
  have ccap : (c.den : ℚ) ≤ D := by exact_mod_cast cd
  have Dpos := bpos.trans_le bcap
  have scaled : (8 * (b.den : ℚ) * c.den) * (w * ((a - b) * (a - c))) = (z : ℚ) := by
    rw [isolated]
    dsimp [z]
    push_cast
    rw [(div_eq_iff bpos.ne').mp b.num_div_den, (div_eq_iff cpos.ne').mp c.num_div_den]
    ring
  have nz : z ≠ 0 := by
    intro zero
    rw [zero, Int.cast_zero] at scaled
    exact (mul_ne_zero (by positivity) (mul_ne_zero hw.ne'
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)))) scaled
  have unit : (1 : ℤ) ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr nz)
  have ab : |a - b| ≤ 2 := abs_le.mpr ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩
  have ac : |a - c| ≤ 2 := abs_le.mpr ⟨by linarith only [ha.1, hc.2], by linarith only [ha.2, hc.1]⟩
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast unit
    _ = (8 * (b.den : ℚ) * c.den) * w * |a - b| * |a - c| := by
      rw [← scaled]
      simp only [abs_mul, abs_of_pos bpos, abs_of_pos cpos, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℚ) < 8)]
      ring
    _ ≤ (8 * (D : ℚ) * D) * w * 2 * 2 := by gcongr
    _ = _ := by ring

private theorem isolate_three {atoms : Fin 3 → Atom} {target : ℚ} (fit : Fits atoms target)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (atoms i).weight * (((atoms i).drive - (atoms j).drive) * ((atoms i).drive - (atoms k).drive)) =
      29 / 8 - 5 * ((atoms j).drive + (atoms k).drive) + 8 * (atoms j).drive * (atoms k).drive := by
  let x (l : Fin 3) := (atoms l).drive
  let g (l : Fin 3) := (atoms l).weight
  have vanish (l : Fin 3) (hl : l ≠ i) : g l * ((x l - x j) * (x l - x k)) = 0 := by
    have cover : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l = j ∨ l = k := by decide
    rcases cover i j k l ij ik jk hl with eq | eq
    · simp [show l = j from eq]
    · simp [show l = k from eq]
  calc
    _ = ∑ l, g l * ((x l - x j) * (x l - x k)) :=
      (Fintype.sum_eq_single i vanish).symm
    _ = moment atoms 2 - (x j + x k) * moment atoms 1 + x j * x k * moment atoms 0 := by
      simp only [FrozenPatchReachableSummary.moment, pow_zero, pow_one, mul_one,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      dsimp [x, g]
      ring
    _ = _ := by rw [fit.2.2.1, fit.2.2.2.1, fit.2.2.2.2.1]; ring

/-- With exactly three rows, the quadratic vanishing at the other two nodes
isolates each positive weight. Clearing their drive denominators bounds that
weight from below without any restriction on its own encoding. -/
theorem three_row_weight_floor {D : ℕ} {atoms : Fin 3 → Atom} {target : ℚ}
    (fit : Fits atoms target) (cap : ∀ i, (atoms i).drive.den ≤ D) (i : Fin 3) :
    1 / (32 * (D : ℚ) ^ 2) ≤ (atoms i).weight := by
  let j := i + 1
  let k := i + 2
  have ij : i ≠ j := (by decide : ∀ l : Fin 3, l ≠ l + 1) i
  have ik : i ≠ k := (by decide : ∀ l : Fin 3, l ≠ l + 2) i
  have jk : j ≠ k := (by decide : ∀ l : Fin 3, l + 1 ≠ l + 2) i
  have support (l) : (atoms l).drive ∈ Set.Icc (-1 : ℚ) 1 := ⟨(fit.2.1 l).1, (fit.2.1 l).2.1⟩
  exact isolated_weight_floor (support i) (support j) (support k) (fit.1.injective.ne ij)
    (fit.1.injective.ne ik) (fit.2.1 i).2.2 (cap j) (cap k) (isolate_three fit i j k ij ik jk)

/-- With three positive rows the two contact drives cannot both occur.
Their vanishing quadratic has captured average zero. -/
theorem three_misses_contact {atoms : Fin 3 → Atom} {target : ℚ} (fit : Fits atoms target) :
    (∀ j, (atoms j).drive ≠ 11 / 24) ∨ (∀ k, (atoms k).drive ≠ 1) := by
  by_contra! both
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := both
  obtain ⟨i, ha, hb⟩ := noncontact fit (by decide)
  have ij : i ≠ j := fun eq => ha (eq ▸ hj)
  have ik : i ≠ k := fun eq => hb (eq ▸ hk)
  have jk : j ≠ k := by
    intro eq
    rw [eq, hk] at hj
    norm_num at hj
  have isolated := isolate_three fit i j k ij ik jk
  rw [hj, hk] at isolated
  exact (mul_ne_zero (fit.2.1 i).2.2.ne' (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)))
    (isolated.trans (by norm_num))

/-- At least one contact is absent for three rows. An affine function that
vanishes at the remaining contact supplies a uniform mass bound on the
noncontact rows, improving the lower heat gap to order `D⁻²`. -/
theorem lower_gap_three_quadratic {D : ℕ} {atoms : Fin 3 → Atom} {target : ℚ}
    (fit : Fits atoms target) (cap : ∀ i, (atoms i).drive.den ≤ D) :
    29 / (18432 * (D : ℚ) ^ 2) ≤ target - 20939 / 9216 := by
  let c := 29 / (27648 * (D : ℝ) ^ 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have mass : ∑ i, weights atoms i = 8 := by
    simpa [FrozenPatchMomentCertificates.moment] using (capture_of_fits fit).mass
  have first : ∑ i, weights atoms i * drives atoms i = 5 := by
    simpa [FrozenPatchMomentCertificates.moment] using (capture_of_fits fit).first
  have affine (u v : ℝ) (bounded : ∀ i, u + v * drives atoms i ≤ 1)
      (zero : ∀ i, (atoms i).drive = 11 / 24 ∨ (atoms i).drive = 1 → u + v * drives atoms i = 0) :
      c * (8 * u + 5 * v) ≤ (target : ℝ) - lowerHeat := by
    have row (i : Fin 3) : c * (u + v * drives atoms i) ≤ lowerSlack.eval (drives atoms i) := by
      by_cases contact : (atoms i).drive = 11 / 24 ∨ (atoms i).drive = 1
      · rw [zero i contact, mul_zero]
        exact lowerSlack_nonneg (bounds_of_fits fit i)
      · have lower := drive_slack (cap i) ⟨(fit.2.1 i).1, (fit.2.1 i).2.1⟩
          (fun h => contact (.inl h)) (fun h => contact (.inr h))
        exact (mul_le_of_le_one_right hc (bounded i)).trans lower
    rw [← heat_of_fits fit, heat_sub_lower (capture_of_fits fit),
      FrozenPatchMomentCertificates.weightedEval_apply]
    calc
      _ = (c * u) * (∑ i, weights atoms i) + (c * v) * (∑ i, weights atoms i * drives atoms i) := by
        rw [mass, first]
        ring
      _ = ∑ i, weights atoms i * (c * (u + v * drives atoms i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (positive_of_fits fit i).le
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  change _ ≤ (target : ℝ) - lowerHeat
  rw [show 29 / (18432 * (D : ℝ) ^ 2) = (3 / 2) * c by dsimp [c]; ring]
  rcases three_misses_contact fit with noLeft | noRight
  · have h := affine (1 / 2) (-1 / 2) (fun i => by linarith only [(bounds_of_fits fit i).1])
      (fun i contact => by
        have eq := contact.resolve_left (noLeft i)
        norm_num [drives, eq])
    linarith only [h]
  · have h := affine (-11 / 16) (3 / 2) (fun i => by linarith only [(bounds_of_fits fit i).2])
      (fun i contact => by
        have eq := contact.resolve_right (noRight i)
        norm_num [drives, eq])
    linarith only [h, hc]

/-- All four drives stay fixed on this interval. Only the two groups of
weights change as the target approaches the lower contact. -/
theorem fixed_drives_fit {target : ℚ} (lower : 20939 / 9216 < target)
    (upper : target < 2471 / 1024) :
    ∃ atoms : Fin 4 → Atom, Fits atoms target ∧
      (fun i => (atoms i).drive) = ![3 / 8, 11 / 24, 7 / 8, 1] ∧
      ∀ i, (atoms i).drive.den ≤ 24 := by
  let t := (target - 20939 / 9216) * (2304 / 325)
  have positive : 0 < t := by dsimp [t]; linarith only [lower]
  have below : 0 < 1 - t := by dsimp [t]; linarith only [upper]
  let atoms : Fin 4 → Atom :=
    ![⟨3 / 8, 4 * t⟩, ⟨11 / 24, (72 / 13) * (1 - t)⟩,
      ⟨7 / 8, 4 * t⟩, ⟨1, (32 / 13) * (1 - t)⟩]
  have positions : (fun i => (atoms i).drive) = ![3 / 8, 11 / 24, 7 / 8, 1] := by
    funext i
    fin_cases i <;> rfl
  have expansion (k : ℕ) : moment atoms k =
      4 * t * (3 / 8) ^ k + (72 / 13) * (1 - t) * (11 / 24) ^ k +
      4 * t * (7 / 8) ^ k + (32 / 13) * (1 - t) * 1 ^ k := by
    rw [moment, FrozenPatchReachableSummary.moment, Fin.sum_univ_four]
    rfl
  refine ⟨atoms, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, positions, ?_⟩
  · rw [positions, Fin.strictMono_iff_lt_succ]
    decide +kernel
  · intro i
    fin_cases i <;> norm_num [atoms, Matrix.cons_val] <;> linarith only [positive, below]
  · rw [expansion]
    ring
  · rw [expansion]
    ring
  · rw [expansion]
    ring
  · rw [expansion]
    dsimp [t]
    ring
  · intro i
    rw [show (atoms i).drive = _ from congrFun positions i]
    exact (by decide +kernel : ∀ j : Fin 4, ((![3 / 8, 11 / 24, 7 / 8, 1] : Fin 4 → ℚ) j).den ≤ 24) i

/-- No positive exclusion band depending only on the drive cap 24 can hold
for four rows. -/
theorem arbitrarily_close_with_fixed_drive_cap {ε : ℚ} (positive : 0 < ε) :
    ∃ target : ℚ, 0 < target - 20939 / 9216 ∧ target - 20939 / 9216 < ε ∧
      ∃ atoms : Fin 4 → Atom, Fits atoms target ∧ ∀ i, (atoms i).drive.den ≤ 24 := by
  obtain ⟨target, hl, hu⟩ := exists_between
    (lt_min (by norm_num : (20939 / 9216 : ℚ) < 2471 / 1024) (lt_add_of_pos_right _ positive))
  obtain ⟨atoms, fit, _, cap⟩ := fixed_drives_fit hl (lt_of_lt_of_le hu (min_le_left _ _))
  exact ⟨target, sub_pos.mpr hl, by linarith only [lt_of_lt_of_le hu (min_le_right _ _)], atoms, fit, cap⟩

/-- Split the interior lower contact into two equidistant rational drives
while retaining the endpoint drive. -/
def splitContactAtoms (n : ℕ) : Fin 3 → Atom :=
  let δ : ℚ := 1 / (24 * n)
  let a := 11 / 24 - δ
  let b := 11 / 24 + δ
  let w (x : ℚ) := 3 / (2 * (1 - x))
  ![⟨a, w a⟩, ⟨b, w b⟩, ⟨1, 8 - w a - w b⟩]

/-- Along the caps `D = 24n` the exact heat excess is `57/(16 D²)`.
This realizes the quadratic drive-denominator rate with exactly three rows. -/
theorem splitContactAtoms_fit (n : ℕ) (hn : 0 < n) :
    Fits (splitContactAtoms n) (20939 / 9216 + 57 / (16 * (24 * (n : ℚ)) ^ 2)) ∧
      ∀ i, ((splitContactAtoms n i).drive).den ≤ 24 * n := by
  let δ : ℚ := 1 / (24 * n)
  let a := 11 / 24 - δ
  let b := 11 / 24 + δ
  let w (x : ℚ) := 3 / (2 * (1 - x))
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have dn : (0 : ℚ) < n := by exact_mod_cast hn
  have δpos : 0 < δ := by dsimp [δ]; positivity
  have small : δ ≤ 1 / 24 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hn']
  have ab : a < b := by dsimp [a, b]; linarith only [δpos]
  have lo : -1 ≤ a := by dsimp [a]; linarith only [small]
  have hi : b ≤ 1 / 2 := by dsimp [b]; linarith only [small]
  have safe (x : ℚ) (hx : x ≤ 1 / 2) :
      0 < w x ∧ w x ≤ 3 ∧ w x * (1 - x) = 3 / 2 := by
    have pos : 0 < 1 - x := by linarith only [hx]
    refine ⟨div_pos (by norm_num) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
    · linarith only [hx]
    · dsimp [w]
      field_simp [pos.ne']
  obtain ⟨wa, waBound, waScale⟩ := safe a (ab.le.trans hi)
  obtain ⟨wb, wbBound, wbScale⟩ := safe b hi
  have sum (k : ℕ) : moment (splitContactAtoms n) k =
      w a * a ^ k + w b * b ^ k + (8 - w a - w b) * 1 ^ k := by
    rw [moment, FrozenPatchReachableSummary.moment, Fin.sum_univ_three]
    rfl
  have positions : (fun i => (splitContactAtoms n i).drive) = ![a, b, 1] := by
    funext i
    fin_cases i <;> rfl
  have heatGap : 57 / (16 * (24 * (n : ℚ)) ^ 2) = (57 / 16) * δ ^ 2 := by dsimp [δ]; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [positions, Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact ab
    · exact hi.trans_lt (by norm_num : (1 / 2 : ℚ) < 1)
  · intro i
    fin_cases i
    · exact ⟨lo, (ab.le.trans hi).trans (by norm_num), wa⟩
    · exact ⟨lo.trans ab.le, hi.trans (by norm_num), wb⟩
    · exact ⟨by norm_num [splitContactAtoms], by norm_num [splitContactAtoms],
        show 0 < 8 - w a - w b by linarith only [waBound, wbBound]⟩
  · rw [sum]
    ring
  · rw [sum]
    linear_combination -waScale - wbScale
  · rw [sum]
    have center : a + b = 11 / 12 := by dsimp [a, b]; ring
    linear_combination -(1 + a) * waScale - (1 + b) * wbScale - (3 / 2) * center
  · rw [sum, heatGap]
    have fourth : 8 - (3 / 2) * (2 + a + b + a ^ 2 + b ^ 2 + a ^ 3 + b ^ 3) =
        29 / 4 - 2 * (20939 / 9216 + (57 / 16) * δ ^ 2) := by dsimp [a, b]; ring
    linear_combination -(1 + a + a ^ 2 + a ^ 3) * waScale -
      (1 + b + b ^ 2 + b ^ 3) * wbScale + fourth
  · have cap (z : ℤ) : ((z : ℚ) / (24 * (n : ℚ))).den ≤ 24 * n := by
      apply Nat.le_of_dvd (Nat.mul_pos (by decide) hn)
      apply Int.natCast_dvd_natCast.mp
      simpa only [Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
        using Rat.den_dvd z ((24 * n : ℕ) : ℤ)
    have left : a = ((11 * (n : ℤ) - 1 : ℤ) : ℚ) / (24 * n) := by
      dsimp [a, δ]
      push_cast
      field_simp [dn.ne']
    have right : b = ((11 * (n : ℤ) + 1 : ℤ) : ℚ) / (24 * n) := by
      dsimp [b, δ]
      push_cast
      field_simp [dn.ne']
    intro i
    fin_cases i
    · change a.den ≤ 24 * n
      rw [left]
      exact cap _
    · change b.den ≤ 24 * n
      rw [right]
      exact cap _
    · change 1 ≤ 24 * n
      omega

end Max.FrozenPatchRationalLowerContact

/-- info: 'Max.FrozenPatchRationalLowerContact.lower_gap_of_denominators' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalLowerContact.lower_gap_of_denominators

/-- info: 'Max.FrozenPatchRationalLowerContact.arbitrarily_close_with_fixed_drive_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalLowerContact.arbitrarily_close_with_fixed_drive_cap

/-- info: 'Max.FrozenPatchRationalLowerContact.three_row_weight_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalLowerContact.three_row_weight_floor

/-- info: 'Max.FrozenPatchRationalLowerContact.lower_gap_three_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalLowerContact.lower_gap_three_quadratic

/-- info: 'Max.FrozenPatchRationalLowerContact.splitContactAtoms_fit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalLowerContact.splitContactAtoms_fit
