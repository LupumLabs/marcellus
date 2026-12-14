import Max.Arithmetic.DyadicIndex
import Max.Arithmetic.DyadicNormalizedMinor
import Mathlib.LinearAlgebra.Matrix.Block

/-!. At order three and h = 16, the simplified and coupled lattices
have equal dyadic determinant depths and neither contains the other.
The raw point witness has its own column interpretation. -/

namespace Max.Arithmetic.DyadicIndex.Three

open DyadicEvaluation InterpolationJetRank

set_option autoImplicit false

inductive Model where
  | ambient
  | simple
  | actual
  | raw

/-- Order the nine powers by branch, swapping two rows so the certificate
transformations are lower unitriangular. The y degree is always zero. -/
def order : Fin 9 → Row 3 3 :=
  ![row 0 0 0, row 1 0 0, row 2 0 0, row 0 0 1, row 1 0 1, row 2 0 1,
    row 1 0 2, row 0 0 2, row 2 0 2]

def weight (m : Model) (u j : Fin 3) : ℤ :=
  let A := 16 * (j.val : ℤ)
  let B := if j = 2 then (16 : ℤ)^2 else 0
  match m with
  | .ambient => ![1, A, B] u
  | .simple => ![1, A, 2*B] u
  | .actual => ![1, A+B, 2*B] u
  | .raw => (17 ^ u.val) ^ j.val

/-- The three generator types in the synthetic models. In the raw model,
the second coordinate is the ordinate exponent z = 0, 1, 2. -/
def column (m : Model) (p : ℕ × Fin 3) (i : Fin 9) : ℤ :=
  weight m p.2 (order i).2.2 * entry 9 1 p.1 0 0 (order i)

def span (m : Model) := Submodule.span ℤ (Set.range (column m))

def raw (p : ℕ × ℕ) (i : Fin 9) : ℤ := entry 9 17 p.1 0 p.2 (order i)

/-- Entries of the integral row operations reduced modulo one extra bit
in each row. Rows 6 and 7 are already in the order above. -/
private def H (m : Model) : Matrix (Fin 9) (Fin 9) ℤ :=
  let tail : Fin 3 → Fin 9 → ℤ := match m with
    | .ambient =>
      ![![0, 9, 72, 0, -10, -8, 1, 0, 0],
        ![1, 16, 64, -2, -16, 0, 0, 1, 0],
        ![0, 244, -207, 0, -8, -114, -108, 0, 1]]
    | .simple =>
      ![![0, 9, 72, 0, -10, -8, 1, 0, 0],
        ![1, -312, -512, -2, -448, 64, -264, 1, 0],
        ![0, -268, 305, 0, -8, -114, 404, 0, 1]]
    | .actual | .raw =>
      ![![0, 217, 136, 0, -218, 56, 1, 0, 0],
        ![17, 200, -512, -18, 320, -448, 120, 1, 0],
        ![0, 138, 289, 0, 364, -354, -374, 0, 1]]
  Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![-1, -8, 0, 1, 0, 0, 0, 0, 0],
    ![0, -1, -8, 0, 1, 0, 0, 0, 0],
    ![0, -15, 15, 0, -1, 1, 0, 0, 0],
    tail 0, tail 1, tail 2]

private def scales : Model → Fin 9 → ℕ
  | .ambient => ![0,0,1,4,4,4,8,8,8]
  | _ => ![0,0,1,4,4,4,8,9,9]

def points : Fin 9 → ℕ × Fin 3 :=
  ![(0,0),(1,0),(2,0),(0,1),(1,1),(7,0),(2,1),(0,2),(3,0)]

private def selected : Model → Fin 9 → ℕ × Fin 3
  | .ambient => ![(0,0),(1,0),(2,0),(0,1),(1,1),(7,0),(2,1),(0,2),(1,2)]
  | _ => points

private lemma unit (m : Model) : Odd (H m).det := by
  have hl : ∀ i j, i < j → H m i j = 0 := by cases m <;> decide +kernel
  have hd : ∀ i, H m i i = 1 := by cases m <;> decide +kernel
  rw [Matrix.det_of_lowerTriangular _ (fun i j h => hl i j h)]
  simp [hd]

private lemma box (m : Model) : ∀ i (x : Fin 9) (u : Fin 3),
    (2 : ℤ)^scales m i ∣ ∑ r, H m i r * column m (x.val, u) r := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  cases m <;> decide +kernel

private lemma y_zero (i : Fin 9) : (order i).1.val = 0 := by
  fin_cases i <;> rfl

private lemma all_rows (m : Model) (i : Fin 9) (p : ℕ × Fin 3) :
    (2 : ℤ)^scales m i ∣ ∑ r, H m i r * column m p r := by
  let w := fun r => H m i r * weight m p.2 (order r).2.2
  simp only [column, ← mul_assoc]
  apply dvd_of_box 9 1 order w _ _ p.1 0 0
  intro x y z
  simpa only [w, entry, column, y_zero, pow_zero, one_pow, ← mul_assoc] using box m i x p.2

private def bits (m : Model) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    ((∑ r, H m i r * column m (selected m j) r) / 2^scales m i) % 2

private lemma parity (m : Model) : Odd (bits m).det := by
  have h : ∀ i j, j < i → bits m i j = 0 := by
    simp only [bits, Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    cases m <;> decide +kernel
  have hd : ∀ i, bits m i i = 1 := by
    simp only [bits, Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    cases m <;> decide +kernel
  rw [Matrix.det_of_upperTriangular (fun i j hij => h i j hij)]
  simp [hd]

private lemma witness (m : Model) :
    DyadicExchange.depth (minor (column m) (selected m)) = ((∑ i, scales m i : ℕ) : ℕ∞) := by
  apply depth_of_normalized_minor _ _ _ _ (unit m) (parity m)
  intro i j
  let v := ∑ r, H m i r * column m (selected m j) r
  change v ≡ 2^scales m i * ((v / 2^scales m i) % 2) [ZMOD 2 ^ (scales m i + 1)]
  have he : (2:ℤ)^scales m i * (v / 2^scales m i) = v :=
    Int.mul_ediv_cancel' (all_rows m i (selected m j))
  rw [Int.modEq_iff_dvd, pow_succ, Int.emod_def]
  exact ⟨-(v / 2^scales m i / 2), by linear_combination he⟩

private lemma sharp (m : Model) : Sharp (column m) (∑ i, scales m i) := by
  apply sharp_of_minor (selected m) (witness m)
  intro g
  apply pow_dvd_det_of_rows _ (H m) _ (unit m)
  exact fun i j => all_rows m i (g j)

private lemma raw_entry (x y : ℕ) (z : Fin 3) (r : Fin 9) :
    entry 9 17 x y z (order r) = column .raw (x, z) r := by
  simp only [column, weight, entry, y_zero, pow_zero, mul_one, mul_pow]
  ring

def rawPoints (i : Fin 9) : ℕ × ℕ := ((points i).1, (points i).2.val)

/-- The determinant of the actual nine points, over the whole natural grid. -/
theorem raw_sharp :
    Sharp raw 39 ∧ DyadicExchange.depth (minor raw rawPoints) = 39 := by
  have hs : ∑ i, scales .raw i = 39 := by simp [scales, Fin.sum_univ_succ]
  have hw : DyadicExchange.depth (minor raw rawPoints) = ((39 : ℕ) : ℕ∞) := by
    have he : minor raw rawPoints = minor (column .raw) (selected .raw) := by
      simp only [minor, raw, rawPoints, raw_entry, selected]
    rw [he, ← hs]
    exact witness .raw
  refine ⟨sharp_of_minor _ hw ?_, hw⟩
  intro g
  rw [← hs]
  apply pow_dvd_det_of_box 9 17 order (H .raw) _ (unit .raw) _ (fun j => (g j).1)
    (fun _ => 0) (fun j => (g j).2)
  intro i x y z
  simp only [raw_entry]
  exact box .raw i x z

private lemma span_rows (m : Model) (i : Fin 9) (v : Fin 9 → ℤ) (hv : v ∈ span m) :
    (2 : ℤ)^scales m i ∣ ∑ r, H m i r * v r := by
  induction hv using Submodule.span_induction with
  | mem x h => obtain ⟨p, rfl⟩ := h; exact all_rows m i p
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact dvd_add hx hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]
    exact dvd_mul_of_dvd_right hx _

/-- Row 7 distinguishes the lattices even after allowing odd denominators. -/
private lemma separate (m m' : Model) (h : scales m 7 = 9)
    (bad : ¬(512 : ℤ) ∣ ∑ r, H m 7 r * column m' (0,1) r) {a : ℤ} (ha : Odd a) :
    a • column m' (0,1) ∉ span m := by
  intro hv
  have hd := span_rows m 7 _ hv
  simp only [h, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum] at hd
  obtain ⟨q, hq⟩ := ha
  have hcop : IsCoprime (2 : ℤ) a := ⟨-q, 1, by rw [hq]; ring⟩
  exact bad (hcop.pow_left.dvd_of_dvd_mul_left hd)

theorem incomparable {a : ℤ} (ha : Odd a) :
    a • column .simple (0,1) ∉ span .actual ∧
    a • column .actual (0,1) ∉ span .simple := by
  constructor
  · apply separate _ _ rfl _ ha
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    decide +kernel
  · apply separate _ _ rfl _ ha
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    decide +kernel

/-- The ambient lattice has depth 37. The two smaller lattices have depth
39 each and are incomparable, already on their x = 0 middle columns. -/
theorem control :
    Sharp (column .ambient) 37 ∧ Sharp (column .simple) 39 ∧ Sharp (column .actual) 39 ∧
    ¬span .simple ≤ span .actual ∧ ¬span .actual ≤ span .simple := by
  have h := incomparable (a := 1) odd_one
  rw [one_smul, one_smul] at h
  refine ⟨?_, ?_, ?_, fun he => h.1 (he (Submodule.subset_span (Set.mem_range_self _))),
    fun he => h.2 (he (Submodule.subset_span (Set.mem_range_self _)))⟩
  · simpa [scales, Fin.sum_univ_succ] using sharp .ambient
  · simpa [scales, Fin.sum_univ_succ] using sharp .simple
  · simpa [scales, Fin.sum_univ_succ] using sharp .actual

/-- All pairs of powers from 0 to 2 occur exactly once. -/
theorem complete : Function.Bijective (fun i : Fin 9 =>
    (⟨(order i).2.1.val, (order i).2.1.isLt.trans_le (Nat.sub_le _ _)⟩,
      (order i).2.2) : Fin 9 → Fin 3 × Fin 3) := by
  constructor <;> decide +kernel

/-- The three raw ordinates generate the full natural grid integrally. -/
theorem raw_span : Submodule.span ℤ (Set.range raw) = span .raw := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,z⟩, rfl⟩
    apply mem_of_box 9 17 order (span .raw) _ x 0 z
    intro a b c
    simp only [raw_entry]
    exact Submodule.subset_span (Set.mem_range_self _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,z⟩, rfl⟩
    exact Submodule.subset_span ⟨(x,z.val), funext (raw_entry x 0 z)⟩

private lemma differences (x : ℕ) :
    column .raw (x,0) = column .actual (x,0) ∧
    column .raw (x,1) = column .actual (x,0) + column .actual (x,1) ∧
    column .raw (x,2) = column .actual (x,0) + (18 : ℤ) • column .actual (x,1) +
      (153 : ℤ) • column .actual (x,2) := by
  have w : ∀ j,
      weight .raw 0 j = weight .actual 0 j ∧
      weight .raw 1 j = weight .actual 0 j + weight .actual 1 j ∧
      weight .raw 2 j = weight .actual 0 j + 18*weight .actual 1 j + 153*weight .actual 2 j := by
    decide +kernel
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · simp only [column, (w (order i).2.2).1]
  · simp only [column, (w (order i).2.2).2.1, add_mul, Pi.add_apply]
  · simp only [column, (w (order i).2.2).2.2, add_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_assoc]

/-- The forward differences agree with the coupled model up to an odd
factor on the isolated column. No synthetic point is used as a raw point. -/
theorem forward :
    span .raw ≤ span .actual ∧ ∀ v ∈ span .actual, (153 : ℤ) • v ∈ span .raw := by
  have gen (m x u) : column m (x,u) ∈ span m := Submodule.subset_span (Set.mem_range_self _)
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,u⟩, rfl⟩
    obtain ⟨c, a, b⟩ := differences x
    fin_cases u
    · exact c.symm ▸ gen .actual x 0
    · exact a.symm ▸ (span .actual).add_mem (gen .actual x 0) (gen .actual x 1)
    · exact b.symm ▸ (span .actual).add_mem
        ((span .actual).add_mem (gen .actual x 0) ((span .actual).smul_mem 18 (gen .actual x 1)))
        ((span .actual).smul_mem 153 (gen .actual x 2))
  intro v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨x,u⟩, rfl⟩ := hy
    obtain ⟨c, a, b⟩ := differences x
    have h₀ := gen .raw x 0
    rw [c] at h₀
    have h₁ := gen .raw x 1
    rw [a, (span .raw).add_mem_iff_right h₀] at h₁
    have h₂ := gen .raw x 2
    rw [b, (span .raw).add_mem_iff_right
      ((span .raw).add_mem h₀ ((span .raw).smul_mem 18 h₁))] at h₂
    fin_cases u
    · exact (span .raw).smul_mem _ h₀
    · exact (span .raw).smul_mem _ h₁
    · exact h₂
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact (span .raw).add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact (span .raw).smul_mem r hx

end Max.Arithmetic.DyadicIndex.Three
