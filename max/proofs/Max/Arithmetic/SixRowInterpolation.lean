import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Max.Arithmetic.PadicInterpolationDeterminant

/-!. For six rows, the first variation gains a bit at two. -/

namespace Max.Arithmetic.SixRowInterpolation

open scoped Padic
open Matrix PadicInterpolationDeterminant

set_option autoImplicit false

private abbrev Vec (R : Type) := Fin 6 → R

section Algebra

variable {R : Type} [CommRing R] (x y u v w : Vec R)

/-- Rows in the order 1, x, y, Y, xY, yY. -/
def det (x y u v w : Fin 6 → R) : R :=
  (Matrix.of ![1, x, y, u, v, w]).det

private lemma first (c : R) (z : Vec R) :
    det x y (u + c • z) v w = det x y u v w + c * det x y z v w := by
  let M := Matrix.of ![1, x, y, u, v, w]
  have h (r : Vec R) : M.updateRow 3 r = Matrix.of ![1, x, y, r, v, w] := by
    ext i j
    fin_cases i <;> rfl
  unfold det
  rw [← h, det_updateRow_add, det_updateRow_smul, h, h]

private lemma second (c : R) (z : Vec R) :
    det x y u (v + c • z) w = det x y u v w + c * det x y u z w := by
  let M := Matrix.of ![1, x, y, u, v, w]
  have h (r : Vec R) : M.updateRow 4 r = Matrix.of ![1, x, y, u, r, w] := by
    ext i j
    fin_cases i <;> rfl
  unfold det
  rw [← h, det_updateRow_add, det_updateRow_smul, h, h]

private lemma third (c : R) (z : Vec R) :
    det x y u v (w + c • z) = det x y u v w + c * det x y u v z := by
  let M := Matrix.of ![1, x, y, u, v, w]
  have h (r : Vec R) : M.updateRow 5 r = Matrix.of ![1, x, y, u, v, r] := by
    ext i j
    fin_cases i <;> rfl
  unfold det
  rw [← h, det_updateRow_add, det_updateRow_smul, h, h]

-- Strip multiples of the first three rows before comparing determinants.
private lemma shear (a b c d e : R) :
    det x y (u + c • (1 : Vec R) + a • x + b • y) (v + d • x) (w + e • y) =
      det x y u v w := by
  rw [first, first, first, second, third]
  have h₁ (v w : Vec R) : det x y 1 v w = 0 :=
    det_zero_of_row_eq (show (0 : Fin 6) ≠ 3 by decide) rfl
  have h₂ (v w : Vec R) : det x y x v w = 0 :=
    det_zero_of_row_eq (show (1 : Fin 6) ≠ 3 by decide) rfl
  have h₃ (v w : Vec R) : det x y y v w = 0 :=
    det_zero_of_row_eq (show (2 : Fin 6) ≠ 3 by decide) rfl
  have h₄ (w : Vec R) : det x y u x w = 0 :=
    det_zero_of_row_eq (show (1 : Fin 6) ≠ 4 by decide) rfl
  have h₅ : det x y u v y = 0 :=
    det_zero_of_row_eq (show (2 : Fin 6) ≠ 5 by decide) rfl
  simp [h₁, h₂, h₃, h₄, h₅]

private lemma scale₁ (c : R) : det x y (c • u) v w = c * det x y u v w := by
  have hz : det x y 0 v w = 0 := det_eq_zero_of_row_eq_zero 3 (fun _ => rfl)
  simpa only [zero_add, hz] using first x y 0 v w c u

private lemma scale₂ (c : R) : det x y u (c • v) w = c * det x y u v w := by
  have hz : det x y u 0 w = 0 := det_eq_zero_of_row_eq_zero 4 (fun _ => rfl)
  simpa only [zero_add, hz] using second x y u 0 w c v

private lemma scale₃ (c : R) : det x y u v (c • w) = c * det x y u v w := by
  have hz : det x y u v 0 = 0 := det_eq_zero_of_row_eq_zero 5 (fun _ => rfl)
  simpa only [zero_add, hz] using third x y u v 0 c w

/-- Modulo the extra factor d, the last two normalized rows are multiples
of the same row z. The first normalized row vanishes. -/
private lemma variation (z e f g : Vec R) (P d a b m : R) :
    let Q := P * d * m
    let U := (P * d) • u
    let V := (P * b) • z + (P * d) • v
    let W := (P * a) • z + (P * d) • w
    Q * P ^ 2 * d ∣ det x y (U + Q • e) (V + Q • f) (W + Q • g) - det x y U V W := by
  intro Q U V W
  have he : P ^ 2 * d ∣ det x y e V W := by
    have hz : det x y e z z = 0 := det_zero_of_row_eq (show (4 : Fin 6) ≠ 5 by decide) rfl
    refine ⟨a * det x y e v z + b * det x y e z w + d * det x y e v w, ?_⟩
    simp only [V, W, second, third, scale₂, scale₃, hz]
    ring
  have hf : P ^ 2 * d ∣ det x y (U + Q • e) f W := by
    refine ⟨(a * det x y u f z + d * det x y u f w) +
      m * (a * det x y e f z + d * det x y e f w), ?_⟩
    simp only [U, W, Q, first, third, scale₁, scale₃]
    ring
  have hg : P ^ 2 * d ∣ det x y (U + Q • e) (V + Q • f) g := by
    refine ⟨(b * det x y u z g + d * det x y u v g + d * m * det x y u f g) +
      m * (b * det x y e z g + d * det x y e v g + d * m * det x y e f g), ?_⟩
    simp only [U, V, Q, first, second, scale₁, scale₂]
    ring
  rw [third, second, first, mul_assoc Q]
  obtain ⟨i, hi⟩ := he
  obtain ⟨j, hj⟩ := hf
  obtain ⟨k, hk⟩ := hg
  refine ⟨i + j + k, ?_⟩
  rw [hi, hj, hk]
  ring

/-- The only residue-field input is idempotence of the two coordinates modulo d. -/
private lemma ordinate_change (a b P d m : R) (r e : Vec R)
    (hx : x * x = x + d • u) (hy : y * y = y + d • v) :
    let Y := 1 + P • (a • x + b • y + d • r)
    let Q := P * d * m
    let Y' := Y + Q • e
    Q * P ^ 2 * d ∣ det x y Y' (x * Y') (y * Y') - det x y Y (x * Y) (y * Y) := by
  intro Y Q Y'
  let V := a • u + x * r
  let W := b • v + y * r
  have h (h₀ : R) :
      det x y (Y + h₀ • e) (x * (Y + h₀ • e)) (y * (Y + h₀ • e)) =
        det x y ((P * d) • r + h₀ • e)
          ((P * b) • (x * y) + (P * d) • V + h₀ • (x * e))
          ((P * a) • (x * y) + (P * d) • W + h₀ • (y * e)) := by
    conv_rhs => rw [← shear _ _ _ _ _ (P * a) (P * b) 1 (1 + P * a) (1 + P * b)]
    congr 1 <;> funext j
    · simp [Y]; ring
    · have hxx := congrFun hx j
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxx
      simp [Y, V]
      linear_combination P * a * hxx
    · have hyy := congrFun hy j
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyy
      simp [Y, W]
      linear_combination P * b * hyy
  have hbase := h 0
  simp only [zero_smul, add_zero] at hbase
  rw [hbase, show Y' = Y + Q • e from rfl, h Q]
  exact variation x y r V W (x * y) e (x * e) (y * e) P d a b m

end Algebra

open InterpolationJetRank InterpolationDegreeWeight PerturbedBinomialInterpolation

variable {p s : ℕ} [Fact p.Prime]

noncomputable def ordinate (hs : 0 < s) (a b : ℤ_[p]) (x y : Fin 6 → ℤ_[p]) (j : Fin 6) :=
  principalPower hs a (x j) * principalPower hs b (y j)

private lemma baseline (hs : 0 < s) (a b : ℤ_[p]) (x y : Vec ℤ_[p]) :
    let Y := ordinate hs a b x y
    (p : ℤ_[p]) ^ (5 * s) ∣ det x y Y (x * Y) (y * Y) := by
  intro Y
  let rows : Fin 6 → Row 2 2 :=
    ![⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, ⟨0, by decide⟩, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, ⟨0, by decide⟩, 1⟩]
  have h := pow_dvd_padic_det 2 2 hs a b rows x y 0 (fun _ _ => dvd_zero _)
  have hw : weight (rankCount 2 2) (2 * 2 - 1) (Fintype.card (Fin 6)) -
      ∑ i, rowDegree (rows i) = 5 := by decide
  have hz (c : ℤ_[p]) : principalPower hs c 0 = 1 := by
    simpa using principalPower_natCast hs c 0
  rw [hw, mul_comm s] at h
  convert h using 2
  unfold det
  congr 1
  ext i j
  fin_cases i <;> simp [rows, Y, ordinate, hz]

private lemma binary_square (x : Vec ℤ_[2]) : ∃ u, x * x = x + (2 : ℤ_[2]) • u := by
  have h (j : Fin 6) : (2 : ℤ_[2]) ∣ x j * x j - x j := by
    have h₂ : ∀ t : ZMod 2, t * t = t := by decide
    have hm : x j * x j - x j ∈ RingHom.ker PadicInt.toZMod := by
      rw [RingHom.mem_ker, map_sub, map_mul, h₂, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    simpa using hm
  choose u hu using h
  exact ⟨u, funext fun j => (sub_eq_iff_eq_add'.mp (hu j))⟩

/-- A change to the common ordinate at depth V above s retains at least
min(5s, V + 2s + 1) bits. No independence or nonzero slope is required. -/
theorem dyadic_bound {V : ℕ} (hs : 0 < s) (hV : s < V) (a b : ℤ_[2])
    (x y Y : Fin 6 → ℤ_[2])
    (hY : ∀ j, (2 : ℤ_[2]) ^ V ∣ Y j - ordinate hs a b x y j) :
    (2 : ℤ_[2]) ^ min (5 * s) (V + 2 * s + 1) ∣ det x y Y (x * Y) (y * Y) := by
  let P := (2 : ℤ_[2]) ^ s
  obtain ⟨l, hl⟩ : (2 : ℤ_[2]) ∣ P := by
    simpa only [pow_one] using (pow_dvd_pow (2 : ℤ_[2]) (show 1 ≤ s from hs))
  obtain ⟨m, hm⟩ : P * 2 ∣ (2 : ℤ_[2]) ^ V := by
    rw [show P * 2 = (2 : ℤ_[2]) ^ (s + 1) from (pow_succ _ _).symm]
    exact pow_dvd_pow _ hV
  have hexp (j : Fin 6) : ∃ r, ordinate hs a b x y j =
      1 + P * (a * x j + b * y j + 2 * r) := by
    obtain ⟨u, hu⟩ := principalPower_linear hs a (x j)
    obtain ⟨v, hv⟩ := principalPower_linear hs b (y j)
    refine ⟨l * (u + v + (a * x j + P * u) * (b * y j + P * v)), ?_⟩
    rw [ordinate, hu, hv]
    norm_num at hu hv ⊢
    change (1 + P * (a * x j + P * u)) * (1 + P * (b * y j + P * v)) = _
    rw [hl]
    ring
  choose r hr using hexp
  choose e he using hY
  obtain ⟨u, hu⟩ := binary_square x
  obtain ⟨v, hv⟩ := binary_square y
  have h := ordinate_change x y u v a b P 2 m r e hu hv
  have hbase : 1 + P • (a • x + b • y + (2 : ℤ_[2]) • r) = ordinate hs a b x y :=
    funext fun j => (hr j).symm
  have hpert : ordinate hs a b x y + (2 : ℤ_[2]) ^ V • e = Y :=
    funext fun j => (sub_eq_iff_eq_add'.mp (he j)).symm
  dsimp only at h
  rw [hbase, ← hm, hpert, show P ^ 2 = (2 : ℤ_[2]) ^ (2 * s) by
    rw [mul_comm, pow_mul], ← pow_add, ← pow_succ] at h
  exact (dvd_sub_left ((pow_dvd_pow _ (min_le_left _ _)).trans
    (baseline hs a b x y))).mp ((pow_dvd_pow _ (min_le_right _ _)).trans h)

/-- The genuine perturbation multiplies each ordinate by U to a column-specific
exponent. At depth 3s - 1 it preserves the full unscaled target. -/
theorem dyadic_full_target {V : ℕ} (hs : 0 < s) (hV : 0 < V) (hcut : 3 * s - 1 ≤ V)
    (a b c : ℤ_[2]) (x y z : Fin 6 → ℤ_[2]) :
    let Y := fun j => ordinate hs a b x y j * principalPower hV c (z j)
    (2 : ℤ_[2]) ^ (5 * s) ∣ det x y Y (x * Y) (y * Y) := by
  intro Y
  have h j : (2 : ℤ_[2]) ^ V ∣ Y j - ordinate hs a b x y j := by
    obtain ⟨r, hr⟩ := principalPower_linear hV c (z j)
    refine ⟨ordinate hs a b x y j * (c * z j + (2 : ℤ_[2]) ^ V * r), ?_⟩
    dsimp only [Y]
    rw [hr]
    norm_num
    ring
  simpa only [min_eq_left (show 5 * s ≤ V + 2 * s + 1 by omega)] using
    dyadic_bound hs (by omega : s < V) a b x y Y h

end Max.Arithmetic.SixRowInterpolation
