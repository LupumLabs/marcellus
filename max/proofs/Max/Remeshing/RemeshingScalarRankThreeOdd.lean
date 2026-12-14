import Max.Remeshing.RemeshingScalarAffine

/-! The plane-geometry obstruction at the source vertex of an odd rank-three core.

The symmetric branch uses the reflected endpoints and their affine level line. The
asymmetric sign theorems start from the positive-area interval and the normalized
polynomial identities. `FoldedControl` constructs the joins by reciprocal-gradient
reconstruction and checks their signed areas and overlap directly. -/

namespace Max.RemeshingScalarRankThreeOdd

open Max.RemeshingWhitneyNoDwellGeometry (Point dot)
open Max.RemeshingScalarCycle (det)
open Max.RemeshingScalarAffine (positiveCone strictTriangle positiveCone_disjoint_of_strictTriangle_disjoint)

set_option autoImplicit false

noncomputable section

private theorem ray_basis_expansion {c w : Point} (basis : det c w ≠ 0) (p : Point) :
    p = (det p w / det c w) • c + (det c p / det c w) • w := by
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [basis] <;> simp only [det] <;> ring

/-- The upward ray `u` belongs strictly between `c` and `w`. Moving far enough
along `u` before adding `b` gives a direction in both open sectors. -/
theorem oddCore_positiveCone_overlap {u b c w : Point}
    (upU : 0 < u.2) (upW : 0 < w.2) (downC : c.2 < 0)
    (areaCW : 0 < det c w) (orderUW : 0 < det u w) :
    (positiveCone u b ∩ positiveCone c w).Nonempty := by
  let α := det u w / det c w
  let β := det c u / det c w
  let γ := det b w / det c w
  let δ := det c b / det c w
  have uCoords : u = α • c + β • w := ray_basis_expansion areaCW.ne' u
  have bCoords : b = γ • c + δ • w := ray_basis_expansion areaCW.ne' b
  have posα : 0 < α := div_pos orderUW areaCW
  have posβ : 0 < β := by
    by_contra! nonpos
    have y := congrArg Prod.snd uCoords
    change u.2 = α * c.2 + β * w.2 at y
    linarith only [y, upU, mul_neg_of_pos_of_neg posα downC,
      mul_nonpos_of_nonpos_of_nonneg nonpos upW.le]
  obtain ⟨k, large⟩ := exists_gt (max 0 (max (-γ / α) (-δ / β)))
  have posK := (le_max_left _ _).trans_lt large
  have cut := (le_max_right _ _).trans_lt large
  have left := (div_lt_iff₀ posα).mp ((le_max_left _ _).trans_lt cut)
  have right := (div_lt_iff₀ posβ).mp ((le_max_right _ _).trans_lt cut)
  refine ⟨k • u + b, ⟨k, 1, posK, zero_lt_one, by rw [one_smul]⟩,
    k * α + γ, k * β + δ, by linarith only [left], by linarith only [right], ?_⟩
  calc
    k • u + b = k • (α • c + β • w) + (γ • c + δ • w) := by rw [← uCoords, ← bCoords]
    _ = (k * α + γ) • c + (k * β + δ) • w := by
      rw [smul_add, smul_smul, smul_smul, add_smul, add_smul]
      abel

/-- The common direction is nonzero even for unrestricted `b`, since the
positive `cw` determinant excludes zero from the second open cone. -/
theorem oddCore_common_direction {u b c w : Point}
    (upU : 0 < u.2) (upW : 0 < w.2) (downC : c.2 < 0)
    (areaCW : 0 < det c w) (orderUW : 0 < det u w) :
    ∃ p : Point, p ≠ 0 ∧ p ∈ positiveCone u b ∧ p ∈ positiveCone c w := by
  obtain ⟨p, first, second⟩ := oddCore_positiveCone_overlap (b := b) upU upW downC areaCW orderUW
  refine ⟨p, ?_, first, second⟩
  obtain ⟨a, d, _, posD, coords⟩ := second
  have cross : det c p = d * det c w := by
    rw [coords]; dsimp [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rintro rfl
  exact (mul_pos posD areaCW).ne' (by simpa [det] using cross.symm)

/-- The ordered upper rays in the odd-core certificate force the two branch
faces incident to `A` to contain a common strict barycentric interior point. -/
theorem oddCore_strictTriangle_overlap {A U B C W : Point}
    (upU : A.2 < U.2) (upW : A.2 < W.2) (downC : C.2 < A.2)
    (areaCW : 0 < det (C - A) (W - A)) (orderUW : 0 < det (U - A) (W - A)) :
    (strictTriangle A U B ∩ strictTriangle A C W).Nonempty := by
  have shared := oddCore_positiveCone_overlap (b := B - A)
    (u := U - A) (w := W - A) (c := C - A)
    (sub_pos.mpr upU) (sub_pos.mpr upW) (sub_neg.mpr downC) areaCW orderUW
  exact Set.not_disjoint_iff_nonempty_inter.mp fun disjoint =>
    shared.not_disjoint (positiveCone_disjoint_of_strictTriangle_disjoint disjoint)

/-- On the symmetric branch the endpoint level line and the positive `AUB` area
place `U` above and to the right of `A`. Its reflected join `W` forces overlap. -/
theorem oddCore_symmetric_overlap {y t β x v : ℝ} (above : 0 < y) (depth : 0 < t)
    (remoteCone : y < β) (level : v = 2 * β * x - (β + t))
    (branchArea : 0 < det ((x, v) - (1 / 2, y)) (0 - (1 / 2, y))) :
    (strictTriangle (1 / 2, y) (x, v) 0 ∩ strictTriangle (1 / 2, y) (1, 0) (1 - x, v)).Nonempty := by
  have slope : 2 * y * x < v := by dsimp [det] at branchArea; linarith only [branchArea]
  have toRight : 1 / 2 < x := by
    by_contra! le
    have prod := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr remoteCone).le (sub_nonpos.mpr le)
    linarith only [level, slope, above, depth, prod]
  have high : y < v := by
    have rising := mul_pos above (sub_pos.mpr toRight)
    linarith only [slope, rising]
  apply oddCore_strictTriangle_overlap high high above
  · dsimp [det] at branchArea ⊢
    linarith only [branchArea]
  · have order := mul_pos (sub_pos.mpr toRight) (sub_pos.mpr high)
    dsimp [det]
    linarith only [order]

/-- The numerator of the squared asymmetry `Z` on the surviving asymmetric family. -/
def asymmetryNumerator (h w : ℝ) : ℝ :=
  (3 * h - 1) * w ^ 2 - 2 * (h + 1) * w + 3 * h - 9

/-- The factor `P_*` in the signed determinant of the two reconstructed upper rays. -/
def orderPolynomial (h w : ℝ) : ℝ :=
  (3 * h - 1) * (2 * h ^ 3 - 9 * h ^ 2 + 4 * h - 1) * w +
    h * (h - 3) * (5 * h ^ 2 - 10 * h + 1)

/-- On the positive-area interval the squared-asymmetry condition forces `P_* > 0`.
Completing the square in `Q_z` clears the comparison with the root of `P_*`. -/
theorem oddCore_orderPolynomial_pos {h w : ℝ} (h3 : 3 < h)
    (delta : h ^ 2 - 4 * h + 1 < 0) (upper : (3 * h - 1) * w < h + 1)
    (asymmetry : 0 ≤ asymmetryNumerator h w) : 0 < orderPolynomial h w := by
  let m := 2 * h ^ 3 - 9 * h ^ 2 + 4 * h - 1
  let s := h + 1 - (3 * h - 1) * w
  let l := 7 * h ^ 3 - 25 * h ^ 2 + h + 1
  let f := 3 * h ^ 3 - 11 * h ^ 2 + h - 1
  let p₀ := (h - 1) * l
  have posH : 0 < h := by linarith only [h3]
  have pole : 0 < 3 * h - 1 := by linarith only [h3]
  have posS : 0 < s := sub_pos.mpr upper
  have negM : m < 0 := by
    have id : m = 2 * h * (h ^ 2 - 4 * h + 1) - (h - 1) ^ 2 := by dsimp [m]; ring
    rw [id]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg (show 0 < 2 * h by positivity) delta).trans_le
      (sq_nonneg _))
  have orderId : orderPolynomial h w = p₀ + (-m) * s := by
    dsimp [orderPolynomial, p₀, l, m, s]; ring
  by_contra! nonpos
  rw [orderId] at nonpos
  have msPos := mul_pos (neg_pos.mpr negM) posS
  have negP₀ : p₀ < 0 := by linarith only [nonpos, msPos]
  have negL : l < 0 := neg_of_mul_neg_right negP₀ (by linarith only [h3])
  have negF : f < 0 := by
    have id : 7 * f = 3 * l - 2 * ((h - 1) ^ 2 + 4) := by dsimp [f, l]; ring
    linarith only [id, negL, sq_nonneg (h - 1)]
  have lowerSq : 0 ≤ m ^ 2 * (s ^ 2 + 8 * (h ^ 2 - 4 * h + 1)) := by
    have id : s ^ 2 + 8 * (h ^ 2 - 4 * h + 1) = (3 * h - 1) * asymmetryNumerator h w := by
      dsimp [s, asymmetryNumerator]; ring
    rw [id]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg pole.le asymmetry)
  have upperSq : ((-m) * s) ^ 2 ≤ (-p₀) ^ 2 := by
    exact pow_le_pow_left₀ msPos.le (by linarith only [nonpos]) 2
  have endpoint : p₀ ^ 2 + 8 * m ^ 2 * (h ^ 2 - 4 * h + 1) =
      (h - 3) ^ 2 * (3 * h - 1) ^ 3 * f := by
    dsimp [p₀, l, f, m]; ring
  have endpointNeg : (h - 3) ^ 2 * (3 * h - 1) ^ 3 * f < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos (sub_pos.mpr h3)) (pow_pos pole 3)) negF
  nlinarith only [lowerSq, upperSq, endpoint, endpointNeg]

/-- Polynomial factors in the sum and product of the endpoint-height numerators. -/
def heightSumPolynomial (h w : ℝ) : ℝ :=
  (3 * h - 1) ^ 2 * w ^ 2 + 2 * (3 * h - 1) * (h - 1) * w + h ^ 2 - 26 * h + 5

def heightProductPolynomial (h w : ℝ) : ℝ :=
  h * (3 * h - 1) ^ 2 * w ^ 2 + 2 * h ^ 2 * (3 * h ^ 2 - 10 * h + 3) * w +
    5 * h ^ 4 - 17 * h ^ 3 - 26 * h ^ 2 + 11 * h - 1

/-- Both height factors are negative on the asymmetric positive-area interval. -/
theorem oddCore_heightPolynomials_neg {h w : ℝ} (h3 : 3 < h) (positiveW : 0 < w)
    (delta : h ^ 2 - 4 * h + 1 < 0) (upper : (3 * h - 1) * w < h + 1) :
    heightSumPolynomial h w < 0 ∧ heightProductPolynomial h w < 0 := by
  let t := (3 * h - 1) * w
  have posH : 0 < h := by linarith only [h3]
  have posT : 0 < t := mul_pos (by linarith only [h3]) positiveW
  have gap : t - (h + 1) < 0 := sub_neg.mpr upper
  have sumId : heightSumPolynomial h w =
      4 * (h ^ 2 - 4 * h + 1 - 2 * h) + (t - (h + 1)) * (t + 3 * h - 1) := by
    dsimp [heightSumPolynomial, t]; ring
  have prodId : heightProductPolynomial h w =
      (h ^ 2 - 4 * h + 1) * (7 * h ^ 2 + 8 * h - 5) + 4 - 16 * h +
        (t - (h + 1)) * (h * (t + h + 1) + 2 * h ^ 2 * (h - 3)) := by
    dsimp [heightProductPolynomial, t]; ring
  have lastPos : 0 < h * (t + h + 1) + 2 * h ^ 2 * (h - 3) := by
    have hGap := sub_pos.mpr h3
    positivity
  rw [sumId, prodId]
  constructor
  · have atUpper := mul_neg_of_neg_of_pos gap (show 0 < t + 3 * h - 1 by linarith only [h3, posT])
    linarith only [delta, posH, atUpper]
  · have mulNeg := mul_neg_of_neg_of_pos delta (show 0 < 7 * h ^ 2 + 8 * h - 5 by
        linarith only [sq_nonneg h, h3])
    linarith only [mulNeg, h3, mul_neg_of_neg_of_pos gap lastPos]

/-- The asymmetric family's exact sum and product identities make both
height numerators strictly positive. The identities use cleared denominators. -/
theorem oddCore_heightNumerators_pos {h w nB nC : ℝ} (h3 : 3 < h) (positiveW : 0 < w)
    (delta : h ^ 2 - 4 * h + 1 < 0) (upper : (3 * h - 1) * w < h + 1)
    (sumId : (nB + nC) * ((h + 1) * (3 * h - 1) ^ 2) =
      h * (h - 1) * -heightSumPolynomial h w)
    (prodId : nB * nC * ((h + 1) ^ 2 * (3 * h - 1) ^ 4) =
      4 * h ^ 2 * (h - 1) ^ 2 * -heightProductPolynomial h w) :
    0 < nB ∧ 0 < nC := by
  obtain ⟨sumNeg, prodNeg⟩ := oddCore_heightPolynomials_neg h3 positiveW delta upper
  have posH : 0 < h := by linarith only [h3]
  have posSub : 0 < h - 1 := by linarith only [h3]
  have posPole : 0 < 3 * h - 1 := by linarith only [h3]
  have sumPos : 0 < nB + nC := pos_of_mul_pos_left (sumId.symm ▸
    mul_pos (mul_pos posH posSub) (neg_pos.mpr sumNeg)) (by positivity)
  have prodPos : 0 < nB * nC := pos_of_mul_pos_left (prodId.symm ▸
    mul_pos (by positivity) (neg_pos.mpr prodNeg)) (by positivity)
  rcases mul_pos_iff.mp prodPos with both | ⟨hB, hC⟩
  · exact both
  · linarith only [sumPos, hB, hC]

namespace FoldedControl

/-- Inversion in the unit circle, as used to reconstruct a spoke from a gradient jump. -/
def reciprocalRay (p : Point) : Point := (dot p p)⁻¹ • p

def tau : ℝ := Real.sqrt (29 / 1539) / 2

private def apexAt (r t : ℝ) : Point := (1 / 2 + 2 * r / 855, t / 5)
private def oppositeAt (r t : ℝ) : Point := (1 / 2 + 7 * r / 171, -t)
private def joinAt (r t : ℝ) : Point :=
  ((482 + 3439 * r) / 6750, 19 * (376 - 73 * r) * t / 375)

/-- The report's unit base, with `B` at the origin and `C` at `(1,0)`. -/
def C : Point := (1, 0)

def A : Point := apexAt (Real.sqrt 19) tau
def V : Point := oppositeAt (Real.sqrt 19) tau

/-- With `a = 5/2` and `n = 9/2`, these joins are the exact reciprocal-gradient
reconstruction from the odd core's central and remote spokes. -/
def U : Point := (5 / 2 : ℝ) • reciprocalRay ((9 / 2 : ℝ) • C - reciprocalRay A - reciprocalRay V)

def W : Point := C - (5 / 2 : ℝ) •
  reciprocalRay ((9 / 2 : ℝ) • C + reciprocalRay (A - C) + reciprocalRay (V - C))

private theorem reciprocal_at_norm {p q : Point} {n : ℝ} (sqnorm : dot p p = n) (nz : n ≠ 0)
    (scaled : n • q = p) : reciprocalRay p = q := by
  rw [reciprocalRay, sqnorm, ← scaled, smul_smul, inv_mul_cancel₀ nz, one_smul]

private theorem reconstructed_join {r t : ℝ} (rSq : r ^ 2 = 19) (tSq : t ^ 2 = 29 / 6156) :
    (5 / 2 : ℝ) • reciprocalRay
      ((9 / 2 : ℝ) • C - reciprocalRay (apexAt r t) - reciprocalRay (oppositeAt r t)) =
        joinAt r t := by
  have lower : -5 < r := by nlinarith only [rSq, sq_nonneg (r + 5)]
  let invA : Point := ((91409 - 427 * r) / 45720, 19 * (107 - r) * t / 2540)
  let invV : Point := ((931 - 73 * r) / 420, 57 * (r - 7) * t / 70)
  let d : Point := ((18179 + 11723 * r) / 64008, 19 * (917 - 151 * r) * t / 3556)
  have atA : reciprocalRay (apexAt r t) = invA := by
    apply reciprocal_at_norm (n := 2 * (r + 107) / 855)
    · dsimp [apexAt, dot]; ring_nf; rw [rSq, tSq]; ring
    · linarith only [lower]
    · apply Prod.ext <;> dsimp [invA, apexAt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring_nf <;> rw [rSq] <;> ring
  have atV : reciprocalRay (oppositeAt r t) = invV := by
    apply reciprocal_at_norm (n := 7 * (r + 7) / 171)
    · dsimp [oppositeAt, dot]; ring_nf; rw [rSq, tSq]; ring
    · linarith only [lower]
    · apply Prod.ext <;> dsimp [invV, oppositeAt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring_nf <;> rw [rSq] <;> ring
  have jump : (9 / 2 : ℝ) • C - invA - invV = d := by
    apply Prod.ext <;>
      dsimp [C, invA, invV, d, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have atJump : reciprocalRay d = (2 / 5 : ℝ) • joinAt r t := by
    apply reciprocal_at_norm (n := 25 * (19 * r + 253) / 7112)
    · dsimp [d, dot]; ring_nf; rw [rSq, tSq]; ring
    · linarith only [lower]
    · apply Prod.ext <;> dsimp [d, joinAt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring_nf <;> rw [rSq] <;> ring
  rw [atA, atV, jump, atJump, smul_smul]
  norm_num

private def flipY : Point →ₗ[ℝ] Point where
  toFun p := (p.1, -p.2)
  map_add' p q := by apply Prod.ext <;> simp [add_comm]
  map_smul' k p := by apply Prod.ext <;> simp

private theorem reciprocal_flipY (p : Point) : reciprocalRay (flipY p) = flipY (reciprocalRay p) := by
  have eqNorm : dot (flipY p) (flipY p) = dot p p := by simp [flipY, dot]
  rw [reciprocalRay, eqNorm, reciprocalRay, map_smul]

private theorem reciprocal_neg (p : Point) : reciprocalRay (-p) = -reciprocalRay p := by
  have eqNorm : dot (-p) (-p) = dot p p := by simp [dot]
  rw [reciprocalRay, eqNorm, reciprocalRay, smul_neg]

private theorem right_join {r t : ℝ} (rSq : r ^ 2 = 19) (tSq : t ^ 2 = 29 / 6156) :
    C - (5 / 2 : ℝ) • reciprocalRay ((9 / 2 : ℝ) • C +
      reciprocalRay (apexAt r t - C) + reciprocalRay (oppositeAt r t - C)) =
        C - flipY (joinAt (-r) t) := by
  have ap : apexAt r t - C = -flipY (apexAt (-r) t) := by
    apply Prod.ext <;> dsimp [apexAt, C, flipY] <;> ring
  have op : oppositeAt r t - C = -flipY (oppositeAt (-r) t) := by
    apply Prod.ext <;> dsimp [oppositeAt, C, flipY] <;> ring
  have cmp := reconstructed_join (r := -r) (by simpa only [neg_sq] using rSq) tSq
  rw [← cmp, map_smul, ← reciprocal_flipY, map_sub, map_sub, map_smul, ap, op,
    reciprocal_neg, reciprocal_neg, reciprocal_flipY, reciprocal_flipY]
  have fixed : flipY C = C := by apply Prod.ext <;> norm_num [C, flipY]
  rw [fixed]
  simp only [sub_eq_add_neg]

private theorem values : (Real.sqrt 19) ^ 2 = 19 ∧ tau ^ 2 = 29 / 6156 ∧ 0 < tau := by
  refine ⟨Real.sq_sqrt (by norm_num), ?_, by unfold tau; positivity⟩
  unfold tau
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The rationalized horizontal parameter and the positive square roots select
exactly `T = 29/1539` and `Z = 196/1539` in the normalized core. -/
theorem normalized_parameters :
    let z := 14 * Real.sqrt 19 / 171
    4 * tau ^ 2 = 29 / 1539 ∧ z ^ 2 = 196 / 1539 ∧ 0 < tau ∧ 0 < z ∧
      A = ((1 + 2 * z / 35) / 2, tau / 5) ∧ V = ((1 + z) / 2, -tau) := by
  obtain ⟨rSq, tSq, posT⟩ := values
  dsimp only
  refine ⟨by rw [tSq]; norm_num, ?_, posT, by positivity, ?_, ?_⟩
  · rw [div_pow, mul_pow, rSq]; norm_num
  · apply Prod.ext
    · dsimp [A, apexAt]; ring
    · rfl
  · apply Prod.ext
    · dsimp [V, oppositeAt]; ring
    · rfl

/-- Closed coordinates for the two inverted spokes, with the radicals rationalized. -/
theorem endpoint_coordinates :
    U = ((482 + 3439 * Real.sqrt 19) / 6750, 19 * (376 - 73 * Real.sqrt 19) * tau / 375) ∧
    W = ((6268 + 3439 * Real.sqrt 19) / 6750, 19 * (376 + 73 * Real.sqrt 19) * tau / 375) := by
  obtain ⟨rSq, tSq, _⟩ := values
  refine ⟨reconstructed_join rSq tSq, ?_⟩
  rw [W, A, V, right_join rSq tSq]
  apply Prod.ext <;> dsimp [joinAt, C, flipY] <;> ring

/-- Exact oriented doubled areas of `ABC`, `AUB`, `BVC`, `CWA`, and the
determinant ordering the rays from `A` to the two joins. -/
theorem oriented_determinants :
    det (0 - A) (C - A) = tau / 5 ∧
    det (U - A) (0 - A) = tau * (701 - 143 * Real.sqrt 19) / 75 ∧
    det V C = tau ∧
    det (C - A) (W - A) = tau * (701 + 143 * Real.sqrt 19) / 75 ∧
    det (U - A) (W - A) = 1378 * tau / 25 := by
  obtain ⟨left, right⟩ := endpoint_coordinates
  obtain ⟨rSq, _, _⟩ := values
  rw [left, right]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [A, C, V, apexAt, oppositeAt, det] <;> ring_nf <;> rw [rSq] <;> ring

/-- All four core faces of this algebraic control are positively oriented. -/
theorem face_areas_pos :
    0 < det (0 - A) (C - A) ∧ 0 < det (U - A) (0 - A) ∧
    0 < det V C ∧ 0 < det (C - A) (W - A) := by
  obtain ⟨rSq, _, posT⟩ := values
  obtain ⟨abc, aub, bvc, cwa, _⟩ := oriented_determinants
  have rBound : Real.sqrt 19 < 9 / 2 := by nlinarith only [rSq, sq_nonneg (Real.sqrt 19 - 5)]
  have leftPos : 0 < 701 - 143 * Real.sqrt 19 := by linarith only [rBound]
  rw [abc, aub, bvc, cwa]
  exact ⟨by positivity, by positivity, posT, by positivity⟩

/-- The overlap for the exact positive-radical control follows from its reconstructed
vertices. Its ray determinant is `1378 * tau / 25`. -/
theorem strictTriangle_overlap : (strictTriangle A U 0 ∩ strictTriangle A C W).Nonempty := by
  obtain ⟨rSq, _, posT⟩ := values
  have rPos : 0 < Real.sqrt 19 := by positivity
  have rBound : Real.sqrt 19 < 5 := by nlinarith only [rSq, sq_nonneg (Real.sqrt 19 - 5)]
  obtain ⟨left, right⟩ := endpoint_coordinates
  obtain ⟨_, _, _, cwa, order⟩ := oriented_determinants
  apply oddCore_strictTriangle_overlap
  · rw [left]
    change tau / 5 < 19 * (376 - 73 * Real.sqrt 19) * tau / 375
    have pos := mul_pos (show 0 < 7069 - 1387 * Real.sqrt 19 by linarith only [rBound]) posT
    linarith only [pos]
  · rw [right]
    change tau / 5 < 19 * (376 + 73 * Real.sqrt 19) * tau / 375
    nlinarith only [posT, mul_pos rPos posT]
  · exact div_pos posT (by norm_num : (0 : ℝ) < 5)
  · rw [cwa]; positivity
  · rw [order]; positivity

end FoldedControl

end
end Max.RemeshingScalarRankThreeOdd

/-- info: 'Max.RemeshingScalarRankThreeOdd.oddCore_positiveCone_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.oddCore_positiveCone_overlap

/-- info: 'Max.RemeshingScalarRankThreeOdd.oddCore_common_direction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.oddCore_common_direction

/-- info: 'Max.RemeshingScalarRankThreeOdd.oddCore_strictTriangle_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.oddCore_strictTriangle_overlap

/-- info: 'Max.RemeshingScalarRankThreeOdd.oddCore_symmetric_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.oddCore_symmetric_overlap

/-- info: 'Max.RemeshingScalarRankThreeOdd.oddCore_orderPolynomial_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.oddCore_orderPolynomial_pos

/-- info: 'Max.RemeshingScalarRankThreeOdd.oddCore_heightPolynomials_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.oddCore_heightPolynomials_neg

/-- info: 'Max.RemeshingScalarRankThreeOdd.oddCore_heightNumerators_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.oddCore_heightNumerators_pos

/-- info: 'Max.RemeshingScalarRankThreeOdd.FoldedControl.normalized_parameters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.FoldedControl.normalized_parameters

/-- info: 'Max.RemeshingScalarRankThreeOdd.FoldedControl.face_areas_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.FoldedControl.face_areas_pos

/-- info: 'Max.RemeshingScalarRankThreeOdd.FoldedControl.strictTriangle_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeOdd.FoldedControl.strictTriangle_overlap
