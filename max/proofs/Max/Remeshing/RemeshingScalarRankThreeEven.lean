import Max.Remeshing.RemeshingScalarThreeStar

/-!
# Two length-two remote runs in a constant-scalar core

The diameter estimate uses the signs on the complementary cones and the two
homogeneous traces of the branch opposite the source. For the all-even branch,
the two squared-length equations reduce to a second linear equation for the
central apex. The resulting linear system identifies the three rim joins.
-/

namespace Max.RemeshingScalarRankThreeEven

open Max.RemeshingWhitneyNoDwellGeometry (Point dot)
open Max.RemeshingScalarCycle (det)
open Max.RemeshingScalarAffine (PlaneAffine dot_self_pos positiveCone strictTriangle
  positiveCone_disjoint_of_strictTriangle_disjoint)
open Max.RemeshingScalarThreeStar (SpokeMatch spoke_gradient_sub)

set_option autoImplicit false

noncomputable section

local notation "C" => ((1, 0) : Point)

private theorem dot_smul_self (a : ℝ) (u : Point) :
    dot (a • u) (a • u) = a ^ 2 * dot u u := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem dot_det_sq (u v : Point) :
    dot u u * dot v v = dot u v ^ 2 + det u v ^ 2 := by
  simp only [dot, det]
  ring

/-- A common rotated trace cancels the normal component in the difference of
squared gradient norms. The remaining terms are unsigned endpoint increments. -/
theorem norm_sq_difference_mul_of_trace {f g : PlaneAffine} {x y : Point}
    (trace : f.trace x y = g.trace x y) :
    (dot f.gradient f.gradient - dot g.gradient g.gradient) * dot (y - x) (y - x) =
      (f.value y - f.value x) ^ 2 - (g.value y - g.value x) ^ 2 := by
  rw [sub_mul, dot_det_sq f.gradient, dot_det_sq g.gradient,
    ← f.value_sub, ← g.value_sub, ← f.trace_eq_det, ← g.trace_eq_det, trace]
  ring

private theorem norm_sq_eq_of_swapped_endpoints {f g : PlaneAffine} {x y : Point}
    (distinct : y ≠ x) (trace : f.trace x y = g.trace x y)
    (atX : f.value x = g.value y) (atY : f.value y = g.value x) :
    dot f.gradient f.gradient = dot g.gradient g.gradient := by
  have squared := norm_sq_difference_mul_of_trace trace
  rw [atX, atY, sub_sq_comm (g.value x) (g.value y), sub_self] at squared
  have positive := dot_self_pos (sub_ne_zero.mpr distinct)
  exact sub_eq_zero.mp ((mul_eq_zero.mp squared).resolve_right positive.ne')

private theorem norm_sq_difference_mul_of_zero_apex {f g : PlaneAffine} {x y : Point}
    (matched : SpokeMatch f g x y) (apex : g.value x = 0) :
    (dot f.gradient f.gradient - dot g.gradient g.gradient) * dot (y - x) (y - x) =
      -4 * f.value x * f.value y := by
  have midpoint := matched.1
  unfold PlaneAffine.midpoint at midpoint
  rw [apex, zero_add] at midpoint
  have rim : g.value y = f.value x + f.value y := by linarith only [midpoint]
  rw [norm_sq_difference_mul_of_trace matched.2, apex, sub_zero, rim]
  ring

private theorem projection_pos_of_combination {f : PlaneAffine} {p u w z : Point}
    {a left right : ℝ} (active : a ≠ 0) (apex : f.value p = 0)
    (first : f.value u = 2 * a) (last : f.value w = 2 * a)
    (ray : z - p = left • (u - p) + right • (w - p)) (positiveSum : 0 < left + right) :
    0 < dot f.gradient (z - p) / (2 * a) := by
  have firstProjection : dot f.gradient (u - p) = 2 * a := by
    rw [← f.value_sub, first, apex, sub_zero]
  have lastProjection : dot f.gradient (w - p) = 2 * a := by
    rw [← f.value_sub, last, apex, sub_zero]
  have projection :
      dot f.gradient (z - p) =
        left * dot f.gradient (u - p) + right * dot f.gradient (w - p) := by
    rw [ray]
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [projection, firstProjection, lastProjection, ← add_mul,
    mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) active)]
  exact positiveSum

/-- The projection onto a direction in the complementary cone has the sign
of the equal run endpoint values, so division by that value gives a positive ratio. -/
theorem projection_pos_of_complementary_cone {f : PlaneAffine} {p u w z : Point}
    {a : ℝ} (active : a ≠ 0) (apex : f.value p = 0)
    (first : f.value u = 2 * a) (last : f.value w = 2 * a)
    (inside : z - p ∈ positiveCone (u - p) (w - p)) :
    0 < dot f.gradient (z - p) / (2 * a) := by
  obtain ⟨left, right, leftPos, rightPos, ray⟩ := inside
  exact projection_pos_of_combination active apex first last ray (add_pos leftPos rightPos)

/-- A third triangle starting at the last ray of a two-face run stays on the
endpoint-value side of the remote affine zero line. The determinants have
one common orientation and the first and third triangle interiors are disjoint. -/
theorem projection_pos_of_two_face_run {f : PlaneAffine} {p u m w z : Point}
    {a orientation : ℝ} (active : a ≠ 0) (apex : f.value p = 0)
    (firstValue : f.value u = 2 * a) (middleValue : f.value m = -2 * a)
    (lastValue : f.value w = 2 * a)
    (firstArea : 0 < orientation * det (u - p) (m - p))
    (secondArea : 0 < orientation * det (m - p) (w - p))
    (thirdArea : 0 < orientation * det (w - p) (z - p))
    (disjoint : Disjoint (strictTriangle p w z) (strictTriangle p u m)) :
    0 < dot f.gradient (z - p) / (2 * a) := by
  let U := u - p
  let M := m - p
  let W := w - p
  let Z := z - p
  let area (q r : Point) := orientation * det q r
  have projectionU : dot f.gradient U = 2 * a := by rw [← f.value_sub, firstValue, apex, sub_zero]
  have projectionM : dot f.gradient M = -2 * a := by rw [← f.value_sub, middleValue, apex, sub_zero]
  have projectionW : dot f.gradient W = 2 * a := by rw [← f.value_sub, lastValue, apex, sub_zero]
  have balance :
      dot f.gradient U * area M W + dot f.gradient M * area W U +
        dot f.gradient W * area U M = 0 := by
    dsimp only [area, det, dot]
    ring
  have areaProduct : (2 * a) * (area W U - (area U M + area M W)) = 0 := by
    rw [projectionU, projectionM, projectionW] at balance
    linear_combination -balance
  have endsArea : 0 < area W U := by
    rw [sub_eq_zero.mp ((mul_eq_zero.mp areaProduct).resolve_left (mul_ne_zero (by norm_num) active))]
    exact add_pos firstArea secondArea
  have expand (q r s : Point) (independent : area q r ≠ 0) :
      s = (area s r / area q r) • q + (area q s / area q r) • r := by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [independent] <;> dsimp only [area, det] <;> ring
  let left := area Z U / area W U
  let right := area W Z / area W U
  have ray : Z = left • W + right • U := expand W U Z endsArea.ne'
  have rightPos : 0 < right := div_pos thirdArea endsArea
  have leftNonneg : 0 ≤ left := by
    by_contra! leftNeg
    have oppositeFirst : area (-W) M = area M W := by
      simp only [area, det, Prod.fst_neg, Prod.snd_neg]
      ring
    have oppositeLast : area U (-W) = area W U := by
      simp only [area, det, Prod.fst_neg, Prod.snd_neg]
      ring
    have opposite : -W ∈ positiveCone U M := by
      exact ⟨area (-W) M / area U M, area U (-W) / area U M,
        by rw [oppositeFirst]; exact div_pos secondArea firstArea,
        by rw [oppositeLast]; exact div_pos endsArea firstArea,
        expand U M (-W) firstArea.ne'⟩
    obtain ⟨l, r, lPos, rPos, backward⟩ := opposite
    let step := -left / 2
    have stepPos : 0 < step := div_pos (neg_pos.mpr leftNeg) (by norm_num)
    have stepSum : step + left = -step := by dsimp [step]; ring
    let probe := step • W + Z
    have inThird : probe ∈ positiveCone W Z := ⟨step, 1, stepPos, one_pos, by rw [one_smul]⟩
    have inFirst : probe ∈ positiveCone U M := by
      refine ⟨step * l + right, step * r, add_pos (mul_pos stepPos lPos) rightPos,
        mul_pos stepPos rPos, ?_⟩
      calc
        probe = (step + left) • W + right • U := by
          dsimp only [probe]
          rw [ray, ← add_assoc, ← add_smul]
        _ = step • (-W) + right • U := by rw [stepSum, neg_smul, smul_neg]
        _ = _ := by rw [backward, smul_add, smul_smul, smul_smul, add_smul]; abel
    exact Set.disjoint_left.mp (positiveCone_disjoint_of_strictTriangle_disjoint disjoint)
      inThird inFirst
  exact projection_pos_of_combination active apex lastValue firstValue ray
    (add_pos_of_nonneg_of_pos leftNonneg rightPos)

/-- In the normalization `B = (0, 0)`, `C = (1, 0)`, `V = (v, -τ)`, strict signs
from the complementary cones force the open diameter disk and opposite
remote amplitudes. The two remote seams carry both homogeneous rows. -/
theorem diameter_disk_of_remote_traces {v τ b c : ℝ} {branch remoteB remoteC : PlaneAffine}
    (altitude : 0 < τ) (activeB : b ≠ 0) (activeC : c ≠ 0)
    (atB : branch.value 0 = -2 * c) (atC : branch.value C = -2 * b)
    (apexB : remoteB.value 0 = 0) (apexC : remoteC.value C = 0)
    (matchB : SpokeMatch branch remoteB 0 (v, -τ))
    (matchC : SpokeMatch branch remoteC C (v, -τ))
    (coneB : 0 < dot remoteB.gradient C / (2 * b))
    (coneC : 0 < dot remoteC.gradient (-C) / (2 * c)) :
    (v ^ 2 + τ ^ 2) + ((v - 1) ^ 2 + τ ^ 2) < 1 ∧ b * c < 0 := by
  let V : Point := (v, -τ)
  let R : ℝ := v ^ 2 + τ ^ 2
  let S : ℝ := (v - 1) ^ 2 + τ ^ 2
  let ρ := dot remoteB.gradient C / (2 * b)
  let η := dot remoteC.gradient (-C) / (2 * c)
  have τne := altitude.ne'
  have Rpos : 0 < R := add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_ne_zero τne)
  have Spos : 0 < S := add_pos_of_nonneg_of_pos (sq_nonneg (v - 1)) (sq_pos_of_ne_zero τne)
  have VneB : V ≠ 0 := by
    intro h
    exact τne (neg_eq_zero.mp (congrArg Prod.snd h))
  have VneC : V ≠ C := by
    intro h
    exact τne (neg_eq_zero.mp (congrArg Prod.snd h))
  have radiusB : dot V V = R := by simp [V, R, dot, pow_two]
  have radiusC : dot (V - C) (V - C) = S := by simp [V, S, dot, pow_two]
  have horizontal : branch.gradient.1 = 2 * (c - b) := by
    have advance := branch.value_sub 0 C
    simp only [sub_zero, dot, mul_one, mul_zero, add_zero, atB, atC] at advance
    linarith only [advance]
  have jumpB : (branch.gradient.1 - remoteB.gradient.1) * R = 4 * c * v := by
    have h := congrArg Prod.fst (spoke_gradient_sub VneB matchB)
    simp only [sub_zero, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, atB, apexB] at h
    rw [radiusB] at h
    rw [h]
    field_simp [Rpos.ne']
    ring
  have jumpC : (branch.gradient.1 - remoteC.gradient.1) * S = 4 * b * (v - 1) := by
    have h := congrArg Prod.fst (spoke_gradient_sub VneC matchC)
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, radiusC, atC, apexC,
      sub_zero, V] at h
    rw [h]
    field_simp [Spos.ne']
    ring
  have bFactor : b * (ρ + 1) = remoteB.gradient.1 / 2 + b := by
    dsimp [ρ, dot]
    field_simp [activeB]
    ring
  have cFactor : c * (η + 1) = -remoteC.gradient.1 / 2 + c := by
    dsimp [η, dot]
    field_simp [activeC]
    ring
  have bEquation : R * (b * (ρ + 1)) = c * (S - 1) := by
    rw [bFactor]
    rw [horizontal] at jumpB
    dsimp only [R, S] at jumpB ⊢
    linear_combination -jumpB / 2
  have cEquation : S * (c * (η + 1)) = b * (R - 1) := by
    rw [cFactor]
    rw [horizontal] at jumpC
    dsimp only [R, S] at jumpC ⊢
    linear_combination jumpC / 2
  have multiplied : b * c * (R * S * ((ρ + 1) * (η + 1)) - (S - 1) * (R - 1)) = 0 := by
    linear_combination congrArg₂ (· * ·) bEquation cEquation
  have relation : R * S * ((ρ + 1) * (η + 1)) = (S - 1) * (R - 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp multiplied).resolve_left (mul_ne_zero activeB activeC))
  have large : 1 < (ρ + 1) * (η + 1) := by
    change 0 < ρ at coneB
    change 0 < η at coneC
    nlinarith only [coneB, coneC, mul_pos coneB coneC]
  have productBound : R * S < (S - 1) * (R - 1) := by
    simpa only [mul_one, relation] using mul_lt_mul_of_pos_left large (mul_pos Rpos Spos)
  have disk : R + S < 1 := by nlinarith only [productBound]
  refine ⟨disk, ?_⟩
  have negative : (b * c) * (R * (ρ + 1)) < 0 := calc
    _ = c * (R * (b * (ρ + 1))) := by ring
    _ = c ^ 2 * (S - 1) := by rw [bEquation]; ring
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero activeC) (by linarith only [disk, Rpos])
  by_contra! sameSign
  exact (not_lt_of_ge (mul_nonneg sameSign (by positivity))) negative

/-- The diameter disk and opposite amplitudes follow from the fused remote
affine runs and the local areas and disjointness of their actual triangles. -/
theorem diameter_disk_of_two_face_runs {v τ b c : ℝ} {U M N W : Point}
    {branch remoteB remoteC : PlaneAffine}
    (altitude : 0 < τ) (activeB : b ≠ 0) (activeC : c ≠ 0)
    (branchB : branch.value 0 = -2 * c) (branchC : branch.value C = -2 * b)
    (apexB : remoteB.value 0 = 0) (apexC : remoteC.value C = 0)
    (runB : remoteB.value U = 2 * b ∧ remoteB.value M = -2 * b ∧ remoteB.value (v, -τ) = 2 * b)
    (runC : remoteC.value (v, -τ) = 2 * c ∧ remoteC.value N = -2 * c ∧ remoteC.value W = 2 * c)
    (areaB : 0 < det U M ∧ 0 < det M (v, -τ))
    (areaC : 0 < det ((v, -τ) - C) (N - C) ∧ 0 < det (N - C) (W - C))
    (disjointB : Disjoint (strictTriangle 0 (v, -τ) C) (strictTriangle 0 U M))
    (disjointC : Disjoint (strictTriangle C (v, -τ) 0) (strictTriangle C W N))
    (matchB : SpokeMatch branch remoteB 0 (v, -τ))
    (matchC : SpokeMatch branch remoteC C (v, -τ)) :
    (v ^ 2 + τ ^ 2) + ((v - 1) ^ 2 + τ ^ 2) < 1 ∧ b * c < 0 := by
  have branchAreaB : 0 < (1 : ℝ) * det ((v, -τ) - 0) (C - 0) := by
    simpa [det] using altitude
  have branchAreaC : 0 < (-1 : ℝ) * det ((v, -τ) - C) (0 - C) := by
    simpa [det] using altitude
  have swap (u w : Point) : (-1 : ℝ) * det u w = det w u := by simp only [det]; ring
  have signB : 0 < dot remoteB.gradient C / (2 * b) := by
    simpa only [sub_zero] using
      projection_pos_of_two_face_run activeB apexB runB.1 runB.2.1 runB.2.2
        (by simpa only [sub_zero, one_mul] using areaB.1)
        (by simpa only [sub_zero, one_mul] using areaB.2) branchAreaB disjointB
  have signC : 0 < dot remoteC.gradient (-C) / (2 * c) := by
    simpa only [zero_sub] using
      projection_pos_of_two_face_run activeC apexC runC.2.2 runC.2.1 runC.1
        (by rw [swap]; exact areaC.2) (by rw [swap]; exact areaC.1) branchAreaC disjointC
  exact diameter_disk_of_remote_traces altitude activeB activeC branchB branchC apexB apexC
    matchB matchC signB signC

private def joinVector (p s q : ℝ) (X Y : Point) : Point :=
  (p, 0) + (s / dot Y Y) • Y + (q / dot X X) • X

/-- The fractional direction that reconstructs the join adjacent to `B`
from the central apex `A` and opposite join `V`. Here `b = 1` and `c = -k`. -/
def allEvenJoinVectorB (k : ℝ) (A V : Point) : Point :=
  joinVector (k + 1) (-k) (-(2 - k)) A V

/-- The fractional direction that reconstructs the join adjacent to `C`. -/
def allEvenJoinVectorC (k : ℝ) (A V : Point) : Point :=
  joinVector (k + 1) 1 (2 * k - 1) (A - C) (V - C)

private def clearedLength (p s q a : ℝ) (X Y : Point) : ℝ :=
  (p ^ 2 * dot Y Y + 2 * p * s * Y.1 + s ^ 2 - a ^ 2) * dot X X +
    q ^ 2 * dot Y Y + 2 * q * (p * dot Y Y * X.1 + s * dot Y X)

private theorem clearedLength_eq_zero {p s q a : ℝ} {X Y : Point}
    (Xne : X ≠ 0) (Yne : Y ≠ 0)
    (length : dot (joinVector p s q X Y) (joinVector p s q X Y) = a ^ 2 / dot Y Y) :
    clearedLength p s q a X Y = 0 := by
  let R := dot Y Y
  let J := dot X X
  have Rne : R ≠ 0 := (dot_self_pos Yne).ne'
  have Jne : J ≠ 0 := (dot_self_pos Xne).ne'
  have expand :
      dot (joinVector p s q X Y) (joinVector p s q X Y) =
        p ^ 2 + 2 * p * (s / R) * Y.1 + (s / R) ^ 2 * R +
          (q / J) ^ 2 * J + 2 * (q / J) * (p * X.1 + (s / R) * dot Y X) := by
    simp only [joinVector, R, J, dot, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  calc
    clearedLength p s q a X Y =
        (p ^ 2 + 2 * p * (s / R) * Y.1 + (s / R) ^ 2 * R +
          (q / J) ^ 2 * J + 2 * (q / J) * (p * X.1 + (s / R) * dot Y X)) * R * J -
            a ^ 2 / R * R * J := by
      change (p ^ 2 * R + 2 * p * s * Y.1 + s ^ 2 - a ^ 2) * J + q ^ 2 * R +
        2 * q * (p * R * X.1 + s * dot Y X) = _
      field_simp [Rne, Jne]
      ring
    _ = 0 := by rw [← expand, length, sub_self]

private theorem length_of_joinVector {a : ℝ} {X Y z : Point}
    (active : a ≠ 0) (Yne : Y ≠ 0)
    (position : X = (dot Y Y / a) • z) (equalLengths : dot X X = dot Y Y) :
    dot z z = a ^ 2 / dot Y Y := by
  have Rne := (dot_self_pos Yne).ne'
  rw [position, dot_smul_self] at equalLengths
  apply mul_left_cancel₀ (pow_ne_zero 2 (div_ne_zero Rne active))
  rw [equalLengths]
  field_simp [Rne, active]

/-- The canceled length equations give one linear equation, complementary to
the central trace equation. -/
private theorem clearedLengths_sub (k x y v τ : ℝ) :
    clearedLength (k + 1) (-k) (-(2 - k)) (k - 1) (x, y) (v, -τ) -
        clearedLength (k + 1) 1 (2 * k - 1) (k - 1) ((x, y) - C) ((v, -τ) - C) =
      2 * (k - 1) * ((k + 1) * τ * y - (2 * k - 1 - (k + 1) * v) * x - (2 - k) * v) := by
  simp only [clearedLength, dot, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem inverse_of_scaled_vector {X N : Point} {q D R : ℝ}
    (Xne : X ≠ 0) (Dne : D ≠ 0) (Rne : R ≠ 0)
    (position : X = (q / D) • N) (length : dot N N = D * R) :
    (q / dot X X) • X = (1 / R) • N := by
  have qne : q ≠ 0 := by
    intro zero
    exact Xne (by simpa only [zero, zero_div, zero_smul] using position)
  have normX : dot X X = q ^ 2 * R / D := by
    rw [position, dot_smul_self, length]
    field_simp [Dne]
  rw [normX, position, smul_smul]
  congr 1
  field_simp [Dne, Rne, qne]

/-- The normalized central line, reconstructed joins and equal squared spoke
lengths force both outer joins to equal `V`. The linear solve retains the
branches `2 - k = 0` and `2 * k - 1 = 0`, which contradict the apex height. -/
theorem all_even_joins_coincide {x y v τ k : ℝ} {U W : Point}
    (centralHeight : 0 < y) (altitude : 0 < τ) (opposite : 0 < k) (active : k ≠ 1)
    (centralLine : (k + 1) * τ * x + (2 * k - 1 - (k + 1) * v) * y = (2 - k) * τ)
    (joinB : U = (dot (v, -τ) (v, -τ) / (k - 1)) • allEvenJoinVectorB k (x, y) (v, -τ))
    (joinC : W - C = (dot ((v, -τ) - C) ((v, -τ) - C) / (k - 1)) •
      allEvenJoinVectorC k (x, y) (v, -τ))
    (lengthB : dot U U = dot (v, -τ) (v, -τ))
    (lengthC : dot (W - C) (W - C) = dot ((v, -τ) - C) ((v, -τ) - C)) :
    U = (v, -τ) ∧ W = (v, -τ) := by
  let A : Point := (x, y)
  let V : Point := (v, -τ)
  let p := k + 1
  let q := 2 - k
  let g := 2 * k - 1
  let d := g - p * v
  let D := (p * τ) ^ 2 + d ^ 2
  let R := dot V V
  let S := dot (V - C) (V - C)
  have AneB : A ≠ 0 := fun h => centralHeight.ne' (congrArg Prod.snd h)
  have AneC : A - C ≠ 0 := by
    intro h
    have second : y - 0 = 0 := congrArg Prod.snd h
    exact centralHeight.ne' (by simpa only [sub_zero] using second)
  have VneB : V ≠ 0 := fun h => altitude.ne' (neg_eq_zero.mp (congrArg Prod.snd h))
  have VneC : V - C ≠ 0 := by
    intro h
    have second : -τ - 0 = 0 := congrArg Prod.snd h
    exact altitude.ne' (neg_eq_zero.mp (by simpa only [sub_zero] using second))
  have Rne : R ≠ 0 := (dot_self_pos VneB).ne'
  have Sne : S ≠ 0 := (dot_self_pos VneC).ne'
  have active' : k - 1 ≠ 0 := sub_ne_zero.mpr active
  have pPos : 0 < p := by dsimp [p]; linarith only [opposite]
  have Dne : D ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos pPos altitude)) (sq_nonneg d)).ne'
  have leftLength : clearedLength p (-k) (-q) (k - 1) A V = 0 :=
    clearedLength_eq_zero AneB VneB (length_of_joinVector active' VneB joinB lengthB)
  have rightLength : clearedLength p 1 g (k - 1) (A - C) (V - C) = 0 :=
    clearedLength_eq_zero AneC VneC (length_of_joinVector active' VneC joinC lengthC)
  have compare : clearedLength p (-k) (-q) (k - 1) A V -
      clearedLength p 1 g (k - 1) (A - C) (V - C) =
        2 * (k - 1) * (p * τ * y - d * x - q * v) := clearedLengths_sub k x y v τ
  rw [leftLength, rightLength, sub_self, eq_comm] at compare
  have across : p * τ * y - d * x = q * v :=
    sub_eq_zero.mp ((mul_eq_zero.mp compare).resolve_left (mul_ne_zero (by norm_num) active'))
  change p * τ * x + d * y = q * τ at centralLine
  have centerX : D * x = q * (p * τ ^ 2 - d * v) := by
    dsimp only [D]
    linear_combination (p * τ) * centralLine - d * across
  have centerY : D * y = q * τ * (d + p * v) := by
    dsimp only [D]
    linear_combination d * centralLine + (p * τ) * across
  let NB : Point := (p * R - g * v, g * τ)
  let NC : Point := (-(p * S + q * (v - 1)), q * τ)
  have positionB : A = (q / D) • NB := by
    apply Prod.ext
    · change x = (q / D) * (p * R - g * v)
      field_simp [Dne]
      rw [mul_comm x D, centerX]
      dsimp [R, V, d, dot]
      ring
    · change y = (q / D) * (g * τ)
      field_simp [Dne]
      rw [mul_comm y D, centerY]
      dsimp [d]
      ring
  have positionC : A - C = (g / D) • NC := by
    apply Prod.ext
    · change x - 1 = (g / D) * (-(p * S + q * (v - 1)))
      field_simp [Dne]
      rw [mul_comm (x - 1) D, mul_sub, mul_one, centerX]
      dsimp [D, S, V, d, p, g, q, dot]
      ring
    · change y - 0 = (g / D) * (q * τ)
      rw [sub_zero]
      field_simp [Dne]
      rw [mul_comm y D, centerY]
      dsimp [d]
      ring
  have normNB : dot NB NB = D * R := by
    dsimp [NB, D, R, V, d, dot]
    ring
  have normNC : dot NC NC = D * S := by
    dsimp [NC, D, S, V, d, p, q, g, dot]
    ring
  have invB := inverse_of_scaled_vector AneB Dne Rne positionB normNB
  have invC := inverse_of_scaled_vector AneC Dne Sne positionC normNC
  have vectorB : allEvenJoinVectorB k A V = ((k - 1) / R) • V := by
    change ((p, 0) : Point) + (-k / R) • V + (-q / dot A A) • A = _
    have negativeInvB : (-q / dot A A) • A = -((1 / R) • NB) := by
      rw [neg_div, neg_smul, invB]
    rw [negativeInvB]
    apply Prod.ext <;>
      simp only [NB, V, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [Rne] <;> dsimp [g] <;> ring
  have vectorC : allEvenJoinVectorC k A V = ((k - 1) / S) • (V - C) := by
    change ((p, 0) : Point) + (1 / S) • (V - C) + (g / dot (A - C) (A - C)) • (A - C) = _
    rw [invC]
    apply Prod.ext <;>
      simp only [NC, V, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [Sne] <;> dsimp [q] <;> ring
  change U = (R / (k - 1)) • allEvenJoinVectorB k A V at joinB
  change W - C = (S / (k - 1)) • allEvenJoinVectorC k A V at joinC
  rw [vectorB, smul_smul, div_mul_div_cancel₀ active', div_self Rne, one_smul] at joinB
  rw [vectorC, smul_smul, div_mul_div_cancel₀ active', div_self Sne, one_smul] at joinC
  exact ⟨joinB, sub_left_inj.mp joinC⟩

private theorem eq_sq_spoke_lengths {f g remote : PlaneAffine} {p x y : Point}
    (branchNorm : dot f.gradient f.gradient = dot g.gradient g.gradient)
    (first : SpokeMatch f remote p x) (second : SpokeMatch g remote p y)
    (apex : remote.value p = 0)
    (sameProduct : f.value p * f.value x = g.value p * g.value y)
    (nonzeroProduct : f.value p * f.value x ≠ 0) :
    dot (x - p) (x - p) = dot (y - p) (y - p) := by
  have firstNorm := norm_sq_difference_mul_of_zero_apex first apex
  have secondNorm := norm_sq_difference_mul_of_zero_apex second apex
  rw [branchNorm] at firstNorm
  have gap : dot g.gradient g.gradient - dot remote.gradient remote.gradient ≠ 0 := by
    intro zero
    rw [zero, zero_mul, mul_assoc] at firstNorm
    exact mul_ne_zero (by norm_num) nonzeroProduct firstNorm.symm
  apply mul_left_cancel₀ gap
  rw [firstNorm, secondNorm, mul_assoc, sameProduct, mul_assoc]

private theorem join_eq_of_scaled {P Z : Point} {R a : ℝ}
    (Rne : R ≠ 0) (active : a ≠ 0)
    (equation : (4 * a / R) • P = (4 : ℝ) • Z) : P = (R / a) • Z := by
  have left : R / (4 * a) * (4 * a / R) = 1 := by field_simp [Rne, active]
  have right : R / (4 * a) * 4 = R / a := by field_simp [active]
  have scaled := congrArg (fun w : Point => (R / (4 * a)) • w) equation
  simpa only [smul_smul, left, one_smul, right] using scaled

/-- Endpoint values from the unsigned zero means and all seven homogeneous
seam rows give the normalized all-even collapse. The two remote runs have
already fused at their apex, where their affine values are zero. -/
theorem all_even_joins_coincide_of_affine {x y v τ k : ℝ} {U W : Point}
    {central branchAB branchBC branchCA remoteB remoteC : PlaneAffine}
    (centralHeight : 0 < y) (altitude : 0 < τ) (opposite : 0 < k) (active : k ≠ 1)
    (centralValues : central.value (x, y) = -2 * (k - 1) ∧ central.value 0 = -2 ∧
      central.value C = 2 * k)
    (valuesAB : branchAB.value (x, y) = -2 ∧ branchAB.value 0 = -2 * (k - 1) ∧
      branchAB.value U = 2 * k)
    (valuesBC : branchBC.value 0 = 2 * k ∧ branchBC.value C = -2 ∧
      branchBC.value (v, -τ) = -2 * (k - 1))
    (valuesCA : branchCA.value C = -2 * (k - 1) ∧ branchCA.value (x, y) = 2 * k ∧
      branchCA.value W = -2)
    (apexB : remoteB.value 0 = 0) (apexC : remoteC.value C = 0)
    (atAB : SpokeMatch central branchAB 0 (x, y)) (atBC : SpokeMatch central branchBC 0 C)
    (atCA : SpokeMatch central branchCA C (x, y))
    (atBU : SpokeMatch branchAB remoteB 0 U) (atBV : SpokeMatch branchBC remoteB 0 (v, -τ))
    (atCV : SpokeMatch branchBC remoteC C (v, -τ)) (atCW : SpokeMatch branchCA remoteC C W) :
    U = (v, -τ) ∧ W = (v, -τ) := by
  obtain ⟨centralA, centralB, centralC⟩ := centralValues
  obtain ⟨abA, abB, abU⟩ := valuesAB
  obtain ⟨bcB, bcC, bcV⟩ := valuesBC
  obtain ⟨caC, caA, caW⟩ := valuesCA
  let A : Point := (x, y)
  let V : Point := (v, -τ)
  let R := dot V V
  let S := dot (V - C) (V - C)
  have distinctBC : C ≠ 0 := by
    intro equal
    have first : (1 : ℝ) = 0 := congrArg Prod.fst equal
    norm_num at first
  have distinctAB : A ≠ 0 := fun h => centralHeight.ne' (congrArg Prod.snd h)
  have distinctCA : A ≠ C := fun h => centralHeight.ne' (congrArg Prod.snd h)
  have distinctBV : V ≠ 0 := fun h => altitude.ne' (neg_eq_zero.mp (congrArg Prod.snd h))
  have distinctCV : V ≠ C := fun h => altitude.ne' (neg_eq_zero.mp (congrArg Prod.snd h))
  have Rne : R ≠ 0 := (dot_self_pos distinctBV).ne'
  have Sne : S ≠ 0 := (dot_self_pos (sub_ne_zero.mpr distinctCV)).ne'
  have active' : k - 1 ≠ 0 := sub_ne_zero.mpr active
  have normAB := norm_sq_eq_of_swapped_endpoints distinctAB atAB.2
    (centralB.trans abA.symm) (centralA.trans abB.symm)
  have normBC := norm_sq_eq_of_swapped_endpoints distinctBC atBC.2
    (centralB.trans bcC.symm) (centralC.trans bcB.symm)
  have normCA := norm_sq_eq_of_swapped_endpoints distinctCA atCA.2
    (centralC.trans caA.symm) (centralA.trans caC.symm)
  have lengthB : dot U U = R := by
    simpa only [sub_zero] using eq_sq_spoke_lengths (normAB.symm.trans normBC) atBU atBV apexB
      (by rw [abB, abU, bcB, bcV]; ring)
      (by
        rw [abB, abU]
        exact mul_ne_zero (mul_ne_zero (by norm_num) active') (mul_ne_zero (by norm_num) opposite.ne'))
  have lengthC : dot (W - C) (W - C) = S :=
    eq_sq_spoke_lengths (normCA.symm.trans normBC) atCW atCV apexC
      (by rw [caC, caW, bcC, bcV]; ring)
      (by
        rw [caC, caW]
        exact mul_ne_zero (mul_ne_zero (by norm_num) active') (by norm_num))
  have distinctBU : U ≠ 0 := by
    intro equal
    rw [equal] at lengthB
    exact Rne (by simpa [dot] using lengthB.symm)
  have distinctCW : W ≠ C := by
    intro equal
    rw [equal, sub_self] at lengthC
    exact Sne (by simpa [dot] using lengthC.symm)
  have centralHorizontal : central.gradient.1 = 2 * (k + 1) := by
    have advance := central.value_sub 0 C
    norm_num [dot, centralB, centralC] at advance
    linarith only [advance]
  have branchHorizontal : branchBC.gradient.1 = -2 * (k + 1) := by
    have advance := branchBC.value_sub 0 C
    norm_num [dot, bcB, bcC] at advance
    linarith only [advance]
  have sameVertical : central.gradient.2 = branchBC.gradient.2 := by
    have trace := atBC.2
    norm_num [PlaneAffine.trace_eq_det, det] at trace
    linarith only [trace]
  have centralVertical : central.gradient.2 * τ = 2 * (2 * k - 1 - (k + 1) * v) := by
    have advance := branchBC.value_sub 0 V
    rw [bcV, bcB, sub_zero] at advance
    dsimp only [V, dot] at advance
    rw [branchHorizontal, ← sameVertical] at advance
    linear_combination advance
  have centralLine :
      (k + 1) * τ * x + (2 * k - 1 - (k + 1) * v) * y = (2 - k) * τ := by
    have advance := central.value_sub 0 A
    rw [centralA, centralB, sub_zero] at advance
    dsimp only [A, dot] at advance
    rw [centralHorizontal] at advance
    linear_combination -τ / 2 * advance - y / 2 * centralVertical
  have centralJump : central.gradient - branchBC.gradient = (4 * (k + 1), 0) := by
    apply Prod.ext
    · simp only [Prod.fst_sub, centralHorizontal, branchHorizontal]
      ring
    · simp only [Prod.snd_sub, sameVertical, sub_self]
  have jumpAB : central.gradient - branchAB.gradient =
      (4 * (2 - k) / dot A A) • A := by
    have jump := spoke_gradient_sub distinctAB atAB
    have coefficient : -2 * ((-2 : ℝ) - -2 * (k - 1)) = 4 * (2 - k) := by ring
    simpa only [centralB, abB, sub_zero, coefficient] using jump
  have jumpCA : central.gradient - branchCA.gradient =
      (-4 * (2 * k - 1) / dot (A - C) (A - C)) • (A - C) := by
    have jump := spoke_gradient_sub distinctCA atCA
    have coefficient : -2 * (2 * k - -2 * (k - 1)) = -4 * (2 * k - 1) := by ring
    simpa only [centralC, caC, coefficient] using jump
  have jumpBV : branchBC.gradient - remoteB.gradient = (-4 * k / R) • V := by
    have jump := spoke_gradient_sub distinctBV atBV
    have coefficient : -2 * (2 * k) = -4 * k := by ring
    simpa only [bcB, apexB, sub_zero, coefficient] using jump
  have jumpCV : branchBC.gradient - remoteC.gradient = (4 / S) • (V - C) := by
    have jump := spoke_gradient_sub distinctCV atCV
    have coefficient : (-2 : ℝ) * (-2) = 4 := by norm_num
    simpa only [bcC, apexC, sub_zero, coefficient] using jump
  have jumpBU : branchAB.gradient - remoteB.gradient = (4 * (k - 1) / R) • U := by
    have jump := spoke_gradient_sub distinctBU atBU
    have coefficient : -2 * (-2 * (k - 1)) = 4 * (k - 1) := by ring
    simpa only [abB, apexB, sub_zero, lengthB, coefficient] using jump
  have jumpCW : branchCA.gradient - remoteC.gradient = (4 * (k - 1) / S) • (W - C) := by
    have jump := spoke_gradient_sub distinctCW atCW
    have coefficient : -2 * (-2 * (k - 1)) = 4 * (k - 1) := by ring
    simpa only [caC, apexC, sub_zero, lengthC, coefficient] using jump
  have scaledB : (4 * (k - 1) / R) • U = (4 : ℝ) • allEvenJoinVectorB k A V := calc
    _ = branchAB.gradient - remoteB.gradient := jumpBU.symm
    _ = central.gradient - branchBC.gradient + (branchBC.gradient - remoteB.gradient) -
        (central.gradient - branchAB.gradient) := by abel
    _ = _ := by
      rw [centralJump, jumpBV, jumpAB]
      apply Prod.ext <;>
        simp only [allEvenJoinVectorB, joinVector, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
  have scaledC : (4 * (k - 1) / S) • (W - C) = (4 : ℝ) • allEvenJoinVectorC k A V := calc
    _ = branchCA.gradient - remoteC.gradient := jumpCW.symm
    _ = central.gradient - branchBC.gradient + (branchBC.gradient - remoteC.gradient) -
        (central.gradient - branchCA.gradient) := by abel
    _ = _ := by
      rw [centralJump, jumpCV, jumpCA]
      apply Prod.ext <;>
        simp only [allEvenJoinVectorC, joinVector, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
  exact all_even_joins_coincide centralHeight altitude opposite active centralLine
    (join_eq_of_scaled Rne active' scaledB) (join_eq_of_scaled Sne active' scaledC) lengthB lengthC

/-- At `k = 1` the source amplitude is zero. The four endpoint triples and
all seven seam matches can then hold with positive faces and distinct joins. -/
theorem inactive_source_counterexample :
    let A : Point := (1/2, 1/2)
    let B : Point := (0, 0)
    let U : Point := (-1, -1/2)
    let V : Point := (1/2, -1/2)
    let W : Point := (2, -1/2)
    let central : PlaneAffine := ⟨(4, 0), -2⟩
    let branchAB : PlaneAffine := ⟨(0, -4), 0⟩
    let branchBC : PlaneAffine := ⟨(-4, 0), 2⟩
    let branchCA : PlaneAffine := ⟨(0, 4), 0⟩
    let remoteB := branchAB
    let remoteC := branchCA
    0 < det (B - A) (C - A) ∧ 0 < det (U - A) (B - A) ∧
    0 < det (V - B) (C - B) ∧ 0 < det (W - C) (A - C) ∧
    central.value A = 0 ∧ central.value B = -2 ∧ central.value C = 2 ∧
    branchAB.value A = -2 ∧ branchAB.value B = 0 ∧ branchAB.value U = 2 ∧
    branchBC.value B = 2 ∧ branchBC.value C = -2 ∧ branchBC.value V = 0 ∧
    branchCA.value C = 0 ∧ branchCA.value A = 2 ∧ branchCA.value W = -2 ∧
    remoteB.value B = 0 ∧ remoteC.value C = 0 ∧
    SpokeMatch central branchAB B A ∧ SpokeMatch central branchBC B C ∧
    SpokeMatch central branchCA C A ∧ SpokeMatch branchAB remoteB B U ∧
    SpokeMatch branchBC remoteB B V ∧ SpokeMatch branchBC remoteC C V ∧
    SpokeMatch branchCA remoteC C W ∧ U ≠ V ∧ W ≠ V ∧ U ≠ W := by
  norm_num [SpokeMatch, PlaneAffine.midpoint, PlaneAffine.value, PlaneAffine.trace_eq_det, det,
    Prod.fst_sub, Prod.snd_sub]

end
end Max.RemeshingScalarRankThreeEven

/-- info: 'Max.RemeshingScalarRankThreeEven.norm_sq_difference_mul_of_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeEven.norm_sq_difference_mul_of_trace

/-- info: 'Max.RemeshingScalarRankThreeEven.projection_pos_of_two_face_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeEven.projection_pos_of_two_face_run

/-- info: 'Max.RemeshingScalarRankThreeEven.diameter_disk_of_remote_traces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeEven.diameter_disk_of_remote_traces

/-- info: 'Max.RemeshingScalarRankThreeEven.diameter_disk_of_two_face_runs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeEven.diameter_disk_of_two_face_runs

/-- info: 'Max.RemeshingScalarRankThreeEven.all_even_joins_coincide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeEven.all_even_joins_coincide

/-- info: 'Max.RemeshingScalarRankThreeEven.all_even_joins_coincide_of_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankThreeEven.all_even_joins_coincide_of_affine
