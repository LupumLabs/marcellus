import Max.Remeshing.RemeshingWhitneySharpHaloStripGain

/-! # Original Whitney energy of a capped strip potential

On closed triangle cochains the third oriented edge equals the negative sum of
the first two. No lumping or edge renormalization is used. The symmetric vertex
traces have an exact sum-of-squares energy with an explicit cost at the left cap.
-/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Matrix
open RemeshingWhitneyControls (Mat realMat realVec)
open LinearMap (BilinForm)

set_option autoImplicit false

/-- Two-coordinate Gram triples on each closed triangle, in its original cyclic directions. -/
def closedGram : Shape → Fin 3 → ℚ
  | .leftLower => ![134/29,70/29,37/29]
  | .source => ![1,1/2,5/4]
  | .leftUpper => ![134/29,64/29,31/29]
  | .lowerOne => ![3/2,7/2,17/2]
  | .lowerTwo => ![1/2,5/2,21]
  | .upperOne => ![51,5,1]
  | .upperTwo => ![59/4,25/4,11/4]
  | .rightLower => ![137/16,35/8,9/4]
  | .rightMiddle => ![4,2,3/2]
  | .rightUpper => ![137/16,67/16,33/16]
  | .childTop => ![1/2,1/2,5/2]
  | .childBottom => ![1/2,0,2]

private def closedChart : Mat 3 2 := !![1,0;0,1;-1,-1]

private theorem closed_gram_eq (s : Shape) : closedChartᵀ * gram s * closedChart =
    !![closedGram s 0, closedGram s 1; closedGram s 1, closedGram s 2] := by
  cases s <;> decide +kernel

private theorem closed_minors (s : Shape) :
    0 < closedGram s 0 ∧ 0 < closedGram s 0 * closedGram s 2 - closedGram s 1 ^ 2 := by
  cases s <;> decide +kernel

noncomputable section
variable {n : ℕ}

def cellEnergy (x : Coarse n) (c : Cell n) : ℝ :=
  localForm (coarseShape c) (coarseLocal x c) (coarseLocal x c)

theorem cellEnergy_closed (x : Coarse n) (c : Cell n) (hc : curl x c = 0) :
    let v := coarseLocal x c
    let g := realVec (closedGram (coarseShape c))
    cellEnergy x c = g 0*(v 0)^2 + 2*g 1*(v 0)*(v 1) + g 2*(v 1)^2 := by
  let v := coarseLocal x c
  let s := coarseShape c
  have sum : v 0 + v 1 + v 2 = 0 := by simpa [curl, Fin.sum_univ_three, v] using hc
  let w : Fin 2 → ℝ := ![v 0,v 1]
  have chart : v = realMat closedChart *ᵥ w := by
    ext i
    fin_cases i <;> norm_num [closedChart, w, realMat, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_two]
    change v 2 = -v 0 + -v 1
    linarith
  change (realMat (gram s)).toBilin' v v = _
  have pull : (realMat closedChart *ᵥ w) ⬝ᵥ (realMat (gram s) *ᵥ (realMat closedChart *ᵥ w)) =
      w ⬝ᵥ (realMat (closedChartᵀ * gram s * closedChart) *ᵥ w) := by
    rw [RemeshingWhitneyControls.realMat_mul, RemeshingWhitneyControls.realMat_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w,
      show realMat closedChartᵀ = (realMat closedChart)ᵀ from rfl, vecMul_transpose]
  rw [toBilin'_apply', chart, pull, closed_gram_eq]
  norm_num [w, v, s, realMat, realVec, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_two]
  ring

theorem cellEnergy_nonneg {x : Coarse n} (c : Cell n) (hc : curl x c = 0) : 0 ≤ cellEnergy x c := by
  rw [cellEnergy_closed x c hc]
  let g := realVec (closedGram (coarseShape c))
  let v := coarseLocal x c
  have head : 0 < g 0 := Rat.cast_pos.mpr (closed_minors (coarseShape c)).1
  have minor : 0 < g 0*g 2-(g 1)^2 := by
    simpa only [g, realVec, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow] using
      (Rat.cast_pos.mpr (closed_minors (coarseShape c)).2 :
        (0 : ℝ) < ((closedGram (coarseShape c) 0 * closedGram (coarseShape c) 2 -
          closedGram (coarseShape c) 1 ^ 2 : ℚ) : ℝ))
  change 0 ≤ g 0 * (v 0)^2 + 2*g 1*(v 0)*(v 1) + g 2*(v 1)^2
  apply nonneg_of_mul_nonneg_right _ head
  nlinarith only [sq_nonneg (g 0*v 0+g 1*v 1), mul_nonneg minor.le (sq_nonneg (v 1))]

def leftEnergy (x : Coarse n) : ℝ :=
  cellEnergy x none + (cellEnergy x (some (.left true)) + cellEnergy x (some (.left false)))

def columnEnergy (x : Coarse n) (i : Fin n) : ℝ :=
  (cellEnergy x (some (.column i true true)) + cellEnergy x (some (.column i true false))) +
    (cellEnergy x (some (.column i false true)) + cellEnergy x (some (.column i false false)))

def rightEnergy (x : Coarse n) : ℝ :=
  (cellEnergy x (some (.right true)) + cellEnergy x (some (.right false))) + cellEnergy x (some .tip)

private def classify (n : ℕ) : (Bool ⊕ (Fin n × Bool × Bool) ⊕ Bool ⊕ Unit) ≃ Ordinary n where
  toFun
    | .inl t => .left t
    | .inr (.inl (i,t,f)) => .column i t f
    | .inr (.inr (.inl t)) => .right t
    | .inr (.inr (.inr _)) => .tip
  invFun
    | .left t => .inl t
    | .column i t f => .inr (.inl (i,t,f))
    | .right t => .inr (.inr (.inl t))
    | .tip => .inr (.inr (.inr ()))
  left_inv := by rintro (t | ⟨i,t,f⟩ | t | ⟨⟩) <;> rfl
  right_inv := by rintro (t | ⟨i,t,f⟩ | t | _) <;> rfl

theorem energy_partition (x : Coarse n) :
    coarseMass n x x = leftEnergy x + (∑ i, columnEnergy x i) + rightEnergy x := by
  rw [coarseMass_apply]
  change ∑ c, cellEnergy x c = _
  rw [Fintype.sum_option, ← Equiv.sum_comp (classify n) (fun c => cellEnergy x (some c))]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
    classify, Equiv.coe_fn_mk, leftEnergy, columnEnergy, rightEnergy]
  ring

/-- Two equal top/bottom vertex traces per column and a zero middle trace.
The right cap continues the last trace by the physical factor −1/2. -/
def tracePotential (n : ℕ) (w : ℕ → ℝ) (l : ℝ) : Vertex n → ℝ
  | .line i h => if h = 1 then 0 else w i.val
  | .left _ | .midpoint => l
  | .right _ => -(1/2)*w n

def traceField (n : ℕ) (w : ℕ → ℝ) (l : ℝ) : Coarse n := gradient (tracePotential n w l)

private theorem cell_trace (w : ℕ → ℝ) (l : ℝ) (c : Cell n) :
    let u := tracePotential n w l
    let v := coarseVertices c
    let a := u (v 1) - u (v 0)
    let b := u (v 2) - u (v 1)
    let g := realVec (closedGram (coarseShape c))
    cellEnergy (traceField n w l) c = g 0*a^2 + 2*g 1*a*b + g 2*b^2 := by
  dsimp only
  rw [cellEnergy_closed (traceField n w l) c (curl_gradient _ c)]
  simp only [traceField, local_gradient]
  rfl

theorem left_trace (w : ℕ → ℝ) (l : ℝ) : leftEnergy (traceField n w l) =
    (91*l^2+132*l*w 0+74*(w 0)^2)/29 := by
  norm_num [leftEnergy, cell_trace, coarseVertices, ordinaryVertices, tracePotential,
    realVec, closedGram, coarseShape, shape, Matrix.cons_val_two, Fin.ext_iff]
  ring

theorem column_trace (w : ℕ → ℝ) (l : ℝ) (i : Fin n) : columnEnergy (traceField n w l) i =
    2*((w i.val)^2 - (w (i.val+1))^2) + 11*(w (i.val+1) + w i.val/2)^2 := by
  norm_num [columnEnergy, cell_trace, coarseVertices, ordinaryVertices, tracePotential,
    realVec, closedGram, coarseShape, shape, Matrix.cons_val_two, Fin.val_succ, Fin.ext_iff]
  ring

theorem right_trace (w : ℕ → ℝ) (l : ℝ) : rightEnergy (traceField n w l) = 2*(w n)^2 := by
  norm_num [rightEnergy, cell_trace, coarseVertices, ordinaryVertices, tracePotential,
    realVec, closedGram, coarseShape, shape, Matrix.cons_val_two, Fin.ext_iff]
  ring

theorem telescope_weights (f : ℕ → ℝ) :
    ∑ i : Fin n, (f i.val - f (i.val+1)) = f 0 - f n := by
  have eq := (Fin.sum_univ_castSucc (fun i : Fin (n+1) => f i.val)).symm.trans
    (Fin.sum_univ_succ (fun i : Fin (n+1) => f i.val))
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at eq
  rw [Finset.sum_sub_distrib]
  linarith

/-- Each defect in the geometric continuation costs exactly eleven times its square. -/
theorem trace_energy (w : ℕ → ℝ) (l : ℝ) : coarseMass n (traceField n w l) (traceField n w l) =
    (91*l^2+132*l*w 0+132*(w 0)^2)/29 +
      11 * ∑ i : Fin n, (w (i.val+1)+w i.val/2)^2 := by
  rw [energy_partition, left_trace, right_trace]
  simp only [column_trace, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [telescope_weights (fun j => (w j)^2)]
  ring

/-- The exact energy on the full suffix of triangles at or beyond column k. -/
theorem suffix_energy (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if k ≤ i.val then columnEnergy (p n) i else 0) + rightEnergy (p n) =
      2*(amplitude k)^2 := by
  have original : p n = traceField n amplitude (-2*amplitude 0) := by
    apply congrArg gradient
    funext v
    cases v <;> rfl
  rw [original, right_trace]
  have terms (i : Fin n) : (if k ≤ i.val then columnEnergy (traceField n amplitude (-2*amplitude 0)) i else 0) =
      (if k ≤ i.val then 2*(amplitude i.val)^2 else 2*(amplitude k)^2) -
      (if k ≤ i.val+1 then 2*(amplitude (i.val+1))^2 else 2*(amplitude k)^2) := by
    rw [column_trace]
    by_cases he : k ≤ i.val
    · have hs : k ≤ i.val+1 := by omega
      rw [if_pos he, if_pos he, if_pos hs, amplitude_succ]
      ring
    · rw [if_neg he, if_neg he]
      by_cases hs : k ≤ i.val+1
      · rw [if_pos hs, show i.val+1 = k by omega]
        ring
      · rw [if_neg hs, sub_self]
  simp only [terms]
  let f := fun j : ℕ => if k ≤ j then 2*(amplitude j)^2 else 2*(amplitude k)^2
  rw [show (∑ i : Fin n, _) = f 0 - f n from telescope_weights f]
  simp only [f, if_pos hk]
  split_ifs with h
  · have eq : k = 0 := by omega
    rw [eq]
    ring
  · ring

theorem amplitude_square (k : ℕ) : (amplitude k)^2 = 1/(16*4^k) := by
  rw [amplitude, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num [div_pow]
  ring

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.trace_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.trace_energy

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.suffix_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.suffix_energy
