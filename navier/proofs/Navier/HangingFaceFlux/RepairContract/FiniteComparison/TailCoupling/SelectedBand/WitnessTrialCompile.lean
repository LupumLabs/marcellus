import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessNativeDigits
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessScalarCompile

/-! The original range packet in the dyadic tensor representation used by the replay. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessTrialCompile

open RangeCertificate PhysicalRTk PhysicalRTk.Analytic RectangularSweep
open WitnessFields WitnessTensor WitnessScalarCompile WitnessNativeDigits

/-- Both differentiated bulk axes carry the exact parity-prefix certificate. -/
structure BulkAxes {k : ℕ} {p : NativeFactors k} (r : PackedRows p) where
  left : (c : Fin 5) → Fin (p.rank c) → Axis
  right : (c : Fin 5) → Fin (p.rank c) → Axis
  left_eq : ∀ c t n, n ≤ k+1 → (left c t).value n = derivativeTranspose (p.leftValue c t) n
  right_eq : ∀ c t n, n ≤ k+1 → (right c t).value n = derivativeTranspose (p.rightValue c t) n

theorem bulkAxis_of_check {k : ℕ} (a b : WitnessDigits.Vector) (e : ℕ) (f : Fin (k+1) → ℤ)
    (ha : ∀ j : Fin (k+1), a.at j = f j) (h : transposeCheck a.at b.at k = true) (n : ℕ)
    (hn : n ≤ k+1) : (Axis.ofVector b e).value n = derivativeTranspose (fun j => dyadic e (f j)) n := by
  change dyadic e (b.at n) = _
  rw [transpose_of_check h n (by omega), transpose_value a.at e n hn]
  simp only [ha]

/-- Only the two declared hanging face blocks need an adjoint restriction. -/
structure HalfAxes {k : ℕ} (p : NativeFactors k) where
  atHalf : Bool → Axis
  agrees : ∀ (up : Bool) (i : Fin (k+1)), (atHalf up).value i =
    halfTranspose (some (if up then 1 else 0)) (p.decode.face (if up then 14 else 13)) i

def faceVector {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (f : Fin 15) : WitnessDigits.Vector :=
  r.edges.slice (f.val*(k+1)) (k+1) (by
    rw [r.edgeSize]
    simpa only [Nat.add_one_mul] using Nat.mul_le_mul_right (k+1) f.isLt)

theorem faceVector_at {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (f : Fin 15) (j : Fin (k+1)) :
    (Axis.ofVector (faceVector r f) p.edgeExponent).value j = p.decode.face f j := by
  unfold faceVector
  change dyadic _ ((r.edges.slice _ _ _).at j) = _
  rw [WitnessDigits.Vector.slice_at _ _ _ _ _ j.isLt]
  let i : Fin (15*(k+1)) := ⟨f.val*(k+1)+j.val, by
    have h := Nat.mul_le_mul_right (k+1) f.isLt
    rw [Nat.add_one_mul] at h
    omega⟩
  exact congrArg (dyadic p.edgeExponent) (r.edgeAt i)

def volumeTerms {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (a : BulkAxes r) : Terms Axis :=
  fun c b =>
    let w := multiplierCell (rk c)
    List.ofFn fun t : Fin (p.rank w) => if b then
      ⟨1 / five.hy (rk c), Axis.ofVector (r.left w t) p.factorExponent, a.right w t⟩
      else ⟨1 / five.hx (rk c), a.left w t, Axis.ofVector (r.right w t) p.factorExponent⟩

private theorem eval_volume {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (a : BulkAxes r)
    (c : Cell) (b : Bool) (i j : ℕ) (hi : i < xLength k b) (hj : j < yLength k b) :
    atSlot id (volumeTerms r a c b) i j = pairAt (p.volumePairs c b) i j := by
  cases b
  · have hi : i ≤ k+1 := by simp only [xLength, Bool.false_eq_true, ↓reduceIte] at hi; omega
    have hj : j < k+1 := hj
    simp only [atSlot, volumeTerms, NativeFactors.volumePairs, pairAt, Bool.false_eq_true, ↓reduceIte,
      List.map_ofFn, List.sum_ofFn, Function.comp_apply, id_eq, extendAxis, dif_pos hj]
    apply Finset.sum_congr rfl
    intro t _
    rw [a.left_eq _ _ _ hi]
    have hrat : (Axis.ofVector (r.right (multiplierCell (rk c)) t) p.factorExponent).value j =
        p.rightValue _ t ⟨j,hj⟩ := congrArg (dyadic p.factorExponent) (r.rightAt _ _ ⟨j,hj⟩)
    rw [hrat]
    ring
  · have hj : j ≤ k+1 := by simp only [yLength, ↓reduceIte] at hj; omega
    have hi : i < k+1 := hi
    simp only [atSlot, volumeTerms, NativeFactors.volumePairs, pairAt, ↓reduceIte,
      List.map_ofFn, List.sum_ofFn, Function.comp_apply, id_eq, extendAxis, dif_pos hi]
    apply Finset.sum_congr rfl
    intro t _
    rw [a.right_eq _ _ _ hj]
    have hrat : (Axis.ofVector (r.left (multiplierCell (rk c)) t) p.factorExponent).value i =
        p.leftValue _ t ⟨i,hi⟩ := congrArg (dyadic p.factorExponent) (r.leftAt _ _ ⟨i,hi⟩)
    rw [hrat]
    ring

private def termOnCell (c : Cell) (r : Fin 5) (t : Term Axis) : List (Term Axis) :=
  if r.val = rk c then [t] else []

private def faceTerms (f : NativeEdge) (v u : Axis) (c : Cell) (b : Bool) : List (Term Axis) :=
  match f,b with
  | .normal r .west,false => termOnCell c r ⟨1,endpoint false,v⟩
  | .normal r .east,false => termOnCell c r ⟨1,endpoint true,v⟩
  | .normal r .south,true => termOnCell c r ⟨1,v,endpoint false⟩
  | .normal r .north,true => termOnCell c r ⟨1,v,endpoint true⟩
  | .vertical l r _ _,false => termOnCell c l ⟨1,endpoint true,u⟩ ++ termOnCell c r ⟨-1,endpoint false,v⟩
  | .horizontal l r _,true => termOnCell c l ⟨1,v,endpoint true⟩ ++ termOnCell c r ⟨-1,v,endpoint false⟩
  | _,_ => []

private def adjoint {k : ℕ} {p : NativeFactors k} (a : HalfAxes p) (f : Fin 15) (v : Axis) : Axis :=
  if f = 13 then a.atHalf false else if f = 14 then a.atHalf true else v

private def adjoint_agrees {k : ℕ} {p : NativeFactors k} (a : HalfAxes p) (f : Fin 15) (v : Axis)
    (hv : ∀ j : Fin (k+1), v.value j = p.decode.face f j) :
    match packetEdge f with
    | .vertical _ _ h _ => ∀ j : Fin (k+1), (adjoint a f v).value j = halfTranspose h (p.decode.face f) j
    | _ => True := by
  fin_cases f
  all_goals try trivial
  case «9» =>
    change ∀ j : Fin (k+1), v.value j = halfTranspose none (p.decode.face 9) j
    intro j
    rw [halfTranspose_equal, extendAxis_fin]
    exact hv j
  case «10» =>
    change ∀ j : Fin (k+1), v.value j = halfTranspose none (p.decode.face 10) j
    intro j
    rw [halfTranspose_equal, extendAxis_fin]
    exact hv j
  case «13» => exact a.agrees false
  case «14» => exact a.agrees true

private theorem eval_face {k : ℕ} (f : NativeEdge) (v u : Axis) (q : Fin (k+1) → ℚ)
    (hv : ∀ j : Fin (k+1), v.value j = q j)
    (hu : match f with | .vertical _ _ h _ => ∀ j : Fin (k+1), u.value j = halfTranspose h q j | _ => True)
    (c : Cell) (b : Bool) (i j : ℕ) (hi : i < xLength k b) (hj : j < yLength k b) :
    atSlot id (faceTerms f v u c b) i j = pairAt (f.axisPairs q c b) i j := by
  have vx (h : i < k+1) : v.value i = extendAxis q i := by simpa only [extendAxis, dif_pos h] using hv ⟨i,h⟩
  have vy (h : j < k+1) : v.value j = extendAxis q j := by simpa only [extendAxis, dif_pos h] using hv ⟨j,h⟩
  cases f <;> cases b
  case normal.false r side =>
    have hj : j < k+1 := hj
    cases side <;> by_cases hr : r.val = rk c <;>
      simp [faceTerms, termOnCell, NativeEdge.axisPairs, onCell, hr, atSlot, pairAt, vy hj]
  case normal.true r side =>
    have hi : i < k+1 := hi
    cases side <;> by_cases hr : r.val = rk c <;>
      simp [faceTerms, termOnCell, NativeEdge.axisPairs, onCell, hr, atSlot, pairAt, vx hi]
  case vertical.false l r h hne =>
    have hj : j < k+1 := hj
    have hup : u.value j = halfTranspose h q j := hu ⟨j,hj⟩
    by_cases hl : l.val = rk c <;> by_cases hr : r.val = rk c <;>
      simp [faceTerms, termOnCell, NativeEdge.axisPairs, onCell, hl, hr, atSlot, pairAt, vy hj, hup]
  case horizontal.true l r hne =>
    have hi : i < k+1 := hi
    by_cases hl : l.val = rk c <;> by_cases hr : r.val = rk c <;>
      simp [faceTerms, termOnCell, NativeEdge.axisPairs, onCell, hl, hr, atSlot, pairAt, vx hi, mul_comm]
  all_goals rfl

private def allFaces {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (a : HalfAxes p) : Terms Axis :=
  fun c b => (List.ofFn fun f : Fin 15 =>
    let v := Axis.ofVector (faceVector r f) p.edgeExponent
    faceTerms (packetEdge f) v (adjoint a f v) c b).flatten

private theorem atSlot_flatten (l : List (List (Term Axis))) (i j : ℕ) :
    atSlot id l.flatten i j = (l.map fun t => atSlot id t i j).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [atSlot] at ih ⊢; rw [ih]

private theorem pairAt_flatten (l : List (List AxisPair)) (i j : ℕ) :
    pairAt l.flatten i j = (l.map fun t => pairAt t i j).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [pairAt] at ih ⊢; rw [ih]

private theorem eval_faces {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (a : HalfAxes p)
    (c : Cell) (b : Bool) (i j : ℕ) (hi : i < xLength k b) (hj : j < yLength k b) :
    atSlot id (allFaces r a c b) i j = pairAt (p.facePairs c b) i j := by
  simp only [allFaces, NativeFactors.facePairs, atSlot_flatten, pairAt_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro f _
  exact eval_face _ _ _ _ (faceVector_at r f) (adjoint_agrees a f _ (faceVector_at r f)) c b i j hi hj

def terms {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (a : BulkAxes r) (h : HalfAxes p) : Terms Axis :=
  fun c b => (volumeTerms r a c b ++ allFaces r h c b).map fun t =>
    ⟨t.scale / (if c=0 then 1 else 1/4), oddWeighted t.x, oddWeighted t.y⟩

private theorem at_metric (c : Cell) (us : List (Term Axis)) (i j : ℕ) :
    atSlot id (us.map fun t => ⟨t.scale / (if c=0 then 1 else 1/4), oddWeighted t.x, oddWeighted t.y⟩) i j =
    atSlot id us i j / ((if c=0 then 1 else 1/4) / ((2*(i:ℚ)+1)*(2*(j:ℚ)+1))) := by
  induction us with
  | nil => simp [atSlot]
  | cons t us ih =>
    change t.scale / _ * (oddWeighted t.x).value i * (oddWeighted t.y).value j +
      atSlot id (us.map fun t =>
        ⟨t.scale / (if c=0 then 1 else 1/4), oddWeighted t.x, oddWeighted t.y⟩) i j =
      ((t.scale*t.x.value i*t.y.value j)+atSlot id us i j)/_
    rw [ih, oddWeighted_value, oddWeighted_value]
    by_cases hc : c=0 <;> simp [hc, div_eq_mul_inv] <;> ring

theorem coeff_terms {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (a : BulkAxes r) (h : HalfAxes p) :
    coeff (k := k) id (terms r a h) = pairCoeff p.pairs := by
  have bind (c : Cell) (b : Bool) (i j : ℕ) (hi : i < xLength k b) (hj : j < yLength k b) :
      atSlot id (terms r a h c b) i j = pairAt (p.pairs c b) i j := by
    rw [terms, at_metric, NativeFactors.pairs, inverseMassPairs_at, pairAt_append]
    have split : atSlot id (volumeTerms r a c b ++ allFaces r h c b) i j =
        atSlot id (volumeTerms r a c b) i j + atSlot id (allFaces r h c b) i j := by simp [atSlot]
    rw [split, eval_volume r a c b i j hi hj, eval_faces r h c b i j hi hj]
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩
  · exact bind c false i j i.isLt j.isLt
  · exact bind c true i j i.isLt j.isLt

theorem physical_trial {k : ℕ} {p : NativeFactors k} (r : PackedRows p) (a : BulkAxes r) (h : HalfAxes p) :
    (p.decode.physicalTrial : PatchField) = field (coeff (k := k) id (terms r a h)) := by
  rw [coeff_terms]
  exact p.physicalTrial_pairs

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessTrialCompile
