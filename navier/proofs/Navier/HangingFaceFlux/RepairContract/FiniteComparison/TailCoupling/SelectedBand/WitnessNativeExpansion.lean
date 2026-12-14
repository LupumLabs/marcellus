import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessExpansion
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessTensor

/-! Scalar and native packet decoding and separated coefficient lists for exact Gram evaluation. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields

open Matrix Finset RangeCertificate PhysicalRTk PhysicalRTk.Analytic RectangularSweep
noncomputable section

/-- Common shape of the frozen integer factorizations. Trial cell labels follow the native
multiplier wire order, while scalar factors use the scalar packet cell order. -/
structure FactorPacket (width edgeSize : ℕ) where
  rank : Fin 5 → ℕ
  left : (c : Fin 5) → Fin (rank c) → Fin width → ℤ
  right : (c : Fin 5) → Fin (rank c) → Fin width → ℤ
  factorExponent : ℕ
  edgeNumerators : Fin edgeSize → ℤ
  edgeExponent : ℕ

abbrev NativeFactors (k : ℕ) := FactorPacket (k+1) (15*(k+1))
abbrev StreamFactors (r : ℕ) := FactorPacket r (5*r+1)
abbrev GradientFactors (r : ℕ) := FactorPacket r (14*r+9)

private def blockOffset {n w : ℕ} (i : Fin n) (j : Fin w) : Fin (n*w) :=
  ⟨i.val*w+j.val, by
    have h := Nat.mul_le_mul_right w (show i.val+1 ≤ n from i.isLt)
    rw [Nat.add_mul,one_mul] at h
    omega⟩

def FactorPacket.leftValue {w e : ℕ} (p : FactorPacket w e) (c : Fin 5) (t : Fin (p.rank c)) (i : Fin w) : ℚ :=
  dyadic p.factorExponent (p.left c t i)

def FactorPacket.rightValue {w e : ℕ} (p : FactorPacket w e) (c : Fin 5) (t : Fin (p.rank c)) (i : Fin w) : ℚ :=
  dyadic p.factorExponent (p.right c t i)

def NativeFactors.decode {k : ℕ} (p : NativeFactors k) : NativePacket k where
  divergence c i j := ∑ t, p.leftValue c t i * p.rightValue c t j
  face f n := dyadic p.edgeExponent (p.edgeNumerators (blockOffset f n))

def StreamFactors.decode {r : ℕ} (p : StreamFactors r) : SeparatedHierarchy r where
  rank := p.rank
  leftFactor := p.left
  rightFactor := p.right
  factorExponent := p.factorExponent
  edgeNumerators := p.edgeNumerators
  edgeExponent := p.edgeExponent

/-- The gradient's five interior edge blocks are immediately followed by exterior edge
blocks. The auxiliary interior vertex is zero. The corner array supplies its scalar coefficient. -/
def GradientFactors.decode {r : ℕ} (p : GradientFactors r) : FreeHierarchy r where
  interior := {
    rank := p.rank, leftFactor := p.left, rightFactor := p.right, factorExponent := p.factorExponent
    edgeExponent := p.edgeExponent
    edgeNumerators := fun i => if h : i.val < 5*r then p.edgeNumerators ⟨i.val,by omega⟩ else 0 }
  exterior b i := dyadic p.edgeExponent (p.edgeNumerators ⟨5*r+(blockOffset b i).val,by have := (blockOffset b i).isLt; omega⟩)
  vertex i := dyadic p.edgeExponent (p.edgeNumerators ⟨14*r+i.val,by omega⟩)

@[simp] theorem GradientFactors.interior_vertex_zero {r : ℕ} (p : GradientFactors r) :
    p.decode.interior.decode.vertex = 0 := by simp [decode,SeparatedHierarchy.decode,dyadic]

theorem GradientFactors.first_exterior {r : ℕ} (p : GradientFactors (r+1)) :
    p.decode.exterior 0 0 = dyadic p.edgeExponent (p.edgeNumerators ⟨5*(r+1),by omega⟩) := by simp [decode,blockOffset]

theorem GradientFactors.last_corner {r : ℕ} (p : GradientFactors r) :
    p.decode.vertex 8 = dyadic p.edgeExponent (p.edgeNumerators (Fin.last (14*r+8))) := rfl

/-- Rational one-axis functions are reused by the integer common-denominator implementation. -/
abbrev ModalAxis := ℕ → ℚ
abbrev AxisPair := ModalAxis × ModalAxis
abbrev AxisPairs := Cell → Bool → List AxisPair

def pairAt (T : List AxisPair) (i j : ℕ) : ℚ := (T.map fun t => t.1 i * t.2 j).sum

def pairCoeff {k : ℕ} (T : AxisPairs) (s : Slot k) : ℚ := match s.2 with
  | .inl (i,j) => pairAt (T s.1 false) i j
  | .inr (i,j) => pairAt (T s.1 true) i j

@[simp] theorem pairAt_append (A B : List AxisPair) (i j : ℕ) : pairAt (A++B) i j = pairAt A i j + pairAt B i j := by
  simp [pairAt]

/-- The scalar rotation uses the same signed pair representation as the classified native
field. The physical cell width can be attached to either one-dimensional factor. -/
def rotatedPairs (T : Cell → List ScalarTerm) (c : Cell) (yComponent : Bool) : List AxisPair :=
  (T c).map fun t => if yComponent then
    ((fun i => -(residualCoordinate i t.1.derivative) / five.hx (rk c)), fun j => residualCoordinate j t.2)
    else ((fun i => residualCoordinate i t.1 / five.hy (rk c)), fun j => residualCoordinate j t.2.derivative)

theorem rotCoeff_pairs (r : ℕ) (T : Cell → List ScalarTerm) : rotCoeff r T = pairCoeff (rotatedPairs T) := by
  funext s
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp only [rotCoeff,pairCoeff,rotatedPairs,pairAt,List.map_map,
    Bool.false_eq_true,if_false,if_true,localRotCoeff] <;>
    apply congrArg List.sum <;> apply List.map_congr_left <;> intro t _ <;> simp only [Function.comp_apply] <;> ring

/-- The square's diagonal inverse mass separates into two Legendre odd factors and inverse area. -/
def inverseMassPairs (c : Cell) (T : List AxisPair) : List AxisPair :=
  T.map fun t => ((fun i => t.1 i * (2*(i : ℚ)+1) / (if c=0 then 1 else 1/4)),
    fun j => t.2 j * (2*(j : ℚ)+1))

theorem inverseMassPairs_at (c : Cell) (T : List AxisPair) (i j : ℕ) :
    pairAt (inverseMassPairs c T) i j = pairAt T i j /
      ((if c=0 then 1 else 1/4) / ((2*(i : ℚ)+1)*(2*(j : ℚ)+1))) := by
  induction T with
  | nil => simp [pairAt,inverseMassPairs]
  | cons t ts ih =>
    change (t.1 i * _ / _)*(t.2 j * _) + pairAt (inverseMassPairs c ts) i j = (t.1 i*t.2 j+pairAt ts i j)/_
    rw [ih,add_div]
    congr 1
    by_cases hc : c=0 <;> simp [hc,div_eq_mul_inv] <;> ring

def extendAxis {d : ℕ} (v : Fin d → ℚ) (n : ℕ) : ℚ := if h : n < d then v ⟨n,h⟩ else 0

@[simp] theorem extendAxis_fin {d : ℕ} (v : Fin d → ℚ) (n : Fin d) : extendAxis v n = v n := by
  simp [extendAxis,n.isLt]

def derivativeTranspose {d : ℕ} (v : Fin d → ℚ) (n : ℕ) : ℚ := ∑ a, v a * (derivativeEntry a n : ℚ)

def halfTranspose {d : ℕ} (half : Option ℕ) (v : Fin d → ℚ) (n : ℕ) : ℚ := ∑ a, v a * pulledMode half a n

def NativeFactors.volumePairs {k : ℕ} (p : NativeFactors k) (c : Cell) (yComponent : Bool) : List AxisPair :=
  let w := multiplierCell (rk c)
  List.ofFn fun t : Fin (p.rank w) => if yComponent then
    (extendAxis (p.leftValue w t),fun j => derivativeTranspose (p.rightValue w t) j / five.hy (rk c))
    else ((fun i => derivativeTranspose (p.leftValue w t) i / five.hx (rk c)),extendAxis (p.rightValue w t))

theorem NativeFactors.volumePairs_at {k : ℕ} (p : NativeFactors k) (s : Slot k) :
    pairCoeff p.volumePairs s = p.decode.volumeSlot s := by
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩ <;>
    simp only [pairCoeff,pairAt,volumePairs,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      Bool.false_eq_true,if_false,if_true,extendAxis_fin,derivativeTranspose,NativePacket.volumeSlot,decode]
  · simp only [Finset.sum_div,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by ring
  · simp only [Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

/-- A single face produces at most two signed products, one in each neighbor. -/
def onCell (c : Cell) (r : Fin 5) (v : AxisPair) : List AxisPair :=
  if r.val = rk c then [v] else []

def NativeEdge.axisPairs {d : ℕ} (f : NativeEdge) (v : Fin d → ℚ) (c : Cell) (yComponent : Bool) : List AxisPair :=
  let p := extendAxis v
  match f,yComponent with
  | .normal r .west,false => onCell c r (fun i => (-1)^i,p)
  | .normal r .east,false => onCell c r (fun _ => 1,p)
  | .normal r .south,true => onCell c r (p,fun j => (-1)^j)
  | .normal r .north,true => onCell c r (p,fun _ => 1)
  | .vertical l r h _,false => onCell c l (fun _ => 1,halfTranspose h v) ++ onCell c r (fun i => -(-1)^i,p)
  | .horizontal b a _,true => onCell c b (p,fun _ => 1) ++ onCell c a (p,fun j => -(-1)^j)
  | _,_ => []

private theorem edge_delta {d : ℕ} (v : Fin d → ℚ) (t : ℚ) (n : Fin d) :
    (∑ a, v a * (t * modalDelta a n)) = t * v n := by simp [modalDelta,Fin.val_inj,mul_ite,mul_comm]

private theorem edge_delta_one {d : ℕ} (v : Fin d → ℚ) (n : Fin d) :
    (∑ a, v a * modalDelta a n) = v n := by simpa using edge_delta v 1 n

/-- On a whole face the transpose passes the tangential vector unchanged, zero-extended
through any enclosing RT tensor cap. -/
@[simp] theorem halfTranspose_equal {d : ℕ} (v : Fin d → ℚ) (j : ℕ) : halfTranspose none v j = extendAxis v j := by
  by_cases hj : j < d
  · simpa [halfTranspose,extendAxis,hj] using edge_delta_one v (⟨j,hj⟩ : Fin d)
  · simp only [halfTranspose,pulledMode_equal,extendAxis,dif_neg hj]
    exact Finset.sum_eq_zero fun i _ => by simp [modalDelta,show i.val ≠ j by omega]

/-- Sum of the selected packet face multiplier against all tangential residual modes,
including the adjoints of both affine restrictions. -/
theorem NativeEdge.axisPairs_at {k : ℕ} (f : NativeEdge) (v : Fin (k+1) → ℚ) (s : Slot k) :
    pairCoeff (f.axisPairs v) s = ∑ n, v n * f.modeEntry s n := by
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩
  all_goals cases f with
    | normal r side =>
      by_cases hc : r.val = rk c <;> cases side <;>
        simp [pairCoeff,axisPairs,onCell,hc,pairAt,modeEntry,slotGate,degrees,componentNumber,
          edge_delta,edge_delta_one,mul_comm]
    | vertical l r h hn =>
      by_cases hl : l.val = rk c <;> by_cases hr : r.val = rk c <;>
        simp [pairCoeff,axisPairs,onCell,hl,hr,pairAt,modeEntry,slotGate,degrees,componentNumber,
          halfTranspose,edge_delta,neg_mul,sub_eq_add_neg]
      all_goals exact False.elim (hn (Fin.ext (hl.trans hr.symm)))
    | horizontal b a hn =>
      by_cases hb : b.val = rk c <;> by_cases ha : a.val = rk c <;>
        simp [pairCoeff,axisPairs,onCell,hb,ha,pairAt,modeEntry,slotGate,degrees,componentNumber,
          edge_delta,edge_delta_one,sub_eq_add_neg,mul_comm]
      all_goals exact False.elim (hn (Fin.ext (hb.trans ha.symm)))

/-- Concatenate every contributing face block in positional packet order. -/
def NativeFactors.facePairs {k : ℕ} (p : NativeFactors k) (c : Cell) (yComponent : Bool) : List AxisPair :=
  (List.ofFn fun f : Fin 15 => (packetEdge f).axisPairs (p.decode.face f) c yComponent).flatten

private theorem pairAt_flatten (T : List (List AxisPair)) (i j : ℕ) :
    pairAt T.flatten i j = (T.map fun t => pairAt t i j).sum := by
  induction T with
  | nil => rfl
  | cons t ts ih => simp [ih]

private theorem NativeFactors.facePairs_at {k : ℕ} (p : NativeFactors k) (s : Slot k) :
    pairCoeff p.facePairs s = ∑ f : Fin 15, ∑ n, p.decode.face f n * (packetEdge f).modeEntry s n := by
  simp_rw [←NativeEdge.axisPairs_at]
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;>
    simp only [pairCoeff,facePairs,pairAt_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

/-- The native trial as separated axis functions in the same slots as the rounded Gram
checker. The inverse modal mass is applied after the volume and oriented face contributions. -/
def NativeFactors.pairs {k : ℕ} (p : NativeFactors k) (c : Cell) (yComponent : Bool) : List AxisPair :=
  inverseMassPairs c (p.volumePairs c yComponent ++ p.facePairs c yComponent)

theorem NativeFactors.pairCoeff_eq {k : ℕ} (p : NativeFactors k) : pairCoeff p.pairs = p.decode.sparseCoeff := by
  funext s
  rw [p.decode.sparseCoeff_slot,←p.volumePairs_at,←p.facePairs_at]
  rcases s with ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp [pairs,pairCoeff,inverseMassPairs_at,slotMass,degrees]

theorem NativeFactors.physicalTrial_pairs {k : ℕ} (p : NativeFactors k) :
    (p.decode.physicalTrial : PatchField) = field (pairCoeff (k := k) p.pairs) := by
  rw [p.decode.physicalTrial_sparse,p.pairCoeff_eq]

/-- Every raw zero-exterior stream is feasible in its computed separated slots. -/
theorem StreamFactors.pairCoeff_mem {r : ℕ} (p : StreamFactors r) :
    field (pairCoeff (k := r) (rotatedPairs p.decode.terms)) ∈ RectangularSweep.RT0Weak.weakKernel := by
  rw [←rotCoeff_pairs]
  exact p.decode.rotCoeff_mem

/-- Every raw free-exterior scalar generates an actual physical gradient in its computed slots. -/
theorem GradientFactors.pairCoeff_mem {r : ℕ} (p : GradientFactors r) :
    WitnessConformity.packetGradient r (pairCoeff (rotatedPairs p.decode.terms)) ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  rw [←rotCoeff_pairs]
  exact p.decode.gradient_mem

/-- Transfer a signed integer axis bank to rational axis pairs. The signed common
coefficient multiplies the horizontal factor. -/
def tensorPairs {ι : Type*} (axes : ι → WitnessTensor.Axis) (terms : WitnessTensor.Terms ι) : AxisPairs :=
  fun c b => (terms c b).map fun t => ((fun i => t.scale * (axes t.x).value i),(axes t.y).value)

theorem pairCoeff_tensorPairs {ι : Type*} (k : ℕ) (axes : ι → WitnessTensor.Axis) (terms : WitnessTensor.Terms ι) :
    pairCoeff (k := k) (tensorPairs axes terms) = WitnessTensor.coeff axes terms := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp [pairCoeff,WitnessTensor.coeff,tensorPairs,pairAt,WitnessTensor.atSlot,Function.comp_def]

/-- Agreement is required only on the retained rectangular cap. An endpoint or adjoint
axis can have a nonzero continuation outside the range stored in the integer packet. -/
def PairAgreement (nx ny : ℕ) (a b : AxisPair) : Prop :=
  ∀ i < nx, ∀ j < ny, a.1 i * a.2 j = b.1 i * b.2 j

theorem PairAgreement.of_scaled_axes {nx ny : ℕ} {a b : AxisPair} (s t : ℚ) (hst : s*t = 1)
    (hx : ∀ i < nx, a.1 i = s*b.1 i) (hy : ∀ j < ny, a.2 j = t*b.2 j) : PairAgreement nx ny a b := by
  intro i hi j hj
  rw [hx i hi,hy j hj]
  calc
    _ = (s*t)*(b.1 i*b.2 j) := by ring
    _ = _ := by rw [hst,one_mul]

def SameFactors (k : ℕ) (A B : AxisPairs) : Prop := ∀ c b,
  List.Forall₂ (PairAgreement (if b then k+1 else k+2) (if b then k+2 else k+1)) (A c b) (B c b)

private theorem pairAt_congr {nx ny : ℕ} {A B : List AxisPair} (h : List.Forall₂ (PairAgreement nx ny) A B)
    (i : Fin nx) (j : Fin ny) : pairAt A i j = pairAt B i j := by
  induction h with
  | nil => rfl
  | cons h hd ih => exact congrArg₂ (·+·) (h i i.isLt j j.isLt) ih

theorem SameFactors.coeff {k : ℕ} {A B : AxisPairs} (h : SameFactors k A B) :
    pairCoeff (k := k) A = pairCoeff B := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩
  · exact pairAt_congr (h c false) i j
  · exact pairAt_congr (h c true) i j

/-- Axis-by-axis equality on the true cap transfers the physical native trial directly
to the integer bank whose products are used in the certificate energies. -/
theorem NativeFactors.physicalTrial_tensor {ι : Type*} {k : ℕ} (p : NativeFactors k)
    (axes : ι → WitnessTensor.Axis) (terms : WitnessTensor.Terms ι)
    (h : SameFactors k p.pairs (tensorPairs axes terms)) :
    (p.decode.physicalTrial : PatchField) = field (WitnessTensor.coeff (k := k) axes terms) := by
  rw [p.physicalTrial_pairs,h.coeff,pairCoeff_tensorPairs]

theorem StreamFactors.tensor_mem {ι : Type*} {r : ℕ} (p : StreamFactors r)
    (axes : ι → WitnessTensor.Axis) (terms : WitnessTensor.Terms ι)
    (h : SameFactors r (rotatedPairs p.decode.terms) (tensorPairs axes terms)) :
    field (WitnessTensor.coeff (k := r) axes terms) ∈ RectangularSweep.RT0Weak.weakKernel := by
  rw [←pairCoeff_tensorPairs,←h.coeff]
  exact p.pairCoeff_mem

theorem GradientFactors.tensor_mem {ι : Type*} {r : ℕ} (p : GradientFactors r)
    (axes : ι → WitnessTensor.Axis) (terms : WitnessTensor.Terms ι)
    (h : SameFactors r (rotatedPairs p.decode.terms) (tensorPairs axes terms)) :
    WitnessConformity.packetGradient r (WitnessTensor.coeff axes terms) ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  rw [←pairCoeff_tensorPairs,←h.coeff]
  exact p.pairCoeff_mem

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessFields
