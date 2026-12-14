import Mathlib.Data.Erased
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessModal
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessNativeExpansion

/-! Compile the original scalar hierarchy to signed pairs of integer Legendre axes. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessScalarCompile

open Matrix Polynomial RangeCertificate PhysicalRTk PhysicalRTk.Analytic RectangularSweep
open WitnessFields WitnessTensor WitnessModal
section

/-- The packed one-dimensional readers used by the original typed input. Lengths are
checked once per row. Indices in all other proofs refer to the input packet's support. -/
structure PackedRows {w n : ℕ} (p : FactorPacket w n) where
  left : (c : Fin 5) → Fin (p.rank c) → WitnessDigits.Vector
  right : (c : Fin 5) → Fin (p.rank c) → WitnessDigits.Vector
  edges : WitnessDigits.Vector
  leftSize : ∀ c t, (left c t).size = w
  rightSize : ∀ c t, (right c t).size = w
  edgeSize : edges.size = n
  leftAt : ∀ c t (i : Fin w), (left c t).at i = p.left c t i
  rightAt : ∀ c t (i : Fin w), (right c t).at i = p.right c t i
  edgeAt : ∀ i : Fin n, edges.at i = p.edgeNumerators i

/-- The upper and lower callbacks carry both the exact local polynomial and its derivative. -/
abbrev HalfAxes {r : ℕ} (p : SeparatedHierarchy r) := ∀ up : Bool,
  ScalarAxis (tracePull (some (if up then 1 else 0)) (tracePolynomial p.decode.coarse))

/-- Projection to either integer axis bypasses the polynomial equality proof. -/
@[macro_inline] private def rebind {P Q : ℚ[X]} (a : ScalarAxis P) (h : P = Q) : ScalarAxis Q where
  value := a.value
  derivative := a.derivative
  coord i := h ▸ a.coord i
  derivCoord i := h ▸ a.derivCoord i

private def rowAxis {r : ℕ} (v : WitnessDigits.Vector) (e : ℕ) (a : Fin r → ℤ)
    (hs : v.size = r) (ha : ∀ i : Fin r, v.at i = a i) :
    ScalarAxis (tracePolynomial (fun i => dyadic e (a i))) :=
  rebind (ScalarAxis.bubbles v e) (by
    subst r
    congr 1
    funext i
    rw [ha i])

/-- An edge block is a slice of the original offset-binary integer vector. -/
private def PackedRows.edgeAxis {w n : ℕ} {p : FactorPacket w n} (v : PackedRows p)
    (first : ℕ) (h : first+w ≤ n) (a : Fin w → ℤ)
    (ha : ∀ i : Fin w, p.edgeNumerators ⟨first+i.val,by omega⟩ = a i) :
    ScalarAxis (tracePolynomial (fun i => dyadic p.edgeExponent (a i))) :=
  let hw : first+w ≤ v.edges.size := by rw [v.edgeSize]; exact h
  rowAxis (v.edges.slice first w hw) p.edgeExponent a rfl fun i =>
    (v.edges.slice_at first w hw i i.isLt).trans ((v.edgeAt ⟨first+i.val,by omega⟩).trans (ha i))

private noncomputable def hatPoly (high : Bool) : ℚ[X] := if high then X else 1-X

private theorem hat_expansion (high : Bool) : hatPoly high = (1/2 : ℚ) • packetPolynomial 0 +
    (if high then (1/2 : ℚ) else -1/2) • packetPolynomial 1 := by
  cases high <;> apply Polynomial.funext <;> intro x <;>
    simp [hatPoly,packetPolynomial_one,packetPolynomial_zero] <;> ring

/-- The two endpoint hats are stored in degrees zero and one. Their derivatives are signed constants. -/
def hatAxis (high : Bool) : ScalarAxis (hatPoly high) where
  value := ⟨1, fun i => if i=0 then 1 else if i=1 then (if high then 1 else -1) else 0⟩
  derivative := ⟨0, fun i => if i=0 then (if high then 1 else -1) else 0⟩
  coord i := by
    rw [hat_expansion]
    simp only [map_add,map_smul,smul_eq_mul,residualCoordinate_mode,Axis.value]
    cases high <;> by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> simp_all
  derivCoord i := by
    have one (i : ℕ) : residualCoordinate i 1 = if i=0 then 1 else 0 := by
      simpa only [packetPolynomial_zero] using residualCoordinate_mode i 0
    cases high <;> by_cases hi : i=0 <;> simp [hatPoly,Axis.value,one,hi]

/-- The polynomial index is retained in the proof while both integer axes remain executable. -/
structure Atom where
  source : Erased ℚ[X]
  axis : ScalarAxis source.out

noncomputable def Atom.polynomial (a : Atom) : ℚ[X] := a.source.out

@[macro_inline] private def atom {P : ℚ[X]} (a : ScalarAxis P) : Atom :=
  ⟨Erased.mk P, rebind a (Erased.out_mk P).symm⟩
private def hat (b : Bool) : Atom := atom (hatAxis b)
private def scaledHat (b : Bool) (m : ℤ) (e : ℕ) : Atom :=
  atom (P := dyadic e m • hatPoly b) {
    value := Axis.timesDyadic (hatAxis b).value m e
    derivative := Axis.timesDyadic (hatAxis b).derivative m e
    coord := ((hatAxis b).scale m e).coord
    derivCoord := ((hatAxis b).scale m e).derivCoord }
abbrev Product := Atom × Atom

noncomputable def erase (t : Product) : ScalarTerm := (t.1.polynomial,t.2.polynomial)

/-- The signs and physical widths remain in the scalar prefactor of the tensor term.
Every rotation uses the designated value or derivative of the same axis witness. -/
def rotate (c : Cell) (yComponent : Bool) (t : Product) : Term Axis :=
  if yComponent then ⟨-1 / five.hx (rk c),t.1.axis.derivative,t.2.axis.value⟩
  else ⟨1 / five.hy (rk c),t.1.axis.value,t.2.axis.derivative⟩

def compile (A : Cell → List Product) : Terms Axis := fun c b => (A c).map (rotate c b)

private theorem compile_correct (r : ℕ) (A : Cell → List Product) :
    SameFactors r (rotatedPairs (fun c => (A c).map erase)) (tensorPairs id (compile A)) := by
  intro c b
  unfold rotatedPairs tensorPairs compile
  dsimp only
  induction A c with
  | nil => exact .nil
  | cons t ts ih =>
    simp only [List.map_cons]
    apply List.Forall₂.cons _ ih
    intro i _ j _
    cases b with
    | false =>
      change (residualCoordinate i t.1.polynomial / _) * residualCoordinate j t.2.polynomial.derivative =
        ((1/five.hy (rk c)) * t.1.axis.value.value i) * t.2.axis.derivative.value j
      rw [t.1.axis.coord,t.2.axis.derivCoord]
      simp only [Atom.polynomial]
      ring
    | true =>
      change (-(residualCoordinate i t.1.polynomial.derivative) / _) * residualCoordinate j t.2.polynomial =
        ((-1/five.hx (rk c)) * t.1.axis.derivative.value i) * t.2.axis.value.value j
      rw [t.1.axis.derivCoord,t.2.axis.coord]
      simp only [Atom.polynomial]
      ring

/-- Generic signed tensorization without any agreement test on two-dimensional slots. -/
theorem sameFactors_of_erase {r : ℕ} (A : Cell → List Product) (T : Cell → List ScalarTerm)
    (h : ∀ c, (A c).map erase = T c) : SameFactors r (rotatedPairs T) (tensorPairs id (compile A)) := by
  rw [← show (fun c => (A c).map erase) = T from funext h]
  exact compile_correct r A

private theorem blockEnd {n : ℕ} (b : Fin n) (w : ℕ) : b.val*w+w ≤ n*w := by
  simpa [Nat.add_mul] using Nat.mul_le_mul_right w (show b.val+1 ≤ n from b.isLt)

private def sharedIndex {r : ℕ} (b : Fin 5) (i : Fin r) : Fin (5*r+1) :=
  ⟨b.val*r+i.val,by have := blockEnd b r; omega⟩

private def sharedNum {r : ℕ} (p : SeparatedHierarchy r) (b : Fin 5) (i : Fin r) : ℤ :=
  p.edgeNumerators (sharedIndex b i)

private noncomputable def sharedPoly {r : ℕ} (p : SeparatedHierarchy r) (b : Fin 5) : ℚ[X] :=
  tracePolynomial (fun i => dyadic p.edgeExponent (sharedNum p b i))

private structure InteriorAxes {r : ℕ} (p : SeparatedHierarchy r) where
  left : (c : Fin 5) → (t : Fin (p.rank c)) → ScalarAxis (tracePolynomial (fun i => dyadic p.factorExponent (p.leftFactor c t i)))
  right : (c : Fin 5) → (t : Fin (p.rank c)) → ScalarAxis (tracePolynomial (fun i => dyadic p.factorExponent (p.rightFactor c t i)))
  edge : (b : Fin 5) → ScalarAxis (sharedPoly p b)
  half : HalfAxes p

private def streamAxes {r : ℕ} (p : StreamFactors r) (v : PackedRows p) (h : HalfAxes p.decode) : InteriorAxes p.decode where
  left c t := rowAxis (v.left c t) _ _ (v.leftSize c t) (v.leftAt c t)
  right c t := rowAxis (v.right c t) _ _ (v.rightSize c t) (v.rightAt c t)
  edge b := v.edgeAxis (b.val*r) (by have := blockEnd b r; omega) _ (fun _ => rfl)
  half := h

private def gradientAxes {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (h : HalfAxes p.decode.interior) : InteriorAxes p.decode.interior where
  left c t := rowAxis (v.left c t) _ _ (v.leftSize c t) (v.leftAt c t)
  right c t := rowAxis (v.right c t) _ _ (v.rightSize c t) (v.rightAt c t)
  edge b := v.edgeAxis (b.val*r) (by have := blockEnd b r; omega) _ (fun i => by
    have hb := blockEnd b r
    simp [sharedNum,sharedIndex,GradientFactors.decode,show b.val*r+i.val < 5*r by omega])
  half := h

private def bubbleNodes {r : ℕ} {p : SeparatedHierarchy r} (a : InteriorAxes p) (c : Cell) : List Product :=
  List.ofFn fun t : Fin (p.rank (scalarPacketCell c)) => (atom (a.left _ t),atom (a.right _ t))

private theorem bubbleNodes_erase {r : ℕ} {p : SeparatedHierarchy r} (a : InteriorAxes p) (c : Cell) :
    (bubbleNodes a c).map erase = p.bubbleTerms c := by
  simp only [bubbleNodes,List.map_ofFn,SeparatedHierarchy.bubbleTerms]
  simp [Function.comp_def, erase, atom, Atom.polynomial]

private def edgeNodes {r : ℕ} {p : SeparatedHierarchy r} (a : InteriorAxes p) : Cell → List Product :=
  let e (j : Fin 5) := atom (a.edge j)
  let mid (high : Bool) := scaledHat high (p.edgeNumerators (Fin.last _)) p.edgeExponent
  ![[(hat true,e 0)],
    [(hat false,atom (a.half false)),(hat true,e 1),(e 3,hat true),(mid true,hat true)],
    [(hat false,e 1),(e 4,hat true),(mid false,hat true)],
    [(hat false,e 2),(e 4,hat false),(mid false,hat false)],
    [(hat false,atom (a.half true)),(hat true,e 2),(e 3,hat false),(mid true,hat false)]]

private theorem edgeNodes_erase {r : ℕ} {p : SeparatedHierarchy r} (a : InteriorAxes p) (c : Cell) :
    (edgeNodes a c).map erase = interiorTerms p.decode c := by
  fin_cases c <;> simp [edgeNodes, interiorTerms, erase, Atom.polynomial, atom, hat, scaledHat, hatPoly] <;> repeat' constructor

private def interiorNodes {r : ℕ} {p : SeparatedHierarchy r} (a : InteriorAxes p) (c : Cell) : List Product :=
  bubbleNodes a c ++ edgeNodes a c

private theorem interiorNodes_erase {r : ℕ} {p : SeparatedHierarchy r} (a : InteriorAxes p) (c : Cell) :
    (interiorNodes a c).map erase = p.terms c := by
  rw [interiorNodes,List.map_append,bubbleNodes_erase,edgeNodes_erase]
  rfl

/-- Integer-axis tensor terms for an original compressed stream. The only external
axis equalities used are the two restrictions of the coarse trace. -/
def streamTerms {r : ℕ} (p : StreamFactors r) (v : PackedRows p) (h : HalfAxes p.decode) : Terms Axis :=
  compile (interiorNodes (streamAxes p v h))

theorem stream_sameFactors {r : ℕ} (p : StreamFactors r) (v : PackedRows p) (h : HalfAxes p.decode) :
    SameFactors r (rotatedPairs p.decode.terms) (tensorPairs id (streamTerms p v h)) :=
  sameFactors_of_erase _ _ (interiorNodes_erase _)

theorem stream_mem {r : ℕ} (p : StreamFactors r) (v : PackedRows p) (h : HalfAxes p.decode) :
    field (coeff (k := r) id (streamTerms p v h)) ∈ RectangularSweep.RT0Weak.weakKernel :=
  p.tensor_mem _ _ (stream_sameFactors p v h)

private def outerAxis {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (b : Fin 9) :
    ScalarAxis (tracePolynomial (p.decode.exterior b)) := by
  have hb := blockEnd b r
  let head := 5*r+b.val*r
  have hlen : head+r ≤ 14*r+9 := by dsimp [head]; omega
  let a (i : Fin r) : ℤ := p.edgeNumerators ⟨head+i.val,by omega⟩
  apply rebind (v.edgeAxis head hlen a (fun _ => rfl))
  congr 1
  funext i
  change dyadic _ (p.edgeNumerators ⟨5*r+b.val*r+i.val,_⟩) = dyadic _ (p.edgeNumerators ⟨5*r+(b.val*r+i.val),_⟩)
  simp [Nat.add_assoc]

private def outerNode (s : Side) (a : Atom) : Product := match s with
  | .west => (hat false,a) | .east => (hat true,a) | .south => (a,hat false) | .north => (a,hat true)

private def outerNodes {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (c : Cell) : List Product :=
  (freeExteriorLayout c).map fun (i,s) => outerNode s (atom (outerAxis p v i))

private theorem outerNodes_erase {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (c : Cell) :
    (outerNodes p v c).map erase = p.decode.outerTerms c := by
  fin_cases c <;> simp [outerNodes, FreeHierarchy.outerTerms, freeExteriorLayout, outerNode,
    onSide, erase, Atom.polynomial, atom, hat, hatPoly]

private abbrev Weight := ℤ × ℕ

private def quadNodes (a b c d : Weight) : List Product :=
  [(scaledHat false a.1 a.2,hat false),(scaledHat true b.1 b.2,hat false),
   (scaledHat false c.1 c.2,hat true),(scaledHat true d.1 d.2,hat true)]

private theorem quadNodes_erase (a b c d : Weight) : (quadNodes a b c d).map erase =
    vertexTerms (dyadic a.2 a.1) (dyadic b.2 b.1) (dyadic c.2 c.1) (dyadic d.2 d.1) := by
  simp [quadNodes, vertexTerms, erase, Atom.polynomial, atom, hat, scaledHat, hatPoly]

private def cornerWire {r : ℕ} (p : GradientFactors r) (i : Fin 9) : Weight :=
  (p.edgeNumerators ⟨14*r+i.val,by omega⟩,p.edgeExponent)

private def cornerNodes {r : ℕ} (p : GradientFactors r) (c : Cell) : List Product :=
  let v := cornerWire p
  let mid : Weight := ((v 1).1+(v 2).1,p.edgeExponent+1)
  match c.val with
  | 0 => quadNodes (0,0) (v 1) (v 0) (v 2)
  | 1 => quadNodes (v 1) (v 3) mid (v 4)
  | 2 => quadNodes (v 3) (v 6) (v 4) (v 7)
  | 3 => quadNodes (v 4) (v 7) (v 5) (v 8)
  | _ => quadNodes mid (v 4) (v 2) (v 5)

private theorem mid_value (e : ℕ) (a b : ℤ) : dyadic (e+1) (a+b) = (dyadic e a + dyadic e b)/2 := by
  simp only [dyadic,Int.cast_add,pow_succ]
  ring

private theorem cornerNodes_erase {r : ℕ} (p : GradientFactors r) (c : Cell) :
    (cornerNodes p c).map erase = p.decode.cornerTerms c := by
  have cut (i : Fin 9) : dyadic (cornerWire p i).2 (cornerWire p i).1 = p.decode.vertex i := rfl
  have midpoint : dyadic (p.edgeExponent+1) ((cornerWire p 1).1+(cornerWire p 2).1) =
      (p.decode.vertex 1 + p.decode.vertex 2)/2 := mid_value _ _ _
  have zero : dyadic 0 0 = 0 := by norm_num [dyadic]
  fin_cases c <;> simp [cornerNodes,FreeHierarchy.cornerTerms,quadNodes_erase,cut,midpoint,zero]

private def freeNodes {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (h : HalfAxes p.decode.interior) (c : Cell) : List Product :=
  interiorNodes (gradientAxes p v h) c ++ outerNodes p v c ++ cornerNodes p c

private theorem freeNodes_erase {r : ℕ} (p : GradientFactors r) (v : PackedRows p)
    (h : HalfAxes p.decode.interior) (c : Cell) : (freeNodes p v h c).map erase = p.decode.terms c := by
  rw [freeNodes,List.map_append,List.map_append,interiorNodes_erase,outerNodes_erase,cornerNodes_erase]
  rfl

/-- Integer-axis tensor terms of the free scalar. The hanging corner is encoded with the
sum of its two integer endpoint numerators and one additional denominator bit. -/
def gradientTerms {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (h : HalfAxes p.decode.interior) : Terms Axis :=
  compile (freeNodes p v h)

theorem gradient_sameFactors {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (h : HalfAxes p.decode.interior) :
    SameFactors r (rotatedPairs p.decode.terms) (tensorPairs id (gradientTerms p v h)) :=
  sameFactors_of_erase _ _ (freeNodes_erase p v h)

theorem gradient_mem {r : ℕ} (p : GradientFactors r) (v : PackedRows p) (h : HalfAxes p.decode.interior) :
    WitnessConformity.packetGradient r (coeff id (gradientTerms p v h)) ∈ RectangularSweep.RT0Weak.weakKernelᗮ :=
  p.tensor_mem _ _ (gradient_sameFactors p v h)

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessScalarCompile
