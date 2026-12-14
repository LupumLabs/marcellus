import Max.Remeshing.RemeshingWhitneyControls
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic

/-! # Whitney fixed-face bypass witness

The fixture is the square fan with the opposite triangle refined at its
centroid. Source data are the vertices, oriented face and PEC-reduced edge
orders, the rational matrices in the report's Whitney fixture, and a candidate
endpoint. The geometry checks below rebuild signed incidence, areas, and
consistent mass entries. The endpoint is admitted by the midpoint residual.
-/

namespace Max.WhitneyReadoutBypass

open Matrix
open RemeshingWhitneyControls (Mat blocks blockDiagonal squaredEnergy)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

abbrev Vertex := Fin 6
abbrev Point := ℚ × ℚ
abbrev Edge := Vertex × Vertex
abbrev Triangle := Fin 3 → Vertex

def vertices : Vertex → Point :=
  ![(0, 0), (1, 0), (1, 1), (0, 1), (1 / 3, 2 / 5), (4 / 9, 4 / 5)]

def coarseFaces : Fin 4 → Triangle :=
  ![![0, 1, 4], ![1, 2, 4], ![2, 3, 4], ![3, 0, 4]]

def fineFaces : Fin 6 → Triangle :=
  ![![0, 1, 4], ![1, 2, 4], ![2, 3, 5], ![3, 4, 5], ![4, 2, 5], ![3, 0, 4]]

def coarseEdges : Fin 4 → Edge := ![(0, 4), (1, 4), (2, 4), (3, 4)]
def fineEdges : Fin 7 → Edge := ![(0, 4), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def coarseInteriorVertices : Fin 1 → Vertex := ![4]
def fineInteriorVertices : Fin 2 → Vertex := ![4, 5]

private def area (t : Triangle) : ℚ :=
  let p := vertices (t 0)
  let q := vertices (t 1)
  let r := vertices (t 2)
  ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) / 2

theorem counterclockwise_areas :
    (∀ i, 0 < area (coarseFaces i)) ∧ (∀ i, 0 < area (fineFaces i)) := by
  decide +kernel

theorem bottom_face_unchanged : coarseFaces 0 = fineFaces 0 ∧ area (fineFaces 0) = 1 / 5 := by
  exact ⟨rfl, by decide +kernel⟩

theorem refined_vertex_centroid :
    (vertices 5).1 = ((vertices 2).1 + (vertices 3).1 + (vertices 4).1) / 3 ∧
    (vertices 5).2 = ((vertices 2).2 + (vertices 3).2 + (vertices 4).2) / 3 := by
  decide +kernel

private def boundarySign (e : Edge) (tail head : Vertex) : ℚ :=
  if (tail, head) = e then 1 else if (head, tail) = e then -1 else 0

private def curlOf {b e : ℕ} (faces : Fin b → Triangle) (edges : Fin e → Edge) : Mat b e :=
  Matrix.of fun i j =>
    let f := faces i
    let d := edges j
    boundarySign d (f 0) (f 1) + boundarySign d (f 1) (f 2) + boundarySign d (f 2) (f 0)

private def gradientOf {e n : ℕ} (edges : Fin e → Edge) (nodes : Fin n → Vertex) : Mat e n :=
  Matrix.of fun i j =>
    (if (edges i).2 = nodes j then 1 else 0) - (if (edges i).1 = nodes j then 1 else 0)

def Cc : Mat 4 4 :=
  !![-1, 1, 0, 0; 0, -1, 1, 0; 0, 0, -1, 1; 1, 0, 0, -1]

def Cf : Mat 6 7 :=
  !![-1, 1, 0, 0, 0, 0, 0;
     0, -1, 1, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 1, 0;
     0, 0, 0, 0, 1, -1, 1;
     0, 0, -1, 1, 0, 0, -1;
     1, 0, 0, 0, -1, 0, 0]

def Dc : Mat 4 1 := !![1; 1; 1; 1]
def Df : Mat 7 2 := !![1, 0; 1, 0; 1, 0; 0, 1; 1, 0; 0, 1; -1, 1]

theorem oriented_incidence :
    Cc = curlOf coarseFaces coarseEdges ∧ Cf = curlOf fineFaces fineEdges ∧
      Dc = gradientOf coarseEdges coarseInteriorVertices ∧
      Df = gradientOf fineEdges fineInteriorVertices := by
  decide +kernel

def Wec : Mat 4 4 :=
  !![5351 / 5400, 239 / 1080, 0, 127 / 450;
     239 / 1080, 857 / 1350, 179 / 1800, 0;
     0, 179 / 1800, 8119 / 16200, 97 / 810;
     127 / 450, 0, 97 / 810, 1541 / 2025]

def Wef : Mat 7 7 :=
  !![5351 / 5400, 239 / 1080, 0, 0, 127 / 450, 0, 0;
     239 / 1080, 857 / 1350, 179 / 1800, 0, 0, 0, 0;
     0, 179 / 1800, 6619 / 16200, -161 / 1215, 0, 0, -7 / 486;
     0, 0, -161 / 1215, 301 / 243, 0, 611 / 1215, 479 / 1215;
     127 / 450, 0, 0, 0, 1166 / 2025, -97 / 2430, -7 / 486;
     0, 0, 0, 611 / 1215, -97 / 2430, 557 / 486, 254 / 1215;
     0, 0, -7 / 486, 479 / 1215, -7 / 486, 254 / 1215, 2653 / 2430]

def Wbc : Mat 4 4 := diagonal ![5, 3, 10 / 3, 6]
def Wbf : Mat 6 6 := diagonal ![5, 3, 10, 10, 10, 6]

private def gradBetween (t : Triangle) (v w : Vertex) : Point :=
  let p := vertices v
  let q := vertices w
  ((p.2 - q.2) / (2 * area t), (q.1 - p.1) / (2 * area t))

private def baryGradient (t : Triangle) (v : Vertex) : Point :=
  if v = t 0 then gradBetween t (t 1) (t 2)
  else if v = t 1 then gradBetween t (t 2) (t 0)
  else if v = t 2 then gradBetween t (t 0) (t 1)
  else (0, 0)

private def onFace (t : Triangle) (v : Vertex) : Prop := v = t 0 ∨ v = t 1 ∨ v = t 2

private instance (t : Triangle) (v : Vertex) : Decidable (onFace t v) := by
  unfold onFace
  infer_instance

private def pointDot (a b : Point) : ℚ := a.1 * b.1 + a.2 * b.2

private def baryMoment (t : Triangle) (a c : Vertex) : ℚ :=
  if onFace t a ∧ onFace t c then (area t) * (if a = c then 2 else 1) / 12 else 0

/-- Integral of the two oriented lowest-order Whitney edge basis fields on one face. -/
private def faceEdgeMass (t : Triangle) (ab cd : Edge) : ℚ :=
  let (a, b) := ab
  let (c, d) := cd
  let grad := baryGradient t
  let mm := baryMoment t
  mm a c * pointDot (grad b) (grad d) - mm a d * pointDot (grad b) (grad c) -
    mm b c * pointDot (grad a) (grad d) + mm b d * pointDot (grad a) (grad c)

private def edgeMassOf {e b : ℕ} (faces : Fin b → Triangle) (edges : Fin e → Edge) : Mat e e :=
  Matrix.of fun i j => FinVec.sum fun k => faceEdgeMass (faces k) (edges i) (edges j)

theorem whitney_mass_assembly :
    Wec = edgeMassOf coarseFaces coarseEdges ∧ Wef = edgeMassOf fineFaces fineEdges ∧
      Wbc = diagonal (fun i => (area (coarseFaces i))⁻¹) ∧
      Wbf = diagonal (fun i => (area (fineFaces i))⁻¹) := by
  decide +kernel

private def baryValue (t : Triangle) (v : Vertex) (p : Point) : ℚ :=
  if onFace t v then
    1 + pointDot (baryGradient t v) (p.1 - (vertices v).1, p.2 - (vertices v).2)
  else 0

private def edgeParent : Fin 7 → Fin 4 := ![0, 0, 1, 2, 2, 2, 2]
private def faceParent : Fin 6 → Fin 4 := ![0, 1, 2, 2, 2, 3]

private def integratedCoarseEdge (i : Fin 7) (j : Fin 4) : ℚ :=
  let t := coarseFaces (edgeParent i)
  let (s, u) := fineEdges i
  let (v, w) := coarseEdges j
  baryValue t v (vertices s) * baryValue t w (vertices u) -
    baryValue t w (vertices s) * baryValue t v (vertices u)

def I0 : Mat 2 1 := !![1; 1 / 3]

def Ie : Mat 7 4 :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 1 / 3, 0;
     0, 0, 0, 1;
     0, 0, 0, 1 / 3;
     0, 0, -1 / 3, -1 / 3]

def Ib : Mat 6 4 :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1 / 3, 0;
     0, 0, 1 / 3, 0;
     0, 0, 1 / 3, 0;
     0, 0, 0, 1]

theorem injection_from_geometry :
    (∀ i j, 0 ≤ baryValue (coarseFaces (edgeParent i))
      (coarseFaces (edgeParent i) j) (vertices (fineEdges i).1) ∧
      0 ≤ baryValue (coarseFaces (edgeParent i))
      (coarseFaces (edgeParent i) j) (vertices (fineEdges i).2)) ∧
    Ie = Matrix.of integratedCoarseEdge ∧
    Ib = Matrix.of (fun i j => if j = faceParent i
      then area (fineFaces i) / area (coarseFaces j) else 0) ∧
    I0 = Matrix.of (fun i j => baryValue (coarseFaces 2) (coarseInteriorVertices j)
      (vertices (fineInteriorVertices i))) := by
  decide +kernel

def Pe : Mat 4 7 :=
  !![1, 0, 1678010021 / 57210346980, 259868329 / 19070115660, 4135625029 / 57210346980,
       -2197746679 / 19070115660, 64595945 / 635670522;
     0, 1, 1556970383 / 57210346980, -1014478133 / 19070115660, 70506367 / 57210346980,
       471985883 / 19070115660, 18083075 / 635670522;
     0, 0, 14512377331 / 19070115660, 1965914579 / 6356705220, -3217732921 / 19070115660,
       625909171 / 6356705220, -86394125 / 211890174;
     0, 0, -1185434299 / 9535057830, -19494101 / 3178352610, 7105706929 / 9535057830,
       1224422501 / 3178352610, -40164280 / 105945087]

def Pb : Mat 4 6 := !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 1, 1, 0; 0, 0, 0, 0, 0, 1]

def Qc : Mat 8 8 := blockDiagonal Wec Wbc
def Qf : Mat 13 13 := blockDiagonal Wef Wbf
def I : Mat 13 8 := blockDiagonal Ie Ib
def P : Mat 8 13 := blockDiagonal Pe Pb

theorem injection_incidence : Df * I0 = Ie * Dc ∧ Cf * Ie = Ib * Cc := by
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

theorem injection_inherited_mass : Iᵀ * Qf * I = Qc := by
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

/-- The public state is the mass projection onto the injected coarse fields. -/
theorem projection_mass_adjoint : Qc * P = Iᵀ * Qf ∧ P * I = 1 := by
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

def Gc : Mat 2 8 := blocks (Dcᵀ * Wec) 0 (0 : Mat 1 4) !![1, 1, 1, 1]
def Gf : Mat 3 13 := blocks (Dfᵀ * Wef) 0 (0 : Mat 1 7) !![1, 1, 1, 1, 1, 1]

theorem projection_invariant_intertwining :
    Gc * P = (!![1, 1 / 3, 0; 0, 0, 1] : Mat 2 3) * Gf := by
  simp only [Gc, Gf]
  simp_rw [← Matrix.mulᵣ_eq]
  decide +kernel

abbrev CoarseState := Fin 8 → ℚ
abbrev FineState := Fin 13 → ℚ

def coarseRead (x : CoarseState) : ℚ := x 4
def fineRead (x : FineState) : ℚ := x 7

theorem projection_keeps_bottom_read (x : FineState) : coarseRead (P *ᵥ x) = fineRead x := by
  have row : P 4 = (Pi.single (7 : Fin 13) 1 : FineState) := by decide +kernel
  change P 4 ⬝ᵥ x = x 7
  rw [row, single_one_dotProduct]

private def electric {e b : ℕ} (x : Fin (e + b) → ℚ) : Fin e → ℚ :=
  fun i => x (Fin.castAdd b i)

private def magnetic {e b : ℕ} (x : Fin (e + b) → ℚ) : Fin b → ℚ :=
  fun i => x (Fin.natAdd e i)

/-- Rational mass-form Ampère and Faraday residuals for a source-free midpoint step. -/
def Midpoint {e b : ℕ} (Me : Mat e e) (Mb : Mat b b) (C : Mat b e)
    (h : ℚ) (x y : Fin (e + b) → ℚ) : Prop :=
  Me *ᵥ (electric y - electric x) =
    (h / 2) • ((Cᵀ * Mb) *ᵥ (magnetic y + magnetic x)) ∧
  magnetic y - magnetic x = (-(h / 2)) • (C *ᵥ (electric y + electric x))

def stepDuration : ℚ := 1 / 10

def z : FineState := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1 / 5, -1 / 5, 0, 0]

/-- Candidate endpoint from the exact source fixture, checked by the residual below. -/
def endpoint : FineState :=
  ![86339072193489036 / 1026669802960252129,
    -13295484446986692 / 1026669802960252129,
    -14482655990106156 / 146667114708607447,
    -302021617023166491 / 1026669802960252129,
    -318663249351431364 / 1026669802960252129,
    67203978656248575 / 146667114708607447,
    -154101786674961483 / 1026669802960252129,
    24908639160118932 / 5133349014801260645,
    4404155374187820 / 1026669802960252129,
    166711487211205100 / 1026669802960252129,
    -790871581305218911 / 5133349014801260645,
    11635309604365479 / 5133349014801260645,
    -2892873725320860 / 146667114708607447]

def signedFlux : ℚ := 24908639160118932 / 5133349014801260645

theorem bypass_midpoint :
    Midpoint Wef Wbf Cf stepDuration z endpoint ∧
      Midpoint Wef Wbf Cf stepDuration (-z) (-endpoint) := by
  unfold Midpoint
  simp_rw [← Matrix.mulᵣ_eq, ← Matrix.mulVecᵣ_eq]
  decide +kernel

private def fineSchur : Mat 7 7 :=
  Wef + (stepDuration / 2) ^ 2 • ((Cfᵀ * Wbf) * Cf)

private theorem fine_schur_det : fineSchur.det ≠ 0 := by
  have exactRows : ∀ i : Fin 7,
      (FinVec.sum fun j => if j = i then 0 else |fineSchur i j|) < |fineSchur i i| := by
    simp only [fineSchur]
    simp_rw [← Matrix.mulᵣ_eq]
    decide +kernel
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have row := exactRows i
  rw [FinVec.sum_eq] at row
  simp only [← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs, ← Rat.cast_sum, Rat.cast_lt]
  rw [← Finset.filter_ne', Finset.sum_filter]
  simpa only [ite_not] using row

/-- The checked residual defines a unique endpoint in the original fine coordinates. -/
theorem fine_midpoint_unique {x y y' : FineState}
    (left : Midpoint Wef Wbf Cf stepDuration x y)
    (right : Midpoint Wef Wbf Cf stepDuration x y') : y = y' := by
  let e := electric (e := 7) (b := 6)
  let b := magnetic (e := 7) (b := 6)
  let h := stepDuration / 2
  have mag : b y - b y' = -h • (Cf *ᵥ (e y - e y')) := by
    have eq := congrArg₂ (· - ·) left.2 right.2
    change (b y - b x) - (b y' - b x) =
      -h • (Cf *ᵥ (e y + e x)) - -h • (Cf *ᵥ (e y' + e x)) at eq
    have cancelE : (e y + e x) - (e y' + e x) = e y - e y' := by abel
    have cancelB : (b y - b x) - (b y' - b x) = b y - b y' := by abel
    simpa only [← smul_sub, ← mulVec_sub, cancelE, cancelB] using eq
  have elec : Wef *ᵥ (e y - e y') = h • ((Cfᵀ * Wbf) *ᵥ (b y - b y')) := by
    have eq := congrArg₂ (· - ·) left.1 right.1
    change
      (Wef *ᵥ (e y - e x)) - (Wef *ᵥ (e y' - e x)) =
        h • ((Cfᵀ * Wbf) *ᵥ (b y + b x)) - h • ((Cfᵀ * Wbf) *ᵥ (b y' + b x)) at eq
    have cancelE : (e y - e x) - (e y' - e x) = e y - e y' := by abel
    have cancelB : (b y + b x) - (b y' + b x) = b y - b y' := by abel
    simpa only [← smul_sub, ← mulVec_sub, cancelE, cancelB] using eq
  have kernel : fineSchur *ᵥ (e y - e y') = 0 := by
    rw [fineSchur, add_mulVec, smul_mulVec, elec, mag, mulVec_smul, mulVec_mulVec, smul_smul,
      show h * -h = -(h ^ 2) by ring, neg_smul]
    exact neg_add_cancel _
  have injective : Function.Injective fineSchur.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det fineSchur).mpr (isUnit_iff_ne_zero.mpr fine_schur_det))
  have sameE : e y = e y' := sub_eq_zero.mp (injective (kernel.trans (mulVec_zero _).symm))
  have sameB : b y = b y' := by simpa only [sameE, sub_self, mulVec_zero, smul_zero, sub_eq_zero] using mag
  funext i
  exact Fin.addCases (m := 7) (n := 6) (motive := fun j => y j = y' j)
    (fun j => congrFun sameE j) (fun j => congrFun sameB j) i

theorem bypass_on_invariant_fiber :
    Gf *ᵥ z = 0 ∧ Gf *ᵥ (-z) = 0 ∧
      Gf *ᵥ endpoint = 0 ∧ Gf *ᵥ (-endpoint) = 0 := by
  simp only [Gf]
  simp_rw [← Matrix.mulᵣ_eq, ← Matrix.mulVecᵣ_eq]
  decide +kernel

theorem hidden_initial_data :
    P *ᵥ z = 0 ∧ P *ᵥ (-z) = 0 ∧
      fineRead z = 0 ∧ fineRead (-z) = 0 ∧
      squaredEnergy Qf z = 4 / 5 ∧ squaredEnergy Qf (-z) = 4 / 5 := by
  simp only [squaredEnergy]
  simp_rw [← Matrix.mulVecᵣ_eq, ← dotProductᵣ_eq]
  decide +kernel

theorem bypass_signed_reads :
    fineRead endpoint = signedFlux ∧ fineRead (-endpoint) = -signedFlux ∧ 0 < signedFlux := by
  decide +kernel

structure PublicReceipt where
  coarse : CoarseState
  squaredEnergy : ℚ
  initialRead : ℚ
  invariants : Fin 3 → ℚ
  duration : ℚ

def receipt (x : FineState) : PublicReceipt :=
  ⟨P *ᵥ x, squaredEnergy Qf x, fineRead x, Gf *ᵥ x, stepDuration⟩

theorem same_public_receipt : receipt z = receipt (-z) := by
  simp only [receipt, hidden_initial_data.1, hidden_initial_data.2.1,
    hidden_initial_data.2.2.1, hidden_initial_data.2.2.2.1,
    hidden_initial_data.2.2.2.2.1, hidden_initial_data.2.2.2.2.2,
    bypass_on_invariant_fiber.1, bypass_on_invariant_fiber.2.1]

/-- After an actual projection, every common coarse continuation sees equal states. -/
theorem projection_first_equal (advance : CoarseState → CoarseState) :
    coarseRead (advance (P *ᵥ z)) = coarseRead (advance (P *ᵥ (-z))) := by
  rw [hidden_initial_data.1, hidden_initial_data.2.1]

theorem projected_zero_midpoint :
    Midpoint Wec Wbc Cc stepDuration (P *ᵥ z) 0 ∧
      Midpoint Wec Wbc Cc stepDuration (P *ᵥ (-z)) 0 := by
  rw [hidden_initial_data.1, hidden_initial_data.2.1]
  unfold Midpoint
  simp_rw [← Matrix.mulᵣ_eq, ← Matrix.mulVecᵣ_eq]
  decide +kernel

/-- A common receipt, even with energy, initial read and invariants, has minimax
absolute flux error at least the displayed strictly positive bypass amplitude. -/
theorem zero_extra_error_bound (decode : PublicReceipt → ℚ) :
    signedFlux ≤ max (|decode (receipt z) - fineRead endpoint|)
      (|decode (receipt (-z)) - fineRead (-endpoint)|) := by
  by_contra! small
  have first := (le_max_left _ _).trans_lt small
  have second := (le_max_right _ _).trans_lt small
  rw [bypass_signed_reads.1, abs_lt] at first
  rw [← same_public_receipt, bypass_signed_reads.2.1, abs_lt] at second
  linarith

theorem no_zero_extra_exact_decoder :
    ¬ ∃ decode : PublicReceipt → ℚ,
      decode (receipt z) = fineRead endpoint ∧
        decode (receipt (-z)) = fineRead (-endpoint) := by
  rintro ⟨decode, hp, hm⟩
  have bound := zero_extra_error_bound decode
  simp only [hp, hm, sub_self, abs_zero, max_self] at bound
  exact (not_lt_of_ge bound) bypass_signed_reads.2.2

end Max.WhitneyReadoutBypass
