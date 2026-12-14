import Max.Whitney.EllipsoidCurlReplay
import Max.Whitney.WhitneyPatchKernelReplay
import Max.Whitney.WhitneyPatchInputReplay

/-! Geometry words computed with captured rational operations in tick coordinates. -/

namespace Max.WhitneyPatchGeometryWords

open AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchKernelReplay
open WhitneyPatchInputReplay (weightQ gradientQ gradientWords barycentricWords absoluteVolumeWords)
open EllipsoidCurlVerifiedChecks (Exact)
open EllipsoidCurlReplay (ReplayVec)

set_option autoImplicit false
set_option maxRecDepth 32768

/-- Decode a comparison value in canonical rational form. -/
def word (q : ℚ) : Option (Exact q) :=
  (Exact.decode (q.num, q.den)).map fun x =>
    x.reindex (by rw [← Rat.divInt_eq_div, Rat.num_divInt_den])

/-- Compare the reduced words with the already certified physical entry. The returned word
is the assembled operand. -/
def identified {q : ℚ} (computed : Option (Exact q)) (expected : ℚ) :
    Option (Exact expected) := do
  let result ← computed
  let equal ← result.same (← word expected)
  return result.reindex equal.down

theorem identified_eq_word {q r : ℚ} (computed : Option (Exact q))
    (success : (identified computed r).isSome) : identified computed r = word r := by
  cases computed with
  | none => simp [identified] at success
  | some actual =>
    cases hw : word r with
    | none => simp [identified, hw] at success
    | some expected =>
      cases hs : actual.same expected with
      | none => simp [identified, hw, hs] at success
      | some equal =>
        have accepted : (actual.same expected).isSome := by simp [hs]
        have equalWords := Exact.word_eq_of_same actual expected accepted
        have equalExact : actual.reindex equal.down = expected := Exact.eq_of_word equalWords
        simp [identified, hw, hs, equalExact]

private def sampleQ (t : Tet) (tail head : Fin 4) (points : Vertices) :
    Fin 4 → Fin 3 → ℚ := fun i k =>
  weightQ t tail (points i) * gradientQ t head k - weightQ t head (points i) * gradientQ t tail k

private theorem sampleQ_eq (t : Tet) (tail head : Fin 4) (points : Vertices) :
    sampleQ t tail head points = (fun i => whitneyQ t tail head (points i)) := by
  funext i k
  exact (whitneyQ_from_determinants t tail head (points i) k).symm

private def samples (t : Tet) (tail head : Fin 4) (points : Vertices) :
    Option (Samples (sampleQ t tail head points)) := do
  let gradients ← gradientWords t
  let barycentric ← barycentricWords t points
  edgeSamples (fun i k => some (gradients i k)) (fun j i => some (barycentric j i)) tail head

private def scaledDetWords (u : Tet) (denominator scale : ℚ) :
    Option (Exact (|signedDetQ u.vertex| / denominator * scale)) := do
  Exact.mul (← absoluteVolumeWords u denominator) (← word scale)

abbrev Ends := Option (Fin 4 × Fin 4)

def pieceEntryQ (tick : ℚ) (u left right : Tet) : Ends → Ends → ℚ
  | some a, some b => tick * pieceWorkQ u left right a.1 a.2 b.1 b.2
  | _, _ => 0

/-- Row and column samples use the same ordered refinement vertices. The target test
column is the left operand of the captured dot kernel. -/
def pieceWords (tick : ℚ) (u left right : Tet) :
    (a b : Ends) → Option (Exact (pieceEntryQ tick u left right a b))
  | some a, some b => do
    let measure ← scaledDetWords u 120 tick
    let out ← pieceDot (← samples left a.1 a.2 u.vertex) (← samples right b.1 b.2 u.vertex) measure
    return out.reindex (by simp only [sampleQ_eq, pieceEntryQ, pieceWorkQ, vertexMoment]; ring)
  | none, _ => some Exact.zero
  | some _, none => some Exact.zero

def curlWords (t : Tet) : (ends : Ends) → (k : Fin 3) →
    Option (Exact (curlColumnQ t ends k))
  | none, _ => some Exact.zero
  | some ab, k => do
    let gradients ← gradientWords t
    let out ← edgeCurl (fun i j => some (gradients i j)) ab.1 ab.2 k
    return out.reindex (by
      have grad (i : Fin 4) : gradientQ t i = (facet t i).normal := by
        funext j
        exact (facet_normal_eq_cofactor t i j).symm
      simp only [grad, curlColumnQ, curlQ, Pi.smul_apply, smul_eq_mul])

def curlWeight (tick : ℚ) (t : Tet) : Option (Exact (volumeQ t / tick)) :=
  (scaledDetWords t 6 (1 / tick)).map fun w =>
    w.reindex (by simp only [volumeQ, div_eq_mul_inv, one_mul])

/-- Apply the signed probe in target edge order. A zero test coefficient skips its term. -/
def combineProbe {n : ℕ} (probe : Fin n → ℚ) {v : Fin n → ℚ} (entries : ReplayVec v) :
    Option (Exact (∑ e, probe e * v e)) :=
  Exact.sum fun e =>
    if h : probe e = 0 then some (Exact.zero.reindex (by simp [h]))
    else do Exact.mul (← word (probe e)) (← entries e)

end Max.WhitneyPatchGeometryWords
