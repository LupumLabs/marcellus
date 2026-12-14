import Max.Remeshing.AffineTetrahedralNative
import Max.Whitney.EllipsoidCurlVerifiedChecks
import Max.Whitney.WhitneyTetrahedralMoments

/-! Ordered lattice inputs and returned words of the captured Whitney geometry producers. -/

namespace Max.WhitneyPatchInputReplay

open Aeneas Aeneas.Std Result
open AffineTetrahedralNative (VertexWords PointWords wordAt decodeVertices)
open AffineTetrahedralOverlap WhitneyTetrahedralMoments
open EllipsoidCurlVerifiedChecks (Exact gcd_replay div_replay)
open EllipsoidCurlWordReplay (Valid value)
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational reduce_words)
open MaxEllipsoidCurlSource.patch_curl.geometry.kernel
open MaxEllipsoidCurlSource.tetrahedral.kernel (oriented_six_volume)

set_option autoImplicit false

private abbrev Grid (n : Usize) := Aeneas.Std.Array (Aeneas.Std.Array Rational n) 4#usize
private abbrev Run {α : Type} (op : Result α) := {r // r = op}

private def tickWord (q : ℚ) : Option I16 :=
  if (q.num : ℚ) = q then
    if h : IScalar.cMin .I16 ≤ q.num ∧ q.num ≤ IScalar.cMax .I16 then some (I16.ofInt q.num h)
    else none
  else none

private def pointWords (q : VecQ) : Option PointWords := do
  return Aeneas.Std.Array.make 3#usize [← tickWord (q 0), ← tickWord (q 1), ← tickWord (q 2)]

private abbrev Packed (v : Vertices) := {words : VertexWords // decodeVertices words = v}

private def vertexWords (v : Vertices) : Option (Packed v) := do
  let raw := Aeneas.Std.Array.make 4#usize
    [← pointWords (v 0), ← pointWords (v 1), ← pointWords (v 2), ← pointWords (v 3)]
  if h : decodeVertices raw = v then some ⟨raw, h⟩ else none

private structure TetInput (v : Vertices) where
  vertices : Packed v
  volume : I64
  exact : (volume.val : ℚ) = signedDetQ v

private def tetrahedron (v : Vertices) : Option (TetInput v) := do
  let raw ← vertexWords v
  let .ok volume := oriented_six_volume raw.val | none
  if h : (volume.val : ℚ) = signedDetQ v then some ⟨raw, volume, h⟩ else none

/-- The geometry uses the magnitude of the returned determinant in each measure word. -/
def absoluteVolumeWords (t : Tet) (d : ℚ) : Option (Exact (|signedDetQ t.vertex| / d)) := do
  let input ← tetrahedron t.vertex
  if hd : (d.num : ℚ) = d then
    let w ← Exact.decode (input.volume.val.natAbs, d.num)
    return w.reindex (by
      change (((input.volume.val.natAbs : ℕ) : ℤ) : ℚ) / (d.num : ℚ) = _
      rw [Int.natCast_natAbs, Int.cast_abs, input.exact, hd])
  else none

private def Represents {n : Usize} (words : Grid n) (q : Fin 4 → Fin n.val → ℚ) : Prop :=
  ∀ i j, Valid (wordAt (wordAt words i) j) ∧ value (wordAt (wordAt words i) j) = q i j

private instance {n : Usize} (words : Grid n) (q : Fin 4 → Fin n.val → ℚ) :
    Decidable (Represents words q) := by
  unfold Represents Valid
  infer_instance

private def verifyGrid {n : Usize} (words : Grid n) (q : Fin 4 → Fin n.val → ℚ) :
    Option (∀ i j, Exact (q i j)) :=
  if h : Represents words q then some fun i j => ⟨wordAt (wordAt words i) j, (h i j).1, (h i j).2⟩
  else none

/-- Replace only the Euclidean normalization loop by its kernel-reducible replay. -/
local macro "replay " t:tactic : tactic => `(tactic| (refine' ⟨_, Eq.symm ?_⟩; swap; $t; rfl))

private def ratioRun (n d : I64) : Run (determinant_ratio n d) := by
  replay simp only [determinant_ratio, Rational.from_word, Rational.reduce, gcd_replay, reduce_words, div_replay]

private theorem ratioStep (n d : I64) : determinant_ratio n d = (ratioRun n d).val :=
  (ratioRun n d).property.symm

def gradientQ (t : Tet) (i : Fin 4) (k : Fin 3) : ℚ :=
  gradientNumeratorQ t i k / signedDetQ t.vertex

def weightQ (t : Tet) (i : Fin 4) (p : VecQ) : ℚ :=
  signedDetQ (Function.update t.vertex i p) / signedDetQ t.vertex

private def gradientsRun (v : VertexWords) (volume : I64) : Run (gradients v volume) := by
  replay simp only [gradients, gradient_ratios, ratioStep]

private def barycentricRun (v : VertexWords) (volume : I64) (p : VertexWords) :
    Run (barycentric v volume p) := by
  replay simp only [barycentric, point_weights, ratioStep]

/-- Validate each native gradient word against the cofactor ratio in its vertex and axis order. -/
def gradientWords (t : Tet) : Option (∀ i k, Exact (gradientQ t i k)) := do
  let input ← tetrahedron t.vertex
  let .ok words := (gradientsRun input.vertices.val input.volume).val | none
  verifyGrid words (gradientQ t)

/-- Keep the native barycentric words in point-then-opposite-vertex order. -/
def barycentricWords (t : Tet) (points : Vertices) :
    Option (∀ j i, Exact (weightQ t i (points j))) := do
  let input ← tetrahedron t.vertex
  let sample ← vertexWords points
  let .ok words := (barycentricRun input.vertices.val input.volume sample.val).val | none
  verifyGrid words (fun j i => weightQ t i (points j))

end Max.WhitneyPatchInputReplay
