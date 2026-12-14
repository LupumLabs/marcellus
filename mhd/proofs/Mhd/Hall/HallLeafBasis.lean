import Mhd.Hall.HallJacobi
import Mathlib.LinearAlgebra.Pi

/-! Real phase coordinates for the exact face fields on the unit native Hall grid. -/
namespace Mhd.HallLeafModes
open Mhd.HallAdjoint (Triple dot)
open Mhd.HallAdjoint.Periodic (Field pair)
open Mhd.NativeHallGuide
open Mhd.HallJacobi (Site grid)
noncomputable section

abbrev I := Fin 4 × Fin 2 × Fin 2
abbrev X := I → ℝ
abbrev Axis := Fin 3
abbrev Row := Site × Axis
abbrev Shift := Fin 3 × Fin 3
abbrev Faces := Density Site

def single {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ := Pi.single i 1

def columns {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (a : ι → E) :
    (ι → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ i, x i • a i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

@[simp] theorem columns_single {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]
    [Module ℝ E] (a : ι → E) (i : ι) : columns a (single i) = a i := by
  classical
  simp [columns, single, Pi.single_apply, ite_smul]

theorem coordinate_ext {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    {f g : (ι → ℝ) →ₗ[ℝ] E} (h : ∀ i, f (single i) = g (single i)) : f = g := by
  apply LinearMap.pi_ext
  intro i t
  have eq : Pi.single i t = t • single i := by
    funext j
    simp [single, Pi.single_apply]
  rw [eq, map_smul, map_smul, h]

def atAxis {R : Type*} (u : R × R × R) : Axis → R := ![u.1, u.2.1, u.2.2]
def pack (a : Faces) (r : Row) := atAxis (a r.1) r.2

def unpack : (Row → ℝ) →ₗ[ℝ] Faces where
  toFun x q := (x (q, 0), x (q, 1), x (q, 2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem unpack_pack (a : Faces) : unpack (pack a) = a := rfl

def realize (z : Row → ℤ) : Faces := unpack fun r ↦ (z r : ℝ)

def wave (d : Fin 4) (g : Shift) : Fin 3 := ![g.1, g.2, g.1 + g.2, g.1 - g.2] d
def offset (g : Shift) (q : Site) : Site := (q.1 + g.1, q.2.1 + g.2, q.2.2)

def shift (g : Shift) : Faces →ₗ[ℝ] Faces where
  toFun a q := a (offset g q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def wrap (d : Axis) := ![grid.wraps.x, grid.wraps.y, grid.wraps.z] d
def next (d : Axis) := d + 1

def curlZ (a : Row → ℤ) (r : Row) : ℤ :=
  let j := next r.2
  let k := next j
  (a (wrap j r.1, k) - a (r.1, k)) - (a (wrap k r.1, j) - a (r.1, j))

def currentZ (a : Row → ℤ) (r : Row) : ℤ :=
  let j := next r.2
  let k := next j
  (a (r.1, k) - a ((wrap j).symm r.1, k)) - (a (r.1, j) - a ((wrap k).symm r.1, j))

private def normalZ (a : Row → ℤ) (q : Site) (d : Axis) := a (q,d) + a (wrap d q,d)

-- Eight times the native face-to-edge pairing.
def pairingZ (a : Row → ℤ) (r : Row) : ℤ :=
  let s := (wrap (next r.2)).symm
  let t := (wrap (next (next r.2))).symm
  normalZ a r.1 r.2 + normalZ a (s r.1) r.2 +
    normalZ a (t r.1) r.2 + normalZ a (s (t r.1)) r.2

theorem curl_realize (a : Row → ℤ) : curl grid (realize a) = realize (curlZ a) := by
  funext q
  simp [curl, realize, unpack, curlZ, next, wrap, grid, Field.ofComponents, Field.x, Field.y, Field.z]

theorem current_realize (a : Row → ℤ) : current grid (realize a) = realize (currentZ a) := by
  funext q
  simp [current, realize, unpack, currentZ, next, wrap, grid, Field.ofComponents, Field.x, Field.y,
    Field.z]

theorem pairing_realize (a : Row → ℤ) : (8 : ℝ) • pairing grid (realize a) =
    realize (pairingZ a) := by
  funext q
  simp [pairing, gatherFaces, scatter, realize, unpack, pairingZ, normalZ, next, wrap,
    Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z]
  refine ⟨?_, ?_, ?_⟩ <;> ring

def phase (r : Fin 2) (t : Fin 3) : ℤ :=
  if t.val = r.val then 1 else if t.val = r.val + 1 then -1 else 0

def potentialZ (i : I) (r : Row) : ℤ :=
  let axis : Axis := if i.2.1 = 0 then 2 else if i.1 = 1 then 0 else 1
  if r.2 = axis then phase i.2.2 (wave i.1 (r.1.1,r.1.2.1)) else 0

def faceZ (i : I) := curlZ (potentialZ i)
def face := columns fun i : I ↦ realize (faceZ i)
def potential := columns fun i : I ↦ realize (potentialZ i)
def mass (x y : X) := metricPair grid (face x) (face y)

theorem face_eq_curl (x : X) : face x = curl grid (potential x) := by
  have h : face = (curl grid).comp potential := by
    apply coordinate_ext
    intro i
    simp [face, potential, faceZ, curl_realize]
  exact LinearMap.congr_fun h x

def sibling (i : I) : I := (i.1, i.2.1, i.2.2 + 1)

/-- Numerator of the mass-orthogonal coordinate projection (denominator 54). -/
def dualZ (i : I) (r : Row) : ℤ :=
  (if i.1.val ≥ 2 ∧ i.2.1 = 0 then 1 else 2) * (2 * faceZ i r + faceZ (sibling i) r)

def polIndex (i : I) : Fin 4 := ⟨2*i.2.1.val + i.2.2.val, by omega⟩

-- Four 4-by-4 numerators for the helicity Riesz map, all with denominator 24.
private def qBlock (d : Fin 4) : Fin 4 → Fin 4 → ℤ := ![
  ![![0,0,-4,8], ![0,0,-8,4], ![4,-8,0,0], ![8,-4,0,0]],
  ![![0,0,4,-8], ![0,0,8,-4], ![-4,8,0,0], ![-8,4,0,0]],
  ![![0,0,1,1], ![0,0,-1,2], ![4,-2,0,0], ![2,2,0,0]],
  ![![0,0,-2,1], ![0,0,-1,-1], ![-2,-2,0,0], ![2,-4,0,0]]] d

def qZ (i j : I) : ℤ := if i.1 = j.1 then qBlock i.1 (polIndex i) (polIndex j) else 0
def Q := columns fun i : I ↦ fun j : I ↦ (qZ j i : ℝ) / 24
def shell (i : I) : Bool := i.1.val < 2
def rate (i : I) : ℝ := if shell i then 1/12 else 1/96

def phaseImage (g : Shift) (i : I) : X :=
  let b₀ := single (i.1,i.2.1,0)
  let b₁ := single (i.1,i.2.1,1)
  match wave i.1 g with
  | 0 => single i
  | 1 => if i.2.2 = 0 then -b₀-b₁ else b₀
  | _ => if i.2.2 = 0 then b₁ else -b₀-b₁

def translate (g : Shift) := columns (phaseImage g)
end
end Mhd.HallLeafModes
