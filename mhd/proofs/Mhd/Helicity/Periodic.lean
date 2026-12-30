import Mhd.Generated.PeriodicHelicity
import Mhd.Helicity.SimplicialHelicityAndExtrusion

/-! The three CT face circulations and local Kuhn Whitney reduction. -/

namespace Mhd.PeriodicHelicity

open Aeneas.Std Result Mhd.Generated.PeriodicHelicity
open Mhd.SimplicialHelicityAndExtrusion (whitney3)

set_option autoImplicit false

def integer : Mhd.Generated.PeriodicHelicity.Ring ℤ where
  plus a b := ok (a + b)
  minus a b := ok (a - b)
  times a b := ok (a * b)
  scale a k := ok (a * (k.val : ℤ))

abbrev E := Edges ℤ
abbrev F := Faces ℤ

theorem advance_spec (u v y z : ℤ) :
    advance integer u v y z = ok (u + z, v - y) := by
  simp only [advance, integer, bind_tc_ok]

def circulation (y z : E) : F :=
  ⟨(z.c - z.origin) - (y.b - y.origin), (z.bc - z.b) - (y.bc - y.c)⟩

theorem curl_spec (y z : E) : curl integer y z = ok (circulation y z) := by
  simp only [curl, circulation, integer, bind_tc_ok]

/-- The six face circulations have no net outward flux. -/
theorem closed (x y z : E) :
    (circulation y z).upper - (circulation y z).lower +
    ((circulation z x).upper - (circulation z x).lower) +
    ((circulation x y).upper - (circulation x y).lower) = 0 := by
  unfold circulation
  dsimp only
  ring

/-- Inside each x-line the x-edges vanish. The two transverse
    circulations recover the input. Closure fixes the third increment. -/
theorem interior (u v uy vy uz vz y z yy zy yz zz : ℤ)
    (p py pz : ℤ × ℤ)
    (h : advance integer u v y z = ok p)
    (hy : advance integer uy vy yy zy = ok py)
    (hz : advance integer uz vz yz zz = ok pz) :
    let ax : E := ⟨0,0,0,0⟩
    let ay : E := ⟨u,uz,p.1,pz.1⟩
    let az : E := ⟨v,p.2,vy,py.2⟩
    (circulation az ax).lower = y ∧ (circulation ax ay).lower = z ∧
      (circulation ay az).upper = (circulation ay az).lower - (yy-y) - (zz-z) := by
  rw [advance_spec] at h hy hz
  cases h
  cases hy
  cases hz
  simp only [circulation]
  constructor
  · ring
  constructor <;> ring

/-- The seam offsets close the transverse circulations. -/
theorem seam (x xy xz u v u₀ v₀ y z sy sz : ℤ)
    (hu : u = u₀ + sz) (hv : v = v₀ - sy)
    (hy : xz - x = sy + y) (hz : xy - x = -(sz + z)) :
    let ax : E := ⟨x,xy,xz,0⟩
    let ay : E := ⟨u,0,u₀,0⟩
    let az : E := ⟨v,v₀,0,0⟩
    (circulation az ax).lower = y ∧ (circulation ax ay).lower = z := by
  simp only [circulation]
  omega

def contribution (e : E) (a b c : F) : ℤ :=
  e.origin * (a.lower * 6 + a.upper * 16 + b.upper + c.upper) +
  e.b * ((a.lower + a.upper) * 7 - b.upper - c.lower) +
  e.c * ((a.lower + a.upper) * 7 - b.lower - c.upper) +
  e.bc * (a.lower * 16 + a.upper * 6 + b.lower + c.lower)

theorem pair_spec (e : E) (a b c : F) :
    pair integer e a b c = ok (contribution e a b c) := by
  simp only [pair, integer, bind_tc_ok]
  rfl

private def diag (e : E) : ℤ := 2 * (e.origin + e.bc) + e.b + e.c

private def flip (e : E) : E := ⟨e.origin,e.c,e.b,e.bc⟩

/-- Six times every edge integral. The body diagonal averages all six
    monotone paths and each face diagonal averages its two paths. -/
private def tet (x y z : E) (d : ℤ) : ℤ :=
  whitney3 ![6*x.origin, 3*(x.origin + y.c + y.origin + x.b), d,
    6*y.c, 3*(y.c + z.bc + z.b + y.bc), 6*z.bc]

def kuhn108 (x y z : E) : ℤ :=
  let d := diag x + diag y + diag z
  tet x y z d + tet y z x d + tet z x y d -
    tet (flip x) (flip z) (flip y) d - tet (flip y) (flip x) (flip z) d -
    tet (flip z) (flip y) (flip x) d

def cell72 (x y z : E) : ℤ :=
  let a := circulation y z
  let b := circulation z x
  let c := circulation x y
  contribution x a b c + contribution y b c a + contribution z c a b

set_option maxHeartbeats 1600000 in
/-- Arbitrary edge integrals, without any plane-uniformity assumption. -/
theorem reduction (x y z : E) : 3 * cell72 x y z = 2 * kuhn108 x y z := by
  simp [cell72, circulation, contribution, kuhn108, diag, tet, flip, whitney3]
  ring

/-- Every x-edge away from the last x-slice is zero in this gauge. -/
theorem omit_zero (a b c : F) :
    pair integer ⟨0,0,0,0⟩ a b c = ok 0 := by
  rw [pair_spec]
  simp [contribution]

def evaluate (x y z : E) : Result ℤ := do
  let a ← curl integer y z
  let b ← curl integer z x
  let c ← curl integer x y
  let hx ← pair integer x a b c
  let hy ← pair integer y b c a
  let hz ← pair integer z c a b
  ok (hx + hy + hz)

theorem evaluate_spec (x y z : E) :
    ∃ h, evaluate x y z = ok h ∧ 3 * h = 2 * kuhn108 x y z := by
  refine ⟨cell72 x y z, ?_, reduction x y z⟩
  simp only [evaluate, curl_spec, pair_spec, bind_tc_ok, cell72]

/-- Additivity preserves the normalization over any family of cubes. -/
theorem total {ι : Type} (s : Finset ι) (x y z : ι → E) (h : ι → ℤ)
    (run : ∀ i ∈ s, evaluate (x i) (y i) (z i) = ok (h i)) :
    3 * ∑ i ∈ s, h i = 2 * ∑ i ∈ s, kuhn108 (x i) (y i) (z i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨v, hv, he⟩ := evaluate_spec (x i) (y i) (z i)
  rw [run i hi] at hv
  cases hv
  exact he

end Mhd.PeriodicHelicity
