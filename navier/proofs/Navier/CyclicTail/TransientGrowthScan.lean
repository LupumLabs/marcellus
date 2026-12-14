import Navier.CyclicTail.RayleighScan

/-!
# An integer upper bound for the speed of the Rayleigh witness

After cancelling the input denominator we add all six incoming vectors.
Subtracting any multiple of the output wave leaves its projection unchanged.
Choose a nearby integer multiple so a sum of integer squares nearly attains
the projected norm. The sum includes every exit through the radius-seven halo.
-/

namespace Navier.CyclicTail.Rayleigh.Speed

set_option autoImplicit false

def incoming (k : Wave) (j : Fin 3) (s : Bool) : Wave :=
  let u := velocity (neighbor k j s)
  fun i => sign s * k (j+1) * u i + if i = j+1 then u j else 0

def raw (k : Wave) : Wave :=
  let pair := fun j => incoming k j true + incoming k j false
  pair 0 + pair 1 + pair 2

def remove (k : Wave) : ℤ :=
  (dot (raw k) k + dot k k / 2) / dot k k

def residual (k : Wave) : Wave := fun i => raw k i - remove k * k i

def row (k : Wave) : ℤ :=
  if 2 < radius k then dot (residual k) (residual k) else 0

private def site (x y z : ℕ) : Wave := ![(x : ℤ)-7, (y : ℤ)-7, (z : ℤ)-7]

private def subtotal (f : ℕ → ℤ) := ((List.range 15).map f).sum

private def plane (x : ℕ) := subtotal fun y => subtotal fun z => row (site x y z)

private def expected : ℕ → ℤ
  | 0 | 14 => 5904
  | 1 | 13 => 1676876
  | 2 | 12 => 136502430
  | 3 | 11 => 4161902530
  | 4 | 10 => 57579135566
  | 5 | 9 => 10973878870
  | 6 | 8 => 59873260120
  | 7 => 85188041872
  | _ => 0

set_option maxHeartbeats 8000000 in
private theorem planes (x : ℕ) (hx : x < 15) : plane x = expected x := by
  interval_cases x <;> decide +kernel

private def index : ℕ × ℕ × ℕ ↪ Wave where
  toFun p := site p.1 p.2.1 p.2.2
  inj' := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
    have hx := congrFun h 0
    have hy := congrFun h 1
    have hz := congrFun h 2
    simp [site] at hx hy hz
    exact Prod.ext hx (Prod.ext hy hz)

def halo : Finset Wave :=
  (Finset.range 15 ×ˢ (Finset.range 15 ×ˢ Finset.range 15)).map index

theorem mem_halo {k : Wave} (h : radius k ≤ 7) : k ∈ halo := by
  let n := fun i => (k i + 7).toNat
  simp only [radius, max_le_iff] at h
  apply Finset.mem_map.mpr
  refine ⟨(n 0, n 1, n 2), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, n]
    omega
  · funext i
    change site (n 0) (n 1) (n 2) i = k i
    fin_cases i <;> simp [site, n] <;> omega

private theorem subtotal_eq (f : ℕ → ℤ) :
    subtotal f = ∑ x ∈ Finset.range 15, f x := by
  rw [← List.toFinset_range, List.sum_toFinset f List.nodup_range]
  rfl

theorem total : ∑ k ∈ halo, row k = 350640766464 := by
  simp only [halo, Finset.sum_map, Finset.sum_product]
  calc
    _ = ∑ x ∈ Finset.range 15, plane x := by simp only [plane, subtotal_eq]; rfl
    _ = ∑ x ∈ Finset.range 15, expected x := Finset.sum_congr rfl fun x hx =>
      planes x (Finset.mem_range.mp hx)
    _ = _ := by rw [← subtotal_eq]; decide +kernel

end Navier.CyclicTail.Rayleigh.Speed

/-- info: 'Navier.CyclicTail.Rayleigh.Speed.total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Rayleigh.Speed.total
