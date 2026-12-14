import Navier.HangingFaceFlux.RepairContract.RectangularSweep

/-! Ring forms for the energy, load and score of a continuous biquadratic weak witness.

The scalar grid has columns `x ∈ [0,1], [1,3/2], [3/2,2]` and rows `y ∈ [0,1/2], [1/2,1]`.
Nodal values sit on the `7 × 5` grid `x ∈ (0,1/2,1,5/4,3/2,7/4,2)`, `y = j/4`. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness

variable {R : Type*} [CommRing R]

/-- `-3 p₀ + 4 p₁ - p₂`, the slope at `0` of the quadratic through `p` at `0, 1/2, 1`
(see `hasDerivAt_quad`). -/
def d0 (p : Fin 3 → R) : R := -3 * p 0 + 4 * p 1 - p 2

/-- `p₀ - 4 p₁ + 3 p₂`, the slope at `1` of the same quadratic. -/
def d1 (p : Fin 3 → R) : R := p 0 - 4 * p 1 + 3 * p 2

/-- The form `pᵀ M q` with `M = [[4, 2, -1], [2, 16, 2], [-1, 2, 4]]`. -/
def mass (p q : Fin 3 → R) : R :=
  p 0 * (4 * q 0 + 2 * q 1 - q 2) + p 1 * (2 * q 0 + 16 * q 1 + 2 * q 2) +
    p 2 * (-q 0 + 2 * q 1 + 4 * q 2)

/-- Node indices of the three scalar columns. -/
def xIdx : Fin 3 → Fin 3 → Fin 7 := ![![0, 1, 2], ![2, 3, 4], ![4, 5, 6]]

/-- Node indices of the two scalar rows. -/
def yIdx : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 2], ![2, 3, 4]]

/-- The `3 × 3` nodal block of rectangle `(a, b)`, so `block c a b k l = c (2a + k) (2b + l)`.
Neighbouring rectangles share their boundary nodes. -/
def block (c : Fin 7 → Fin 5 → R) (a : Fin 3) (b : Fin 2) (k l : Fin 3) : R :=
  c (xIdx a k) (yIdx b l)

theorem xIdx_val (a k : Fin 3) : (xIdx a k : ℕ) = 2 * a + k := by
  fin_cases a <;> fin_cases k <;> rfl

theorem yIdx_val (b : Fin 2) (l : Fin 3) : (yIdx b l : ℕ) = 2 * b + l := by
  fin_cases b <;> fin_cases l <;> rfl

/-- `mass(A, A) + mass(A, B) + mass(B, B)` for the endpoint x-derivatives `A`, `B` of the
columns of a block. -/
def km (p : Fin 3 → Fin 3 → R) : R :=
  mass (fun l => d0 (fun k => p k l)) (fun l => d0 (fun k => p k l)) +
    mass (fun l => d0 (fun k => p k l)) (fun l => d1 (fun k => p k l)) +
    mass (fun l => d1 (fun k => p k l)) (fun l => d1 (fun k => p k l))

/-- The same form for the endpoint y-derivatives of the rows of a block. -/
def mk (p : Fin 3 → Fin 3 → R) : R :=
  mass (fun k => d0 (p k)) (fun k => d0 (p k)) + mass (fun k => d0 (p k)) (fun k => d1 (p k)) +
    mass (fun k => d1 (p k)) (fun k => d1 (p k))

/-- The x-energy weight `2k/h` for width `h` and height `k = 1/2`. -/
def xWeight (a : Fin 3) : R := if a = 0 then 1 else 2

/-- The y-energy weight `2h/k`. -/
def yWeight (a : Fin 3) : R := if a = 0 then 4 else 2

/-- The energy numerator `E`. -/
def energyForm (c : Fin 7 → Fin 5 → R) : R :=
  ∑ a, ∑ b, (xWeight a * km (block c a b) + yWeight a * mk (block c a b))

/-- `X(w, e; u)`. -/
def cross (w e : R) (u : Fin 3 → R) : R :=
  w * (-5 * u 0 + 4 * u 1 + u 2) + e * (-u 0 - 4 * u 1 + 5 * u 2)

/-- `u_k = c_k0 + 4 c_k1 + c_k2`. -/
def rowMeans (p : Fin 3 → Fin 3 → R) (k : Fin 3) : R := p k 0 + 4 * p k 1 + p k 2

/-- `v_l = c_0l + 4 c_1l + c_2l`. -/
def colMeans (p : Fin 3 → Fin 3 → R) (l : Fin 3) : R := p 0 l + 4 * p 1 l + p 2 l

/-- The flux cell containing rectangle `(a, b)` in sweep order. The coarse cell holds both
left rectangles. -/
def cellOf : Fin 3 → Fin 2 → Cell := ![![0, 0], ![1, 4], ![2, 3]]

/-- `s′`: `2s` on the lower coarse half, `s + n` on the upper, `s` on fine cells. -/
def southEnd (a : Fin 3) (b : Fin 2) (s n : R) : R :=
  if a = 0 then (if b = 0 then 2 * s else s + n) else s

/-- `n′`: `s + n` on the lower coarse half, `2n` on the upper, `n` on fine cells. -/
def northEnd (a : Fin 3) (b : Fin 2) (s n : R) : R :=
  if a = 0 then (if b = 0 then s + n else 2 * n) else n

/-- The load numerator `L` against cellwise RT₀ face values `(W, E, S, N)`. -/
def loadForm (W E S N : Cell → R) (c : Fin 7 → Fin 5 → R) : R :=
  ∑ a, ∑ b, (cross (W (cellOf a b)) (E (cellOf a b)) (rowMeans (block c a b)) +
    cross (southEnd a b (S (cellOf a b)) (N (cellOf a b)))
      (northEnd a b (S (cellOf a b)) (N (cellOf a b))) (colMeans (block c a b)))

/-- The score numerator `5L − E`. -/
def scoreForm (W E S N : Cell → R) (c : Fin 7 → Fin 5 → R) : R :=
  5 * loadForm W E S N c - energyForm c

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

private theorem map_d0 (p : Fin 3 → R) : φ (d0 p) = d0 (fun k => φ (p k)) := by
  simp [d0, map_ofNat]

private theorem map_d1 (p : Fin 3 → R) : φ (d1 p) = d1 (fun k => φ (p k)) := by
  simp [d1, map_ofNat]

private theorem map_mass (p q : Fin 3 → R) :
    φ (mass p q) = mass (fun k => φ (p k)) (fun k => φ (q k)) := by
  simp [mass, map_ofNat]

private theorem map_km (p : Fin 3 → Fin 3 → R) : φ (km p) = km (fun k l => φ (p k l)) := by
  simp only [km, map_add, map_mass, map_d0, map_d1]

private theorem map_mk (p : Fin 3 → Fin 3 → R) : φ (mk p) = mk (fun k l => φ (p k l)) := by
  simp only [mk, map_add, map_mass, map_d0, map_d1]

private theorem map_xWeight (a : Fin 3) : φ (xWeight a) = xWeight a := by
  unfold xWeight
  split_ifs <;> simp [map_ofNat]

private theorem map_yWeight (a : Fin 3) : φ (yWeight a) = yWeight a := by
  unfold yWeight
  split_ifs <;> simp [map_ofNat]

theorem map_energyForm (c : Fin 7 → Fin 5 → R) :
    φ (energyForm c) = energyForm (fun i j => φ (c i j)) := by
  simp only [energyForm, map_sum, map_add, map_mul, map_km, map_mk, map_xWeight, map_yWeight]
  rfl

private theorem map_cross (w e : R) (u : Fin 3 → R) :
    φ (cross w e u) = cross (φ w) (φ e) (fun k => φ (u k)) := by
  simp [cross, map_ofNat]

private theorem map_southEnd (a : Fin 3) (b : Fin 2) (s n : R) :
    φ (southEnd a b s n) = southEnd a b (φ s) (φ n) := by
  unfold southEnd
  split_ifs <;> simp [map_ofNat]

private theorem map_northEnd (a : Fin 3) (b : Fin 2) (s n : R) :
    φ (northEnd a b s n) = northEnd a b (φ s) (φ n) := by
  unfold northEnd
  split_ifs <;> simp [map_ofNat]

private theorem map_rowMeans (p : Fin 3 → Fin 3 → R) :
    (fun k => φ (rowMeans p k)) = rowMeans (fun k l => φ (p k l)) := by
  funext k
  simp [rowMeans, map_ofNat]

private theorem map_colMeans (p : Fin 3 → Fin 3 → R) :
    (fun l => φ (colMeans p l)) = colMeans (fun k l => φ (p k l)) := by
  funext l
  simp [colMeans, map_ofNat]

theorem map_loadForm (W E S' N : Cell → R) (c : Fin 7 → Fin 5 → R) :
    φ (loadForm W E S' N c) =
      loadForm (fun i => φ (W i)) (fun i => φ (E i)) (fun i => φ (S' i)) (fun i => φ (N i))
        (fun i j => φ (c i j)) := by
  simp only [loadForm, map_sum, map_add, map_cross, map_southEnd, map_northEnd, map_rowMeans,
    map_colMeans]
  rfl

theorem map_scoreForm (W E S' N : Cell → R) (c : Fin 7 → Fin 5 → R) :
    φ (scoreForm W E S' N c) =
      scoreForm (fun i => φ (W i)) (fun i => φ (E i)) (fun i => φ (S' i)) (fun i => φ (N i))
        (fun i j => φ (c i j)) := by
  simp only [scoreForm, map_sub, map_mul, map_loadForm, map_energyForm, map_ofNat]

end Map

section Scale

variable {K : Type*} [Field K] (D : K)

private theorem km_div (p : Fin 3 → Fin 3 → K) : km (fun k l => p k l / D) = km p / D ^ 2 := by
  simp only [km, mass, d0, d1]
  ring

private theorem mk_div (p : Fin 3 → Fin 3 → K) : mk (fun k l => p k l / D) = mk p / D ^ 2 := by
  simp only [mk, mass, d0, d1]
  ring

/-- The energy numerator is a quadratic form. -/
theorem energyForm_div (c : Fin 7 → Fin 5 → K) :
    energyForm (fun i j => c i j / D) = energyForm c / D ^ 2 := by
  simp only [energyForm, Finset.sum_div, add_div, mul_div_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show block (fun i j => c i j / D) a b = fun k l => block c a b k l / D from rfl, km_div,
    mk_div]

private theorem cross_div (w e : K) (u : Fin 3 → K) :
    cross (w / D) (e / D) (fun k => u k / D) = cross w e u / D ^ 2 := by
  simp only [cross]
  ring

private theorem southEnd_div (a : Fin 3) (b : Fin 2) (s n : K) :
    southEnd a b (s / D) (n / D) = southEnd a b s n / D := by
  unfold southEnd
  split_ifs <;> ring

private theorem northEnd_div (a : Fin 3) (b : Fin 2) (s n : K) :
    northEnd a b (s / D) (n / D) = northEnd a b s n / D := by
  unfold northEnd
  split_ifs <;> ring

/-- The load numerator is bilinear in the face values and the nodal values. -/
theorem loadForm_div (W E S N : Cell → K) (c : Fin 7 → Fin 5 → K) :
    loadForm (fun i => W i / D) (fun i => E i / D) (fun i => S i / D) (fun i => N i / D)
      (fun i j => c i j / D) = loadForm W E S N c / D ^ 2 := by
  simp only [loadForm, Finset.sum_div, add_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [southEnd_div, northEnd_div]
  have hu :
      rowMeans (block (fun i j => c i j / D) a b) = fun k => rowMeans (block c a b) k / D := by
    funext k
    simp only [rowMeans, block]
    ring
  have hv :
      colMeans (block (fun i j => c i j / D) a b) = fun l => colMeans (block c a b) l / D := by
    funext l
    simp only [colMeans, block]
    ring
  rw [hu, hv, cross_div, cross_div]

end Scale

end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
