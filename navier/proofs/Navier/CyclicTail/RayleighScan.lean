import Navier.CyclicTail.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! Integer velocity coefficients and signed Rayleigh sums -/

namespace Navier.CyclicTail.Rayleigh

set_option autoImplicit false

-- Largest cyclic decimal key of the absolute coordinates inside cube six.
private def seed : ℕ → Wave
  | 300 => ![0, -32767, 0]
  | 301 => ![0, 16871, 0]
  | 302 => ![0, -9015, 0]
  | 310 => ![0, 0, 22501]
  | 311 => ![653, 6196, -8155]
  | 312 => ![-1327, -2265, 3123]
  | 320 => ![5518, -8277, 0]
  | 321 => ![-394, 2920, -4658]
  | 322 => ![832, -2072, 824]
  | 330 => ![0, 0, 5329]
  | 331 => ![-1143, 1126, 51]
  | 332 => ![-305, -335, 960]
  | 401 => ![-393, 0, 1572]
  | 402 => ![483, 0, -966]
  | 403 => ![-360, 0, 480]
  | 410 => ![0, 0, -3193]
  | 411 => ![126, -1775, 1271]
  | 412 => ![2, 1094, -551]
  | 413 => ![34, -508, 124]
  | 420 => ![-508, 1016, 0]
  | 421 => ![-80, -527, 1374]
  | 422 => ![44, 285, -373]
  | 423 => ![-67, -58, 128]
  | 430 => ![0, 0, -1180]
  | 431 => ![176, -256, 64]
  | 432 => ![14, 118, -205]
  | 433 => ![21, -34, 6]
  | 440 => ![-87, 87, 0]
  | 441 => ![-15, -15, 120]
  | 442 => ![-15, 14, 2]
  | 443 => ![-4, -2, 8]
  | 500 => ![0, -110, 0]
  | 501 => ![0, 148, 0]
  | 502 => ![0, -135, 0]
  | 503 => ![0, 78, 0]
  | 504 => ![0, -20, 0]
  | 510 => ![0, 0, 246]
  | 511 => ![12, 92, -152]
  | 512 => ![-27, -55, 95]
  | 513 => ![19, 16, -37]
  | 514 => ![-5, -3, 7]
  | 520 => ![30, -75, 0]
  | 521 => ![5, 72, -169]
  | 522 => ![0, -50, 50]
  | 523 => ![1, 20, -15]
  | 530 => ![0, 0, 151]
  | 531 => ![-13, 27, -16]
  | 532 => ![-3, -13, 27]
  | 540 => ![8, -10, 0]
  | 541 => ![1, 3, -17]
  | 610 => ![0, 0, -10]
  | 611 => ![0, -7, 7]
  | 612 => ![1, 4, -5]
  | 621 => ![-1, -3, 12]
  | 630 => ![0, 0, -12]
  | _ => 0

private def unsigned (x y z : ℕ) : Wave :=
  let a := 100*x+10*y+z
  let b := 100*y+10*z+x
  let c := 100*z+10*x+y
  if b ≤ a ∧ c ≤ a then seed a
  else if c ≤ b then ![seed b 2, seed b 0, seed b 1]
  else ![seed c 1, seed c 2, seed c 0]

private def phase (k : Wave) (j : Fin 3) : ℤ :=
  if (k j).natAbs % 2 = 0 then 1 else
    sign (decide (0 ≤ k j)) * sign (decide (0 ≤ k (j+1)))

def radius (k : Wave) : ℕ := max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)

/-- Signed rotations encode the vector only. The sum tests every directed edge. -/
def velocity (k : Wave) : Wave :=
  if 3 ≤ radius k ∧ radius k ≤ 6 then
    let v := unsigned (k 0).natAbs (k 1).natAbs (k 2).natAbs
    let p := phase k 0 * phase k 1 * phase k 2
    fun i => p * sign (decide (0 ≤ k i)) * v i
  else 0

def dot (u v : Wave) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def drift (k : Wave) (j : Fin 3) (s : Bool) : ℤ :=
  let v := velocity k
  let u := velocity (neighbor k j s)
  3 * dot k k * (sign s * k (j+1) * dot v u + v (j+1) * u j)

private def row (k : Wave) : ℤ × ℤ :=
  let v := velocity k
  let pair := fun j => drift k j true + drift k j false
  if dot v v = 0 then (0, 0)
  else (dot k k ^ 2 * dot v v, pair 0 + pair 1 + pair 2)

private def site (x y z : ℕ) : Wave := ![(x : ℤ)-6, (y : ℤ)-6, (z : ℤ)-6]

private def good (k : Wave) : Bool :=
  decide (dot k (velocity k) = 0) &&
    [0, 1, 2].all fun i => velocity (-k) i == -(velocity k i)

private def checked (x : ℕ) : Bool :=
  (List.range 13).all fun y => (List.range 13).all fun z => good (site x y z)

private def subtotal (f : ℕ → ℤ × ℤ) := ((List.range 13).map f).sum

private def plane (x : ℕ) := subtotal fun y => subtotal fun z => row (site x y z)

private def expected : ℕ → ℤ × ℤ
  | 0 | 12 => (2740952, -5522076)
  | 1 | 11 => (538066720, -739183734)
  | 2 | 10 => (26248143228, -26923150962)
  | 3 | 9 => (452651162565, -141647114544)
  | 4 | 8 => (123063863368, -60631818768)
  | 5 | 7 => (328570186852, -251035887162)
  | 6 => (846549346796, 118084063140)
  | _ => (0, 0)

-- Reduce one plane at a time to bound the kernel's cache.
set_option maxHeartbeats 4000000 in
private theorem planes (x : ℕ) (hx : x < 13) :
    checked x = true ∧ plane x = expected x := by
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

def cube : Finset Wave :=
  (Finset.range 13 ×ˢ (Finset.range 13 ×ˢ Finset.range 13)).map index

private theorem mem_cube {k : Wave} (h : radius k ≤ 6) : k ∈ cube := by
  let n := fun i => (k i + 6).toNat
  simp only [radius, max_le_iff] at h
  apply Finset.mem_map.mpr
  refine ⟨(n 0, n 1, n 2), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, n]
    omega
  · funext i
    change site (n 0) (n 1) (n 2) i = k i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
      simp [site, n] <;> omega

theorem outside {k : Wave} (h : k ∉ cube) : velocity k = 0 :=
  if_neg fun p => h (mem_cube p.2)

/-- Orthogonality removes the two Leray projections. Oddness gives the
real-field symmetry after multiplying the coefficients by i. -/
theorem coefficients (k : Wave) : dot k (velocity k) = 0 ∧ velocity (-k) = -velocity k := by
  by_cases hk : k ∈ cube
  · obtain ⟨⟨x,y,z⟩, h, rfl⟩ := Finset.mem_map.mp hk
    simp only [Finset.mem_product, Finset.mem_range] at h
    have hy := List.all_eq_true.mp (planes x h.1).1 y (List.mem_range.mpr h.2.1)
    have hz := List.all_eq_true.mp hy z (List.mem_range.mpr h.2.2)
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hz
    refine ⟨hz.1, ?_⟩
    funext i
    apply hz.2
    exact (by decide : ∀ j : Fin 3, j ∈ [0, 1, 2]) i
  · have hr : ¬radius (-k) ≤ 6 := by
      simpa [radius] using (mt mem_cube hk)
    have hn : velocity (-k) = 0 := if_neg fun p => hr p.2
    simp [outside hk, hn, dot]

private theorem subtotal_eq (f : ℕ → ℤ × ℤ) :
    subtotal f = ∑ x ∈ Finset.range 13, f x := by
  rw [← List.toFinset_range, List.sum_toFinset f List.nodup_range]
  rfl

private theorem row_eq (k : Wave) :
    row k = (dot k k ^ 2 * dot (velocity k) (velocity k), ∑ j, ∑ s, drift k j s) := by
  simp only [row, Fin.sum_univ_three, Fintype.sum_bool]
  split
  · rename_i h
    have hz : velocity k = 0 := by
      unfold dot at h
      funext i
      change velocity k i = 0
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
        nlinarith [sq_nonneg (velocity k 0), sq_nonneg (velocity k 1), sq_nonneg (velocity k 2)]
    simp [hz, drift, dot]
  · rfl

/-- Exact mass and signed perturbation, before the cast to reals. -/
theorem totals :
    ∑ k ∈ cube, (dot k k ^ 2 * dot (velocity k) (velocity k), ∑ j, ∑ s, drift k j s) =
      (2708697674166, -843881291352) := by
  simp only [← row_eq, cube, Finset.sum_map, Finset.sum_product]
  calc
    _ = ∑ x ∈ Finset.range 13, plane x := by simp only [plane, subtotal_eq]; rfl
    _ = ∑ x ∈ Finset.range 13, expected x := Finset.sum_congr rfl fun x hx =>
      (planes x (Finset.mem_range.mp hx)).2
    _ = _ := by rw [← subtotal_eq]; decide +kernel

end Navier.CyclicTail.Rayleigh
