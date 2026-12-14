import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! A physical RT₀ released half-face mode for the harmonic potential u(x,y) = x y. -/

open MeasureTheory Set
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.ReleasedMode

noncomputable section

def left (a : ℝ) (i : Fin 2) : ℝ := a + (i.val : ℝ) / 2
def right (a : ℝ) (i : Fin 2) : ℝ := left a i + 1/2

def slope (i : Fin 2) : ℝ := if i = 0 then 2 else -2
private def offset (a : ℝ) (i : Fin 2) : ℝ := if i = 0 then -2*a else 2*(a+1)

/-- The polynomial pieces of the tent on [a,a+1], centered at a+1/2. -/
def tent (a : ℝ) (i : Fin 2) (x : ℝ) : ℝ := offset a i + slope i*x

theorem tent_lower (a x : ℝ) : tent a 0 x = 2*(x-a) := by
  norm_num [tent, offset, slope]
  ring

theorem tent_upper (a x : ℝ) : tent a 1 x = 2*(a+1-x) := by
  norm_num [tent, offset, slope]
  ring

def stream (a b : ℝ) (i j : Fin 2) (p : ℝ × ℝ) : ℝ := tent a i p.1 * tent b j p.2

/-- The rotated gradient (∂y, -∂x) of the tensor tent on each half-square. -/
def flux (a b : ℝ) (i j : Fin 2) (p : ℝ × ℝ) : ℝ × ℝ :=
  (tent a i p.1 * slope j, -slope i * tent b j p.2)

private theorem tent_deriv (a : ℝ) (i : Fin 2) (x : ℝ) :
    HasDerivAt (tent a i) (slope i) x := by
  change HasDerivAt (fun y => offset a i + slope i*y) (slope i) x
  exact (hasDerivAt_const_mul (x := x) (slope i)).const_add (offset a i)

theorem stream_curl (a b : ℝ) (i j : Fin 2) (p : ℝ × ℝ) :
    flux a b i j p =
      (deriv (fun y => stream a b i j (p.1,y)) p.2,
        -deriv (fun x => stream a b i j (x,p.2)) p.1) := by
  have dx := ((tent_deriv a i p.1).mul_const (tent b j p.2)).deriv
  have dy := ((tent_deriv b j p.2).const_mul (tent a i p.1)).deriv
  simp [flux, stream, dx, dy, neg_mul]

/-- The two components are affine in their own coordinates, with opposite slopes. -/
theorem flux_rt0 (a b : ℝ) (i j : Fin 2) :
    ∃ c d k : ℝ, ∀ p : ℝ × ℝ, flux a b i j p = (c+k*p.1, d-k*p.2) := by
  refine ⟨offset a i * slope j, -slope i * offset b j, slope i * slope j, ?_⟩
  intro p
  apply Prod.ext <;> simp [flux, tent] <;> ring

/-- The normal traces agree on every internal half-face, using positive coordinate normals. -/
theorem flux_internal (a b : ℝ) (i j : Fin 2) (x y : ℝ) :
    (flux a b 0 j (a+1/2,y)).1 = (flux a b 1 j (a+1/2,y)).1 ∧
      (flux a b i 0 (x,b+1/2)).2 = (flux a b i 1 (x,b+1/2)).2 := by
  have peak (c : ℝ) : tent c 0 (c+1/2) = 1 ∧ tent c 1 (c+1/2) = 1 := by
    constructor <;> norm_num [tent, offset, slope] <;> ring
  simp only [flux, (peak a).1, (peak a).2, (peak b).1, (peak b).2, and_self]

/-- Zero outer normal on every support side permits extension by zero in the surrounding mesh. -/
theorem flux_exterior (a b : ℝ) (i j : Fin 2) (x y : ℝ) :
    (flux a b 0 j (a,y)).1 = 0 ∧ (flux a b 1 j (a+1,y)).1 = 0 ∧
      (flux a b i 0 (x,b)).2 = 0 ∧ (flux a b i 1 (x,b+1)).2 = 0 := by
  norm_num [flux, tent, offset, slope]

/-- The marked parent's lower and upper east subfaces see opposite normal constants. -/
theorem released_east_trace (y : ℝ) :
    (flux (3/2) 1 0 0 (2,y)).1 = 2 ∧ (flux (3/2) 1 0 1 (2,y)).1 = -2 := by
  norm_num [flux, tent, offset, slope]

/-- A nonzero amplitude violates the inherited equality of the two half-face normals. -/
theorem released_trace_distinct (base α y z : ℝ) (hα : α ≠ 0) :
    base + α*(flux (3/2) 1 0 0 (2,y)).1 ≠ base + α*(flux (3/2) 1 0 1 (2,z)).1 := by
  rw [(released_east_trace y).1, (released_east_trace z).2]
  intro h
  exact hα (by linarith)

def cellMeasure (a b : ℝ) (i j : Fin 2) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc (left a i) (right a i))).prod
    ((volume : Measure ℝ).restrict (Ioc (left b j) (right b j)))

def cellIntegral (a b : ℝ) (i j : Fin 2) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p, f p ∂cellMeasure a b i j

private theorem cellIntegrable (a b : ℝ) (i j : Fin 2) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) : Integrable f (cellMeasure a b i j) := by
  rw [cellMeasure, Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem cell_mul (a b : ℝ) (i j : Fin 2) (f g : ℝ → ℝ) :
    cellIntegral a b i j (fun p => f p.1 * g p.2) =
      (∫ x in (left a i)..(right a i), f x) * (∫ y in (left b j)..(right b j), g y) := by
  unfold cellIntegral cellMeasure
  rw [integral_prod_mul, intervalIntegral.integral_of_le, intervalIntegral.integral_of_le]
  all_goals unfold right; linarith

private theorem cell_add (a b : ℝ) (i j : Fin 2) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    cellIntegral a b i j (fun p => f p + g p) =
      cellIntegral a b i j f + cellIntegral a b i j g :=
  integral_add (cellIntegrable a b i j hf) (cellIntegrable a b i j hg)

private theorem cell_sub (a b : ℝ) (i j : Fin 2) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    cellIntegral a b i j (fun p => f p - g p) =
      cellIntegral a b i j f - cellIntegral a b i j g :=
  integral_sub (cellIntegrable a b i j hf) (cellIntegrable a b i j hg)

private theorem cell_const_mul (a b : ℝ) (i j : Fin 2) (c : ℝ) (f : ℝ × ℝ → ℝ) :
    cellIntegral a b i j (fun p => c * f p) = c * cellIntegral a b i j f :=
  integral_const_mul c f

theorem integrate_affine (r s c d : ℝ) :
    (∫ x in r..s, c + d*x) = c*(s-r) + d*(s^2-r^2)/2 := by
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul d (fun x : ℝ => x), integral_id]
  ring

private theorem integrate_quadratic (r s c d e : ℝ) :
    (∫ x in r..s, c + d*x + e*x^2) =
      c*(s-r) + d*(s^2-r^2)/2 + e*(s^3-r^3)/3 := by
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul d (fun x : ℝ => x), integral_id]
  norm_num
  ring

private theorem tent_integral (a : ℝ) (i : Fin 2) :
    (∫ x in (left a i)..(right a i), tent a i x) = 1/4 := by
  simp only [tent, integrate_affine]
  fin_cases i <;> norm_num [left, right, offset, slope] <;> ring

private theorem tent_sq_integral (a : ℝ) (i : Fin 2) :
    (∫ x in (left a i)..(right a i), (tent a i x)^2) = 1/6 := by
  have expand (x : ℝ) :
      (tent a i x)^2 = (offset a i)^2 + (2 * offset a i * slope i)*x + (slope i)^2*x^2 := by
    unfold tent
    ring
  simp only [expand, integrate_quadratic]
  fin_cases i <;> norm_num [left, right, offset, slope] <;> ring

private theorem slope_sq_integral (a : ℝ) (i : Fin 2) :
    (∫ _x : ℝ in (left a i)..(right a i), (slope i)^2) = 2 := by
  rw [intervalIntegral.integral_const]
  fin_cases i <;> norm_num [right, slope, smul_eq_mul]

private theorem slope_moment (a m : ℝ) (i : Fin 2) :
    (∫ x in (left a i)..(right a i), (x-m)*slope i) =
      slope i * (left a i + 1/4 - m) / 2 := by
  have expand (x : ℝ) : (x-m)*slope i = (-m*slope i) + slope i*x := by ring
  simp only [expand, integrate_affine, right]
  ring

def potential (p : ℝ × ℝ) : ℝ := p.1*p.2

def target (p : ℝ × ℝ) : ℝ × ℝ :=
  (-deriv (fun x => potential (x,p.2)) p.1, -deriv (fun y => potential (p.1,y)) p.2)

theorem target_components (p : ℝ × ℝ) : target p = (-p.2,-p.1) := by
  have dx : HasDerivAt (fun x => potential (x,p.2)) p.2 p.1 := by
    simpa only [potential, mul_comm p.2] using (hasDerivAt_const_mul (x := p.1) p.2)
  have dy : HasDerivAt (fun y => potential (p.1,y)) p.1 p.2 :=
    hasDerivAt_const_mul p.1
  simp [target, dx.deriv, dy.deriv]

/-- Old cell-average flux minus q=(-y,-x), with the old cell center given by m and n. -/
def residual (m n : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2-n,p.1-m)

theorem residual_eq (m n : ℝ) (p : ℝ × ℝ) :
    residual m n p = (-n-(target p).1,-m-(target p).2) := by
  rw [target_components]
  apply Prod.ext <;> dsimp [residual] <;> ring

def dot (v w : ℝ × ℝ) : ℝ := v.1*w.1 + v.2*w.2
def square (v : ℝ × ℝ) : ℝ := v.1^2 + v.2^2

private theorem pairing_cell (a b m n : ℝ) (i j : Fin 2) :
    cellIntegral a b i j (fun p => dot (residual m n p) (flux a b i j p)) =
      (slope j*(left b j+1/4-n) - slope i*(left a i+1/4-m))/8 := by
  let f := fun p : ℝ × ℝ => tent a i p.1 * ((p.2-n)*slope j)
  let g := fun p : ℝ × ℝ => ((p.1-m)*slope i) * tent b j p.2
  have eqf (p : ℝ × ℝ) : dot (residual m n p) (flux a b i j p) = f p - g p := by
    dsimp [dot, residual, flux, f, g]
    ring
  simp only [eqf]
  rw [cell_sub a b i j (f := f) (g := g)
    (by unfold f tent; fun_prop) (by unfold g tent; fun_prop)]
  rw [cell_mul a b i j (tent a i) (fun y => (y-n)*slope j),
    cell_mul a b i j (fun x => (x-m)*slope i) (tent b j)]
  simp only [tent_integral, slope_moment]
  ring

private theorem energy_cell (a b : ℝ) (i j : Fin 2) :
    cellIntegral a b i j (fun p => square (flux a b i j p)) = 2/3 := by
  let f := fun p : ℝ × ℝ => (tent a i p.1)^2 * (slope j)^2
  let g := fun p : ℝ × ℝ => (slope i)^2 * (tent b j p.2)^2
  have eqf (p : ℝ × ℝ) : square (flux a b i j p) = f p + g p := by
    dsimp [square, flux, f, g]
    ring
  simp only [eqf]
  rw [cell_add a b i j (f := f) (g := g)
    (by unfold f tent; fun_prop) (by unfold g tent; fun_prop)]
  rw [cell_mul a b i j (fun x => (tent a i x)^2) (fun _ => (slope j)^2),
    cell_mul a b i j (fun _ => (slope i)^2) (fun y => (tent b j y)^2)]
  rw [tent_sq_integral a i, tent_sq_integral b j, slope_sq_integral a i, slope_sq_integral b j]
  norm_num

def pairing (a b : ℝ) (m n : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, cellIntegral a b i j (fun p => dot (residual (m i) (n j) p) (flux a b i j p))

def energy (a b : ℝ) : ℝ :=
  ∑ i, ∑ j, cellIntegral a b i j (fun p => square (flux a b i j p))

theorem tent_energy (a b : ℝ) : energy a b = 8/3 := by
  norm_num [energy, energy_cell, Fin.sum_univ_two]

/-- A center tent on one old unit square pairs to zero with its old residual. -/
theorem center_orthogonal (a b : ℝ) :
    pairing a b (fun _ => a+1/2) (fun _ => b+1/2) = 0 := by
  simp [pairing, pairing_cell, Fin.sum_univ_two, left, slope]
  ring

def releasedOldX (i : Fin 2) : ℝ := if i = 0 then 3/2 else 5/2

/-- For the shared midpoint (2,3/2) the two columns have different old-cell centers. -/
theorem released_pairing : pairing (3/2) 1 releasedOldX (fun _ => 3/2) = -1/2 := by
  norm_num [pairing, pairing_cell, Fin.sum_univ_two, left, slope, releasedOldX]

def addFlux (r z : ℝ × ℝ) (α : ℝ) : ℝ × ℝ := (r.1 + α*z.1, r.2 + α*z.2)

def mismatch (a b : ℝ) (m n : Fin 2 → ℝ) (α : ℝ) : ℝ :=
  ∑ i, ∑ j, cellIntegral a b i j
    (fun p => square (addFlux (residual (m i) (n j) p) (flux a b i j p) α))

private theorem square_change_cell (a b m n α : ℝ) (i j : Fin 2) :
    cellIntegral a b i j (fun p => square (addFlux (residual m n p) (flux a b i j p) α)) =
      cellIntegral a b i j (fun p => square (residual m n p)) +
      2*α*cellIntegral a b i j (fun p => dot (residual m n p) (flux a b i j p)) +
      α^2*cellIntegral a b i j (fun p => square (flux a b i j p)) := by
  let f := fun p => square (residual m n p)
  let g := fun p => dot (residual m n p) (flux a b i j p)
  let h := fun p => square (flux a b i j p)
  have hf : Continuous f := by unfold f square residual; fun_prop
  have hg : Continuous g := by unfold g dot residual flux tent; fun_prop
  have hh : Continuous h := by unfold h square flux tent; fun_prop
  have eqf (p : ℝ × ℝ) :
      square (addFlux (residual m n p) (flux a b i j p) α) =
        f p + 2*α*g p + α^2*h p := by
    dsimp [square, dot, addFlux, f, g, h]
    ring
  simp only [eqf]
  rw [cell_add a b i j (f := fun p => f p + 2*α*g p) (g := fun p => α^2*h p)
      (hf.add (hg.const_mul _)) (hh.const_mul _),
    cell_add a b i j (f := f) (g := fun p => 2*α*g p) hf (hg.const_mul _),
    cell_const_mul a b i j (2*α) g, cell_const_mul a b i j (α^2) h]

theorem mismatch_change (a b : ℝ) (m n : Fin 2 → ℝ) (α : ℝ) :
    mismatch a b m n α = mismatch a b m n 0 + 2*α*pairing a b m n + α^2*energy a b := by
  simp only [mismatch, square_change_cell, pairing, energy, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    add_zero, Finset.sum_add_distrib, Finset.mul_sum]

/-- The sole center-tent parameter gives its minimum at zero. -/
theorem center_mismatch (a b α : ℝ) :
    mismatch a b (fun _ => a+1/2) (fun _ => b+1/2) α =
      mismatch a b (fun _ => a+1/2) (fun _ => b+1/2) 0 + (8/3)*α^2 := by
  rw [mismatch_change, center_orthogonal, tent_energy]
  ring

theorem center_zero_minimizes (a b α : ℝ) :
    mismatch a b (fun _ => a+1/2) (fun _ => b+1/2) 0 ≤
      mismatch a b (fun _ => a+1/2) (fun _ => b+1/2) α := by
  rw [center_mismatch a b α]
  nlinarith [sq_nonneg α]

def releasedMismatch (α : ℝ) : ℝ :=
  mismatch (3/2) 1 releasedOldX (fun _ => 3/2) α

theorem released_mismatch (α : ℝ) :
    releasedMismatch α = releasedMismatch 0 - α + (8/3)*α^2 := by
  simp only [releasedMismatch]
  rw [mismatch_change, released_pairing, tent_energy]
  ring

/-- The exact optimal improvement along the feasible shared-midpoint direction. -/
theorem released_improvement :
    releasedMismatch (3/16) = releasedMismatch 0 - 3/32 := by
  rw [released_mismatch (3/16)]
  ring

theorem released_optimal_amplitude (α : ℝ) :
    releasedMismatch (3/16) ≤ releasedMismatch α := by
  rw [released_improvement, released_mismatch α]
  nlinarith [sq_nonneg (α-3/16)]

end
end Navier.HangingFaceFlux.RepairContract.ReleasedMode
