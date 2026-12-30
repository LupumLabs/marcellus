import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Defect

/-! # A physical unit-source defect passing all five cycle tests

The labels are (−1,0), (1,0) and (0,8). Three candidate locations lie between
the marked line and the near charge. Their marked distances are rational.
All six directed defects are strictly negative. This is a statement about
the test, with free candidate levels. No background realizing the levels
or making the candidates into actual maxima is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectExample

open Electrostatics Challenge Offplane.Side DefectBasic
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def xy (x y : ℝ) : Space := !₂[x, y, 0]
def v : Space := !₂[0, 0, 1]
def e : Space := xy 0 1
def p : Fin 3 → Space := ![xy (-1) 0, xy 1 0, xy 0 8]

theorem xy_sub (x y z t : ℝ) : xy x y - xy z t = xy (x - z) (y - t) := by
  ext i
  fin_cases i <;> simp [xy]

theorem xy_inner (x y z t : ℝ) : ⟪xy x y, xy z t⟫ = x * z + y * t := by
  simp [xy, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem v_inner (x y : ℝ) : ⟪v, xy x y⟫ = 0 := by
  simp [xy, v, PiLp.inner_apply, Fin.sum_univ_three]

theorem xy_norm (x y : ℝ) : ‖xy x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, xy_inner, sq, sq]

theorem xy_eq {x y z t : ℝ} : xy x y = xy z t ↔ x = z ∧ y = t := by
  constructor
  · intro h
    exact ⟨congrArg (fun a : Space => a 0) h, congrArg (fun a : Space => a 1) h⟩
  rintro ⟨rfl, rfl⟩
  rfl

theorem frame : Frame p 0 1 v e 0 := by
  refine ⟨?_, ?_, ?_, v_inner .., ?_, ?_⟩
  · have h : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [v, Fin.sum_univ_three]
    nlinarith [norm_nonneg v]
  · intro j
    fin_cases j <;> exact v_inner ..
  · norm_num [p, xy_eq]
  · norm_num [p, e, xy_sub, xy_inner]
  · intro h
    have : (1 : ℝ) = 0 := congrArg (fun z : Space => z 1) h
    exact one_ne_zero this

theorem at_center (y : ℝ) : place p 0 1 e (0, y) = xy 0 y := by
  ext i
  fin_cases i <;> norm_num [place, p, e, xy]

structure Sample where
  y : ℝ
  r : ℝ
  pos : 0 < y
  low : y < 8
  good : 0 < r
  hyp : r ^ 2 = 1 + y ^ 2

variable (a b : Sample)

theorem left : dist (xy 0 a.y) (p 0) = a.r := by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) a.good.le).mp
  norm_num [p, xy_sub, xy_norm, a.hyp]

theorem right : dist (xy 0 a.y) (p 1) = a.r := by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) a.good.le).mp
  norm_num [p, xy_sub, xy_norm, a.hyp]

theorem top : dist (xy 0 a.y) (p 2) = 8 - a.y := by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr a.low.le)).mp
  change ‖xy 0 a.y - xy 0 8‖ ^ 2 = _
  norm_num [xy_sub, xy_norm]
  ring

def node : Node p 0 1 v e where
  z := (0, a.y)
  up := a.pos
  u := xy (a.r ^ 2 / 2) (a.r ^ 2 / (2 * a.y))
  w := xy (-(a.r ^ 2) / 2) (a.r ^ 2 / (2 * a.y))
  vu := v_inner ..
  vw := v_inner ..
  tu := by
    have := a.pos
    have := a.good
    rw [at_center, tilt, left, right]
    ext i
    fin_cases i <;> norm_num [p, xy_sub, xy_inner, a.good.ne'] <;> field_simp <;> ring
  tw := by
    have := a.pos
    have := a.good
    rw [at_center, tilt, left, right]
    ext i
    fin_cases i <;> norm_num [p, xy_sub, xy_inner, a.good.ne'] <;> field_simp <;> ring

theorem node_x : (node a).x = xy 0 a.y := at_center a.y

theorem node_sum : (node a).u + (node a).w = xy 0 (a.r ^ 2 / a.y) := by
  ext i
  fin_cases i <;> simp [node, xy] <;> ring

/-- Each of the two equal balancing coefficients. -/
def coeff : ℝ :=
  let h := a.y * (a.y - 8) / (8 - a.y) ^ 3
  (h * (1 + a.y ^ 2) - h * (-1 + a.y ^ 2)) /
    ((1 + a.y ^ 2) * (1 + a.y ^ 2) - (-1 + a.y ^ 2) ^ 2) * a.r ^ 3

theorem coeff_eq : balance p 0 1 (p 2) (node a).x = (coeff a, coeff a) := by
  rw [node_x, balance_eq]
  simp only [push, left, right, top]
  rw [show p 2 = xy 0 8 from rfl, show p 1 = xy 1 0 from rfl,
    show p 0 = xy (-1) 0 from rfl]
  simp only [coeff, xy_sub, xy_inner, xy_norm, sub_zero, sub_neg_eq_add,
    zero_add, zero_sub, zero_mul, one_mul, one_pow, neg_sq,
    ← sq, mul_comm (a.y - 8) a.y]

/-- The value of −1/3 of the balanced Hessian on the sum of the dual vectors. -/
def curvature : ℝ :=
  let c := a.r ^ 2 / a.y
  let d := 8 - a.y
  let m := 3 * (a.y * c) ^ 2 / a.r ^ 5 - c ^ 2 / a.r ^ 3
  (-(3 * ((a.y - 8) * c) ^ 2 / d ^ 5 - c ^ 2 / d ^ 3 - coeff a * m - coeff a * m) / 3)

theorem curvature_eq : form (node a) (p 2) ((node a).u + (node a).w) = curvature a := by
  rw [form, curve, coeff_eq, node_x, node_sum]
  simp only [bend, left, right, top]
  rw [show p 2 = xy 0 8 from rfl, show p 1 = xy 1 0 from rfl,
    show p 0 = xy (-1) 0 from rfl]
  simp [curvature, xy_sub, xy_inner, xy_norm]

theorem kernel_eq (L : ℝ → ℝ → ℝ) (h : ∀ t, L t t = 0) (c : Sample) :
    pairing (node c) (kernel L (node a) (node b)) (form (node c) (p 2)) =
      curvature c * L (a.r / b.r) 1 := by
  rw [pairing, pair, curvature_eq]
  simp only [kernel, ratio, node_x, left, right, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, h]
  rw [show Matrix.vecHead (Matrix.vecTail ![a.r / b.r, (1 : ℝ)]) = 1 from rfl]
  ring

/-- Scalar expression for the actual directed source defect. -/
def edge : ℝ :=
  1 / (8 - a.y) + 2 * coeff a * (1 / b.r - 1 / a.r) - 1 / (8 - b.y) -
    curvature a * baseKernel (a.r / b.r) 1 - curvature b * tipKernel (a.r / b.r) 1

theorem edge_eq : psi (node a) (node b) (p 2) = edge a b := by
  rw [psi, first, second, kernel_eq _ _ _ (fun t => by simp [baseKernel]),
    kernel_eq _ _ _ (fun t => by simp [tipKernel]), defect, coeff_eq]
  simp only [newton, Offplane.Side.gauge, node_x, top, left, right, Offplane.Line.dot,
    Prod.fst_sub, Prod.snd_sub, edge]
  ring

/-- Heights and common marked radii. -/
def samples : Fin 3 → Sample :=
  ![⟨3/4, 5/4, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨4/3, 5/3, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨5/12, 13/12, by norm_num, by norm_num, by norm_num, by norm_num⟩]

def X (i : Fin 3) : Node p 0 1 v e := node (samples i)

theorem disjoint (i j : Fin 3) : (X i).x ≠ p j := by
  rw [X, node_x]
  fin_cases j
  · norm_num [p, xy_eq]
  · norm_num [p, xy_eq]
  · exact fun h => (samples i).low.ne (xy_eq.mp h).2

theorem distinct : Function.Injective (fun i => (X i).x) := by
  intro i j
  simp only [X, node_x, xy_eq]
  fin_cases i <;> fin_cases j <;> norm_num [samples]

set_option maxHeartbeats 900000 in
theorem negative (i j : Fin 3) (ne : i ≠ j) :
    psi (X i) (X j) (p 2) < -(1 / 10000) := by
  rw [X, X, edge_eq]
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (ne rfl)
    | norm_num [edge, samples, coeff, curvature, baseKernel, tipKernel, hom4]

theorem all_cycles {c : ℝ} (hc : 0 < c) :
    Cycles.FiveStrict (fun i j => c * psi (X i) (X j) (p 2)) := by
  apply Cycles.strict_iff.mp
  refine ⟨fun _ => 0, fun i j ne => ?_⟩
  rw [sub_zero]
  exact mul_neg_of_pos_of_neg hc ((negative i j ne).trans (by norm_num))

theorem exact_margin :
    Cycles.margin (fun i j => psi (X i) (X j) (p 2)) =
      347983115 / 2106535292928 := by
  simp only [Cycles.margin, X, edge_eq]
  simp only [show (samples 2).r = 13 / 12 from rfl, show (samples 2).y = 5 / 12 from rfl,
    edge, curvature, coeff]
  norm_num [samples, baseKernel, tipKernel, hom4, min_def]

/-- A proposed obstruction based solely on the five cycle sums. No assumptions
about existence of a realizing far potential enter this test. -/
def Obstructs : Prop :=
  ∀ (sites : Fin 3 → Space) (normal dir : Space) (b : ℝ),
    Frame sites 0 1 normal dir b → Function.Injective sites →
    0 < ⟪dir, sites 2 - sites 0⟫ →
    ∀ Y : Fin 3 → Node sites 0 1 normal dir, Function.Injective (fun i => (Y i).x) →
      (∀ i j, (Y i).x ≠ sites j) →
      ¬Cycles.FiveStrict (fun i j => psi (Y i) (Y j) (sites 2))

/-- The strict five-test obstruction fails even for injective, nonsingular data. -/
theorem not_obstructs : ¬Obstructs := by
  intro h
  have inj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [p, xy_eq]
  have pos : 0 < ⟪e, p 2 - p 0⟫ := by
    rw [show p 2 = xy 0 8 from rfl, show p 0 = xy (-1) 0 from rfl]
    norm_num [e, xy_sub, xy_inner]
  apply h p v e 0 frame inj pos X distinct disjoint
  simpa only [one_mul] using all_cycles (c := 1) (by norm_num)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectExample
