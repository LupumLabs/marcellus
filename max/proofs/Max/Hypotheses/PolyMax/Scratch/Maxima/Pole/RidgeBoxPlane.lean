import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge

/-! # Cartesian tests for a pole in the horizontal plane

The entries use the actual inverse-cube weights at the evaluation point.
It suffices to know squared distances to test both field components and
the three entries of the Hessian on the plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPlane

open Electrostatics Challenge Offplane Finset Ridge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a c w q : Fin n → ℝ} {x y : ℝ} {u : Space}

/-- A horizontal vector or point. -/
def pt (x y : ℝ) : Space := !₂[x, y, 0]

/-- Unit normal to the coordinate plane. -/
def normal : Space := !₂[0, 0, 1]

theorem unit : ‖normal‖ = 1 := by
  have h : ‖normal‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [normal, Fin.sum_univ_three]
  nlinarith [norm_nonneg normal]

theorem pt_eq {s t : ℝ} : pt x y = pt s t ↔ x = s ∧ y = t := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Space => z 0) h, congrArg (fun z : Space => z 1) h⟩
  rintro ⟨rfl, rfl⟩
  rfl

theorem pt_zero : pt x y = 0 ↔ x = 0 ∧ y = 0 := by
  have zero : pt 0 0 = 0 := by ext i; fin_cases i <;> rfl
  exact zero ▸ (pt_eq (x := x) (y := y) (s := 0) (t := 0))

theorem pt_sub (x y s t : ℝ) : pt x y - pt s t = pt (x - s) (y - t) := by
  ext i
  fin_cases i <;> simp [pt]

theorem pt_add (x y s t : ℝ) : pt x y + pt s t = pt (x + s) (y + t) := by
  ext i
  fin_cases i <;> simp [pt]

theorem pt_smul (r x y : ℝ) : r • pt x y = pt (r * x) (r * y) := by
  ext i
  fin_cases i <;> simp [pt]

theorem pt_inner (x y s t : ℝ) : ⟪pt x y, pt s t⟫ = x * s + y * t := by
  simp [PiLp.inner_apply, pt, Fin.sum_univ_three, mul_comm]

theorem pt_norm (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pt_inner, sq, sq]

theorem flat (x y : ℝ) : ⟪normal, pt x y⟫ = 0 := by
  simp [PiLp.inner_apply, normal, pt, Fin.sum_univ_three]

theorem coords (hu : ⟪normal, u⟫ = 0) : ∃ s t : ℝ, u = pt s t := by
  have hz : u 2 = 0 := by simpa [PiLp.inner_apply, normal, Fin.sum_univ_three] using hu
  refine ⟨u 0, u 1, ?_⟩
  ext i
  fin_cases i
  · rfl
  · rfl
  exact hz

theorem pt_cont : Continuous (fun z : ℝ × ℝ => pt z.1 z.2) := by
  have eq : (fun z : ℝ × ℝ => pt z.1 z.2) =
      (fun z => z.1 • pt 1 0 + z.2 • pt 0 1) := by
    ext z
    simp only [pt_smul, pt_add, mul_one, mul_zero, add_zero, zero_add]
  rw [eq]
  fun_prop

/-- Squared separation. -/
def sep (x y a c : ℝ) : ℝ := (x - a) ^ 2 + (y - c) ^ 2

theorem dist_sq (x y a c : ℝ) : dist (pt x y) (pt a c) ^ 2 = sep x y a c := by
  rw [dist_eq_norm, pt_sub, pt_norm, sep]

/-- Coplanar site map given by its two coordinate functions. -/
def sites (a c : Fin n → ℝ) (i : Fin n) := pt (a i) (c i)

/-- One component of the inverse-cube field. -/
def component (a w : Fin n → ℝ) (x : ℝ) : ℝ := ∑ i, w i * (x - a i)

/-- Diagonal component of the planar Hessian. Exchange axes to get the other entry. -/
def diagonal (a c w : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, w i * (3 * (x - a i) ^ 2 / sep x y (a i) (c i) - 1)

/-- Mixed component of the planar Hessian. -/
def mixed (a c w : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, w i * (3 * (x - a i) * (y - c i) / sep x y (a i) (c i))

theorem field_pt (hw : ∀ i, weight (sites a c) q (pt x y) i = w i) :
    field (sites a c) q (pt x y) = pt (component a w x) (component c w y) := by
  ext j
  simp only [field, hw, sites, pt_sub, pt_smul]
  fin_cases j <;> simp [component, pt]

theorem hessian_pt (away : ∀ i, pt x y ≠ sites a c i)
    (hw : ∀ i, weight (sites a c) q (pt x y) i = w i) (s t : ℝ) :
    iteratedFDeriv ℝ 2 (potential q (sites a c)) (pt x y) ![pt s t, pt s t] =
      diagonal a c w x y * s ^ 2 + 2 * mixed a c w x y * s * t +
        diagonal c a w y x * t ^ 2 := by
  rw [hessian_self away, pt_norm]
  simp only [diagonal, mixed, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hr := dist_ne_zero.mpr (away i)
  have eq : q i / dist (pt x y) (sites a c i) ^ 5 =
      w i / sep x y (a i) (c i) := by
    rw [← hw, weight, ← dist_sq, ← show sites a c i = pt (a i) (c i) from rfl]
    field_simp
  rw [eq, hw, sites, pt_sub, pt_inner, sep, sep, add_comm ((y - c i) ^ 2)]
  ring

/-- A scalar field and Hessian certificate yields a genuine planar maximum. -/
theorem maximum_of_jets (away : ∀ i, pt x y ≠ sites a c i)
    (hw : ∀ i, weight (sites a c) q (pt x y) i = w i)
    (fx : component a w x = 0) (fy : component c w y = 0)
    (neg : diagonal a c w x y < 0)
    (det : mixed a c w x y ^ 2 < diagonal a c w x y * diagonal c a w y x) :
    Maximum (sites a c) q normal 0 (pt x y) := by
  refine ⟨mem_iff.mpr ⟨away, ?_⟩, flat .., ?_⟩
  · rw [field_pt hw, fx, fy]
    exact pt_zero.mpr ⟨rfl, rfl⟩
  intro z hz ne
  obtain ⟨s, t, rfl⟩ := coords hz
  rw [hessian_pt away hw]
  let A := diagonal a c w x y
  let B := mixed a c w x y
  let C := diagonal c a w y x
  have good : 0 < A * C - B ^ 2 := sub_pos.mpr det
  have h : 0 < (A * s + B * t) ^ 2 + (A * C - B ^ 2) * t ^ 2 := by
    by_cases ht : t = 0
    · have hs : s ≠ 0 := fun he => ne (pt_zero.mpr ⟨he, ht⟩)
      simpa [ht] using sq_pos_of_ne_zero (mul_ne_zero (show A ≠ 0 from neg.ne) hs)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos good (sq_pos_of_ne_zero ht))
  have eq : A * (A * s ^ 2 + 2 * B * s * t + C * t ^ 2) =
      (A * s + B * t) ^ 2 + (A * C - B ^ 2) * t ^ 2 := by ring
  exact neg_of_mul_pos_right (h.trans_eq eq.symm) neg.le

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPlane
