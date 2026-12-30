import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # A row of positive charges between two symmetric pairs

Use scaled coordinates `z = (Y,Z)` in the common perpendicular bisector
of the pairs. The positive row lies at heights zero and abscissae
`0, …, m-1`. Solving the force equation for the two background strengths
gives a map to the amplitude plane. Taking a divided difference gives a
continuous formula even when the entire physical row shrinks to a point.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

set_option autoImplicit false
noncomputable section

def radius (z : ℝ × ℝ) (j : ℕ) : ℝ := √((z.1 - j)^2 + z.2^2)

def wt (z : ℝ × ℝ) (j : ℕ) : ℝ := (2 / 31) / radius z j ^ 3

def mass (m : ℕ) (z : ℝ × ℝ) : ℝ := ∑ j : Fin m, wt z j

def moment (m : ℕ) (z : ℝ × ℝ) : ℝ := ∑ j : Fin m, (j : ℝ) * wt z j

/-- Normalized distance to either of the two negative sites. -/
def near (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  √((2 + (1 + s*z.1)^2 + (s*z.2)^2) / 3)

/-- Normalized distance to either of the two positive background sites. -/
def far (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  √((8 + (2 + s*z.1)^2 + (s*z.2)^2) / 12)

def first (m : ℕ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  (mass m z + s * moment m z / 2) * near s z ^ 3

def second (m : ℕ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  (mass m z + s * moment m z) * far s z ^ 3

/-- The first amplitude and twice the divided difference. -/
def target (m : ℕ) (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (first m s z, -moment m z * near s z ^ 3 +
    2 * (mass m z + s * moment m z) * (z.1 / 3 + s * (z.1^2 + z.2^2) / 4) *
    (near s z ^ 2 + near s z * far s z + far s z ^ 2) / (near s z + far s z))

/-- Recover the second amplitude from the regularized coordinates. -/
def amplitude (s : ℝ) (u : ℝ × ℝ) : ℝ := u.1 - s * u.2 / 2

theorem near_pos (s : ℝ) (z : ℝ × ℝ) : 0 < near s z := by unfold near; positivity

theorem far_pos (s : ℝ) (z : ℝ × ℝ) : 0 < far s z := by unfold far; positivity

theorem radius_pos {z : ℝ × ℝ} (hz : z.2 ≠ 0) (j : ℕ) : 0 < radius z j := by
  unfold radius
  positivity

theorem wt_nonneg (z : ℝ × ℝ) (j : ℕ) : 0 ≤ wt z j := by unfold wt radius; positivity

@[simp] theorem near_zero (z : ℝ × ℝ) : near 0 z = 1 := by norm_num [near]

@[simp] theorem far_zero (z : ℝ × ℝ) : far 0 z = 1 := by norm_num [far]

@[simp] theorem target_zero (m : ℕ) (z : ℝ × ℝ) :
    target m 0 z = (mass m z, z.1 * mass m z - moment m z) := by
  simp [target,first]
  ring

theorem amplitude_target (m : ℕ) (s : ℝ) (z : ℝ × ℝ) :
    amplitude s (target m s z) = second m s z := by
  have eq : s * (z.1 / 3 + s * (z.1^2 + z.2^2) / 4) =
      (near s z - far s z) * (near s z + far s z) := by
    rw [mul_comm (_ - _), ← sq_sub_sq,near,far,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  have h := add_pos (near_pos s z) (far_pos s z)
  simp only [amplitude,target,first,second]
  field_simp
  linear_combination -24 * (mass m z + s * moment m z) *
    (near s z ^ 2 + near s z * far s z + far s z ^ 2) * eq

@[fun_prop] theorem diff_near : Differentiable ℝ (fun x : ℝ × ℝ × ℝ => near x.1 x.2) := by
  intro x
  unfold near
  apply DifferentiableAt.sqrt <;> first | positivity | fun_prop

@[fun_prop] theorem diff_far : Differentiable ℝ (fun x : ℝ × ℝ × ℝ => far x.1 x.2) := by
  intro x
  unfold far
  apply DifferentiableAt.sqrt <;> first | positivity | fun_prop

theorem diff_wt {z : ℝ × ℝ} (hz : z.2 ≠ 0) (j : ℕ) :
    DifferentiableAt ℝ (fun y => wt y j) z := by
  have r : DifferentiableAt ℝ (fun y => radius y j) z := by
    unfold radius
    apply DifferentiableAt.sqrt <;> first | positivity | fun_prop
  unfold wt
  fun_prop (disch := exact pow_ne_zero 3 (radius_pos hz j).ne')

theorem diff_mass (m : ℕ) {z : ℝ × ℝ} (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ (mass m) z :=
  DifferentiableAt.fun_sum fun j _ => diff_wt hz j

theorem diff_moment (m : ℕ) {z : ℝ × ℝ} (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ (moment m) z :=
  DifferentiableAt.fun_sum fun j _ => (differentiableAt_const _).mul (diff_wt hz j)

theorem joint (m : ℕ) (s : ℝ) {z : ℝ × ℝ} (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ (Function.uncurry (target m)) (s,z) := by
  have h := (diff_mass m hz).comp (s,z) (differentiableAt_snd (𝕜 := ℝ))
  have k := (diff_moment m hz).comp (s,z) (differentiableAt_snd (𝕜 := ℝ))
  simp only [Function.comp_def] at h k
  have d := diff_near (s,z)
  have e := diff_far (s,z)
  change DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => target m x.1 x.2) (s,z)
  simp only [target,first]
  fun_prop (disch := exact (add_pos (near_pos _ _) (far_pos _ _)).ne')

theorem diff_target (m : ℕ) (s : ℝ) {z : ℝ × ℝ} (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ (target m s) z :=
  (joint m s hz).comp z (f := fun x => (s,x)) (by fun_prop)

end
end Max.Hypotheses.PolyMax.Balance.Lattice
