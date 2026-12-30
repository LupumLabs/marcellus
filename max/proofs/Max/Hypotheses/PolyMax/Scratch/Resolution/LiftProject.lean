import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorProject
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightFloor

/-! # Compactifying the separating projection

The extra reciprocal variable now records 1 / (S (1 + ∑ xⱼ²)).
The resulting cubic power offsets the size of every affine weight even
at exceptionally remote roots. Distinctness comes from the nonzero
constant coordinate together with all three positions, and requires
no lower bound on the signed determinant relative to its neighbours.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.LiftProject

open Electrostatics Conditioned Lift FloorProject Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def coordinates (x : Space) (j : Fin 3) : ℝ := x j

def radial (x : Space) : ℝ := 1 + ∑ j, x j ^ 2

def compact (z : Vec n) : ℝ := 1 + ∑ j, z (.inl j) ^ 2

def relative (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  (slope p q x)⁻¹ ^ 3 * (fderiv ℝ (field p q) x).det

def base (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  relative p q x * (radial x)⁻¹ ^ 3

def atRoot (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Slot n → ℝ :=
  Floor.adjoin (slope p q x * radial x)⁻¹ (graph p x)

theorem one (x : Space) : 1 ≤ radial x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem pos (x : Space) : 0 < radial x := zero_lt_one.trans_le (one x)

theorem coord (x : Space) (j : Fin 3) : |coordinates x j| ≤ radial x := by
  have sq : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
    single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [coordinates, radial]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x j + 1)], by nlinarith [sq_nonneg (x j - 1)]⟩

theorem regular (reg : Nondegenerate p q x) (live : ∃ i, q i ≠ 0) :
    base p q x ≠ 0 := by
  have hs := slope_pos live reg.1.1
  have hd := (det_ne_iff_bijective _).mpr reg.2
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs.ne')) hd)
    (pow_ne_zero _ (inv_ne_zero (pos x).ne'))

theorem section_at (reg : Nondegenerate p q x) (live : ∃ i, q i ≠ 0) :
    Floor.Section (Floor.augmented (realSystem p q) (fun z => mass q z * compact z))
      (atRoot p q x) := by
  have eq : compact (graph p x) = radial x := rfl
  rw [atRoot, ← eq, ← mass_eq]
  apply Floor.extend (solve reg)
  · unfold mass compact
    fun_prop
  rw [mass_eq, eq]
  exact (mul_pos (slope_pos live reg.1.1) (pos x)).ne'

theorem projection {s : Finset Space} (reg : ∀ x ∈ s, Nondegenerate p q x)
    (live : ∃ i, q i ≠ 0) :
    ∃ c : Fin 3 → ℕ, (∀ j, c j ≤ (s.card + 1) ^ 2) ∧
      Set.InjOn (fun x => base p q x * affine c (coordinates x)) (s : Set Space) ∧
      ∀ x ∈ s, base p q x * affine c (coordinates x) ≠ 0 := by
  apply separate _ (fun x hx => regular (reg x hx) live)
  intro x _ y _ e
  ext j
  exact congrFun e j

theorem bounded {w : ℕ} {c : Fin 3 → ℕ} (small : ∀ j, c j ≤ 2 ^ w) (x : Space) :
    |affine c (coordinates x)| ≤ (2 : ℝ) ^ (w + 2) * radial x ^ 3 := by
  let T := (2 : ℝ) ^ w * radial x
  have t : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one x)
  have h (j) : |(c j : ℝ) * coordinates x j| ≤ T := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (by exact_mod_cast small j) (coord x j) (abs_nonneg _) (by positivity)
  have sum : ∑ j, |(c j : ℝ) * coordinates x j| ≤ 3 * T := by
    simpa using sum_le_sum (s := univ) (fun j _ => h j)
  rw [affine]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  have cube := pow_le_pow_right₀ (one x) (by decide : 1 ≤ 3)
  rw [pow_one] at cube
  have mul := mul_le_mul_of_nonneg_left cube (show 0 ≤ (2 : ℝ) ^ w by positivity)
  rw [pow_add]
  linarith only [t, (abs_sum_le_sum_abs _ _).trans sum, mul]

theorem small {w L : ℕ} {c : Fin 3 → ℕ} (h : ∀ j, c j ≤ 2 ^ w)
    (low : (2 : ℝ) ^ (L + w + 3) * |relative p q x| ≤ 1) :
    (2 : ℝ) ^ (L + 1) * |base p q x * affine c (coordinates x)| ≤ 1 := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bounded h x) (abs_nonneg _))
    (by positivity)).trans (le_trans (le_of_eq ?_) low)
  rw [base, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (pos x)),
    show L + w + 3 = L + 1 + (w + 2) by omega, pow_add _ (L + 1)]
  have nz := (pos x).ne'
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.LiftProject
