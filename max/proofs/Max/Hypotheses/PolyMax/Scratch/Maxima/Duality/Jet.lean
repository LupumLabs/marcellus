import Max.Hypotheses.PolyMax.Offplane.Hessian

/-! # Paired jets for the two-point test

At each test point we keep the gradient and the symmetric matrix S = (H + tr(H) I)/3
in place of the planar Hessian H. This is an invertible linear coordinate change. It
makes the matrix slot of a nonsingular unit source positive semidefinite of rank one. The
ambient realization and the sign of the gradient are checked in `Actual`.

The Euclidean radius is explicit. The product norm on ℝ × ℝ is used only for topology.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Jet

open Finset Module
set_option autoImplicit false
noncomputable section

/-- Cartesian coordinates in a plane. -/
abbrev V := ℝ × ℝ

/-- A symmetric two by two matrix in the order xx, xy, yy. -/
abbrev Sym := ℝ × ℝ × ℝ

/-- Gradient and S coordinates at one point. -/
abbrev One := V × Sym

/-- Jets at two prescribed test points. No value slot is needed. -/
abbrev Two := One × One

/-- The Euclidean inner product in our coordinates. -/
def dot (z w : V) : ℝ := z.1 * w.1 + z.2 * w.2

/-- Euclidean radius. -/
def radius (z : V) : ℝ := √(z.1 ^ 2 + z.2 ^ 2)

/-- The rank-one symmetric product of z with itself. -/
def outer (z : V) : Sym := (z.1 ^ 2, z.1 * z.2, z.2 ^ 2)

/-- The trace as a linear form. -/
def tr : Sym →ₗ[ℝ] ℝ where
  toFun S := S.1 + S.2.2
  map_add' S T := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c S := by simp [mul_add]

/-- Evaluation of the quadratic form on w. -/
def quad (w : V) : Sym →ₗ[ℝ] ℝ where
  toFun S := S.1 * w.1 ^ 2 + 2 * S.2.1 * w.1 * w.2 + S.2.2 * w.2 ^ 2
  map_add' S T := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c S := by simp; ring

/-- Convert S to the Hessian 3 S − tr(S) I. The inverse sends H to (H + tr(H) I)/3. -/
def hess : Sym ≃ₗ[ℝ] Sym where
  toFun S := (2 * S.1 - S.2.2, 3 * S.2.1, 2 * S.2.2 - S.1)
  invFun H := ((2 * H.1 + H.2.2) / 3, H.2.1 / 3, (2 * H.2.2 + H.1) / 3)
  left_inv S := by ext <;> dsimp <;> ring
  right_inv H := by ext <;> dsimp <;> ring
  map_add' S T := by ext <;> simp <;> ring
  map_smul' c S := by ext <;> simp <;> ring

/-- Linear equivalence with the usual pair of gradients and Hessians. -/
def ordinary : Two ≃ₗ[ℝ] Two :=
  let e := (LinearEquiv.refl ℝ V).prodCongr hess
  e.prodCongr e

/-- Strictly negative quadratic form away from the origin. -/
def Neg (S : Sym) : Prop := ∀ w : V, w ≠ 0 → quad w S < 0

/-- Dominance in the sense of Apart. -/
def Dominant (J : One) : Prop := J.1 = 0 ∧ Neg J.2

/-- A critical jet with negative definite Hessian. -/
def MaxJet (J : One) : Prop := J.1 = 0 ∧ Neg (hess J.2)

/-- The paired space has dimension ten. -/
theorem dim_two : finrank ℝ Two = 10 := by
  norm_num [Two, One, V, Sym, finrank_prod]

theorem tr_apply (S : Sym) : tr S = S.1 + S.2.2 := rfl

theorem quad_apply (w : V) (S : Sym) :
    quad w S = S.1 * w.1 ^ 2 + 2 * S.2.1 * w.1 * w.2 + S.2.2 * w.2 ^ 2 := rfl

/-- S and the planar Hessian have the same trace. -/
theorem trace_hess (S : Sym) : tr (hess S) = tr S := by
  simp only [tr_apply, hess, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  ring

theorem quad_hess (w : V) (S : Sym) :
    quad w (hess S) = 3 * quad w S - tr S * dot w w := by
  simp only [quad_apply, tr_apply, dot, hess, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  ring

theorem radius_sq (z : V) : radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem radius_pos {z : V} (hz : z ≠ 0) : 0 < radius z := by
  apply Real.sqrt_pos.mpr
  by_cases h : z.1 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (fun h' => hz (Prod.ext h h')))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem radius_smul {t : ℝ} (ht : 0 ≤ t) (z : V) : radius (t • z) = t * radius z := by
  unfold radius
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]

theorem outer_smul (t : ℝ) (z : V) : outer (t • z) = t ^ 2 • outer z := by
  ext <;> simp [outer] <;> ring

theorem tr_outer (z : V) : tr (outer z) = radius z ^ 2 := (radius_sq z).symm

theorem quad_outer (w z : V) : quad w (outer z) = dot z w ^ 2 := by
  rw [quad_apply]
  unfold dot outer
  dsimp
  ring

/-- Every strict Hessian maximum is dominant. The converse need not hold. -/
theorem dominant_of_max {J : One} (h : MaxJet J) : Dominant J := by
  have hx := h.2 (1, 0) (by simp)
  have hy := h.2 (0, 1) (by simp)
  have trneg : tr J.2 < 0 := by
    rw [← trace_hess, tr_apply]
    simpa [quad_apply] using add_neg hx hy
  refine ⟨h.1, fun w hw => ?_⟩
  have hn := h.2 w hw
  rw [quad_hess] at hn
  have sign : 0 ≤ dot w w := by
    unfold dot
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  linarith only [hn, mul_nonpos_of_nonpos_of_nonneg trneg.le sign]

/-- Jet of a unit source at displacement d from the observation point. -/
def atom (d : V) : One :=
  ((1 / radius d ^ 3) • d, (1 / radius d ^ 5) • outer d)

/-- A single positive unit source at p, observed at x and y. -/
def source (x y p : V) : Two := (atom (p - x), atom (p - y))

/-- All sites contribute linearly in their strengths to a jet. -/
def load {n : ℕ} (p : Fin n → V) (x : V) : (Fin n → ℝ) →ₗ[ℝ] One where
  toFun q := ∑ j, q j • atom (p j - x)
  map_add' q q' := by simp [add_smul, sum_add_distrib]
  map_smul' c q := by simp [smul_sum, mul_smul]

/-- The complete paired jet as a linear function of the charges. -/
def paired {n : ℕ} (p : Fin n → V) (x y : V) : (Fin n → ℝ) →ₗ[ℝ] Two :=
  (load p x).prod (load p y)

/-- Explicit linear superposition of the unit jets. -/
theorem paired_eq {n : ℕ} (p : Fin n → V) (x y : V) (q : Fin n → ℝ) :
    paired p x y q = ∑ j, q j • source x y (p j) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  rw [Prod.snd_sum]
  rfl

/-- The trace of the unit jet is the usual inverse cube. -/
theorem tr_atom {d : V} (hd : d ≠ 0) : tr (atom d).2 = 1 / radius d ^ 3 := by
  rw [atom, map_smul, tr_outer, smul_eq_mul]
  have := radius_pos hd
  field_simp

/-- The ordinary Hessian in a direction w of the unit jet. -/
theorem hess_atom {d : V} (hd : d ≠ 0) (w : V) :
    quad w (hess (atom d).2) =
      3 * dot d w ^ 2 / radius d ^ 5 - dot w w / radius d ^ 3 := by
  rw [quad_hess, tr_atom hd, atom, map_smul, quad_outer, smul_eq_mul]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Jet
