import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSign

/-! # Transporting jets under a direct similarity

In the coordinates of a displacement d, multiply planar vectors by the
conjugate of d. The moment slot is transformed by congruence. An extra
factor of |d|² on the gradient slot puts both slots on the same scale.
Every source column then transforms by the common factor |d|⁵.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeTurn

open Jet Dipole DependRays ConverseSigned

set_option autoImplicit false
noncomputable section

variable {d : V}

def turn (d : V) : V →ₗ[ℝ] V where
  toFun z := (dot d z, area d z)
  map_add' _ _ := by ext <;> simp [dot,area] <;> ring
  map_smul' _ _ := by ext <;> simp [dot,area] <;> ring

def matrix (d : V) : Sym →ₗ[ℝ] Sym where
  toFun m :=
    (d.1 ^ 2 * m.1 + 2 * d.1 * d.2 * m.2.1 + d.2 ^ 2 * m.2.2,
      -d.1 * d.2 * m.1 + (d.1 ^ 2 - d.2 ^ 2) * m.2.1 + d.1 * d.2 * m.2.2,
      d.2 ^ 2 * m.1 - 2 * d.1 * d.2 * m.2.1 + d.1 ^ 2 * m.2.2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

def action (d : V) : Jet.One →ₗ[ℝ] Jet.One :=
  (radius d ^ 2 • turn d).prodMap (matrix d)

def both (d : V) : Two →ₗ[ℝ] Two := (action d).prodMap (action d)

theorem length (d z : V) : radius (turn d z) = radius d * radius z := by
  have hd : 0 ≤ radius d := Real.sqrt_nonneg _
  have hz : 0 ≤ radius z := Real.sqrt_nonneg _
  have h : 0 ≤ radius (turn d z) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ h (mul_nonneg hd hz)).mp
  rw [mul_pow, radius_sq, radius_sq, radius_sq]
  simp [turn,dot,area]
  ring

theorem injective (hd : d ≠ 0) : Function.Injective (turn d) := by
  intro u v e
  have eq := length d (u-v)
  rw [map_sub,e,sub_self, show radius 0 = 0 by simp [radius]] at eq
  by_contra ne
  exact (mul_pos (radius_pos hd) (radius_pos (sub_ne_zero.mpr ne))).ne eq

theorem det (d z w : V) : area (turn d z) (turn d w) = radius d ^ 2 * area z w := by
  rw [radius_sq]
  simp [turn,area,dot]
  ring

theorem matrix_outer (d z : V) : matrix d (outer z) = outer (turn d z) := by
  ext <;> simp [turn,matrix,area,dot,outer] <;> ring

theorem matrix_comp (d : V) (m : Sym) :
    matrix (d.1,-d.2) (matrix d m) = (radius d ^ 2) ^ 2 • m := by
  rw [radius_sq]
  ext <;> simp [matrix] <;> ring

theorem faithful (hd : d ≠ 0) : Function.Injective (action d) := by
  have r := (radius_pos hd).ne'
  intro u v e
  change (radius d ^ 2 • turn d u.1, matrix d u.2) =
    (radius d ^ 2 • turn d v.1, matrix d v.2) at e
  obtain ⟨g,h⟩ := Prod.mk.inj e
  have e' := congrArg (matrix (d.1,-d.2)) h
  rw [matrix_comp,matrix_comp] at e'
  exact Prod.ext (injective hd (smul_right_injective V (pow_ne_zero 2 r) g))
    (smul_right_injective Sym (pow_ne_zero 2 (pow_ne_zero 2 r)) e')

theorem pair_injective (hd : d ≠ 0) : Function.Injective (both d) :=
  fun _ _ e => Prod.ext (faithful hd (congrArg Prod.fst e)) (faithful hd (congrArg Prod.snd e))

theorem round (d : V) : action d roundJet = radius d ^ 2 • roundJet := by
  rw [radius_sq]
  ext <;> simp [roundJet,action,matrix,radius_sq]
  ring

theorem atom_eq (hd : d ≠ 0) (z : V) :
    action d (atom z) = radius d ^ 5 • atom (turn d z) := by
  have pos := radius_pos hd
  simp only [action,atom,LinearMap.prodMap_apply,LinearMap.smul_apply,map_smul,
    matrix_outer,length,Prod.smul_mk,smul_smul,mul_pow]
  congr 2 <;> field_simp

theorem tangent_eq (hd : d ≠ 0) {z : V} (hz : z ≠ 0) (w : V) :
    action d (tangent z w) = radius d ^ 5 • tangent (turn d z) (turn d w) := by
  have n : turn d z ≠ 0 := (injective hd).ne hz |>.trans_eq (map_zero _)
  have left := (LinearMap.toContinuousLinearMap (action d)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (deriv_atom hz w)
  have right := (deriv_atom n (turn d w)).const_smul (radius d ^ 5)
  refine HasDerivAt.unique left ?_
  convert! right using 1
  funext t
  simp [atom_eq hd]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeTurn
