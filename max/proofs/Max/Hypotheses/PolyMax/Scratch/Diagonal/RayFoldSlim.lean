import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPatch

/-! # Injectivity without a condition on the ray direction

Equal projections force the difference of values into one coordinate
axis. A broad component of the kernel vector on that axis, together
with the two chord inequalities, then contradicts small diameter.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSlim

open Electrostatics (field)
open RayAtlas RayNormal RayFoldPatch RayRadial Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {u v e : Space} {S : Set Space} {k : Fin 3} {R g : ℝ}

structure Slim (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space)
    (k : Fin 3) (R g : ℝ) : Prop where
  radius : 0 < R
  gain : 0 < g
  small : ∀ x ∈ S, ∀ y ∈ S, 8*dist x y ≤ R
  stretch : ∀ x ∈ S, ∀ y ∈ S, g*dist x y ≤ ‖field p q x - field p q y‖
  normal : ∀ x ∈ S, ∃ e, Axis p q x e ∧ 1 ≤ 4*|e k| ∧
    ∀ y ∈ S, R * |⟪field p q x - field p q y,e⟫| ≤ g * dist x y ^ 2

theorem coordinate (same : drop k u = drop k v) (view : 1 ≤ 4*|e k|) :
    ‖u-v‖ ≤ 4 * |⟪u-v,e⟫| := by
  have a : u (k+1) = v (k+1) := congrArg Prod.fst same
  have b : u (k+2) = v (k+2) := congrArg Prod.snd same
  have line : u-v = (u k - v k) • RayAdjugate.basis k := by
    ext j
    fin_cases k <;> fin_cases j <;> simp_all [RayAdjugate.basis]
  rw [line,norm_smul,Real.norm_eq_abs,real_inner_smul_left,RayFoldProjection.component,
    abs_mul,show ‖RayAdjugate.basis k‖ = 1 by simp [RayAdjugate.basis]]
  linarith only [mul_le_mul_of_nonneg_left view (abs_nonneg (u k-v k))]

theorem injective (h : Slim p q S k R g) :
    InjOn (RayFoldProjection.image p q k) S := by
  intro x hx y hy same
  by_contra ne
  obtain ⟨e,_,view,c⟩ := h.normal x hx
  have v := coordinate (u := field p q x) (v := field p q y) same view
  have pos := mul_pos h.gain (dist_pos.mpr ne)
  have b := mul_le_mul_of_nonneg_left ((h.stretch x hx y hy).trans v) h.radius.le
  have d := mul_le_mul_of_nonneg_left (h.small x hx y hy) pos.le
  linarith only [b,c y hy,d,mul_pos pos h.radius]

theorem patch (h : Slim p q S k R g) : Patch p q S k R g := by
  refine ⟨h.radius,h.gain,injective h,?_,h.stretch,h.normal⟩
  intro x hx y hy
  linarith only [h.small x hx y hy,h.radius]

theorem charge (h : Slim p q S k R g) (legal : S ⊆ Domain p q) (A : Atlas S) :
    RayApart.charge p q S ≤ 24576 :=
  RayFoldPatch.charge (patch h) legal A

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSlim
