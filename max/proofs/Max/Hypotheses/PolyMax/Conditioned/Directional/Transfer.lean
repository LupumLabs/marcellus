import Max.Hypotheses.PolyMax.Conditioned.Directional.Kelvin
import Max.Hypotheses.PolyMax.Conditioned.Directional.Walk

/-! # Transfer of signed projection bounds to two distant spheres

Each passage across one dyadic annulus loses at most a fixed number
of bits per site. On a long gap this cost is paid for by the gain in
the Taylor error on both sides of the gap.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n e : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {b : Space →L[ℝ] ℝ}
  {x c u v : Space} {r W : ℝ}

/-- A bound at precision loss e, relative to a fixed physical unit W. -/
def Bound (p : Fin n → Space) (q : Fin n → ℝ) (b : Space →L[ℝ] ℝ)
    (x : Space) (r : ℝ) (e : ℕ) (W : ℝ) : Prop :=
  ∀ y, dist y x ≤ r → |b (field p q y)| ≤ (2:ℝ)^e * W

namespace Bound

theorem mono {s : ℝ} {k : ℕ} (h : Bound p q b x r e W)
    (hw : 0 ≤ W) (hs : s ≤ r) (hk : e ≤ k) : Bound p q b x s k W := by
  intro y hy
  exact (h y (hy.trans hs)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hk) hw)

private theorem quad (h : Bound p q b x r e W) (hr : 0 < r)
    (far : ∀ i, 8*r ≤ dist x (p i)) : Bound p q b x (4*r) (e+132*n) W := by
  obtain ⟨v,hv⟩ := dual b
  have hx (z) : ⟪v,z⟫ = b z := (real_inner_comm ..).trans (hv z)
  intro y hy
  have a := Angular.quadruple (p := p) (q := q) (b := v) hr far
    (W := 2^e * W) (fun z hz => by rw [hx]; exact h z hz) y hy
  rw [hx,Fintype.card_fin, ← pow_mul, ← mul_assoc,← pow_add,Nat.add_comm] at a
  exact a

/-- Initial enlargement up to a small fixed fraction of the clearance. -/
theorem grow (hr : 0 < r) (far : ∀ i, 4*r ≤ dist x (p i)) (k : ℕ)
    (h : Bound p q b x (r/2^k) e W) :
    Bound p q b x r (e+132*n*k) W := by
  induction k generalizing r with
  | zero => simpa using h
  | succ k ih =>
    have h' : Bound p q b x ((r/2)/2^k) e W := by
      rwa [div_div, mul_comm (2:ℝ), ← pow_succ]
    have a := ih (r := r/2) (by positivity) (fun i => by linarith [far i]) h'
    have qd := a.quad (by positivity) (fun i => by linarith [far i])
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact fun y hy => qd y (by linarith)

/-- Move one octave, allowing unrestricted angular motion. -/
private theorem band (hr : 0 < r)
    (clear : ∀ i, dist c (p i) ≤ r/8 ∨ 4*r ≤ dist c (p i))
    (hu : ‖u‖ = r) (hv : r/2 ≤ ‖v‖) (hv' : ‖v‖ ≤ 2*r)
    (h : Bound p q b (c+u) (r/64) e W) :
    Bound p q b (c+v) (‖v‖/64) (e + 132*n*257) W := by
  have boost (z : Space) (l : r/4 ≤ ‖z‖) (m : ‖z‖ ≤ 2*r) (i : Fin n) :
      8*(r/64) ≤ dist (c+z) (p i) := by
    have dz : dist (c+z) c = ‖z‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    rcases clear i with a|a
    · linarith [dist_triangle_right (c+z) c (p i)]
    linarith [dist_triangle_left c (p i) (c+z)]
  let P (k : ℕ) (z : Space) := Bound p q b (c+z) (r/64) (e + 132*n*k) W
  have a : P 256 v := by
    apply walk hr hu hv hv' P (by simpa [P] using h)
    intro k z w l m d start
    have qd := quad (show Bound p q b (c+z) (r/64) (e+132*n*k) W from start)
      (by positivity) (boost z l m)
    intro y hy
    rw [Nat.mul_succ, ← Nat.add_assoc]
    apply qd
    have eq : dist (c+z) (c+w) = dist z w := dist_add_left _ _ _
    linarith [dist_triangle_right y (c+z) (c+w)]
  have qd := quad (show Bound p q b (c+v) (r/64) (e+132*n*256) W from a)
    (by positivity) (boost v (by linarith) hv')
  rw [show 257 = 256+1 from rfl,Nat.mul_succ, ← Nat.add_assoc]
  exact fun y hy => qd y (by linarith)

/-- Control both boundary spheres from a single local ball. The number
of dyadic layers is arbitrary and no angular cutoff is needed. -/
theorem spheres (hr : 0 < r) (g : ℕ)
    (clear : ∀ i, dist c (p i) ≤ r/2^g/8 ∨ 4*(2^g*r) ≤ dist c (p i))
    (hu : ‖u‖ = r) (h : Bound p q b (c+u) (r/64) e W) :
    ∀ v : Space, ‖v‖ = 2^g*r ∨ ‖v‖ = r/2^g →
      Bound p q b (c+v) (‖v‖/64) (e + 132*n*257*(g+1)) W := by
  induction g with
  | zero =>
    simp only [pow_zero,one_mul,div_one,or_self,Nat.zero_add,Nat.mul_one] at clear ⊢
    intro v hv
    exact band hr clear hu (by linarith) (by linarith) h
  | succ g ih =>
    have param : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
    have a : r ≤ 2^g*r := le_mul_of_one_le_left hr.le param
    have bnd : r/2^g ≤ r := div_le_self hr.le param
    have clear' (i) : dist c (p i) ≤ r/2^g/8 ∨ 4*(2^g*r) ≤ dist c (p i) := by
      specialize clear i
      rw [pow_succ, ← div_div] at clear
      rcases clear with small|large
      · exact Or.inl (by linarith [show 0 < r/2^g by positivity])
      exact Or.inr (by linarith)
    specialize ih clear'
    intro v hv
    have step (R : ℝ) (lo : r/2^g ≤ R) (hi : R ≤ 2^g*r)
        (test : R = 2^g*r ∨ R = r/2^g)
        (down : R/2 ≤ ‖v‖) (up : ‖v‖ ≤ 2*R) :
        Bound p q b (c+v) (‖v‖/64) (e + 132*n*257*(g+1+1)) W := by
      have pos : 0 < R := (by positivity : 0 < r/2^g).trans_le lo
      let w := (R/r) • u
      have nw : ‖w‖ = R := by
        rw [show w = (R/r) • u from rfl, norm_smul, Real.norm_of_nonneg (by positivity),hu,
          div_mul_cancel₀ _ hr.ne']
      have rule (i) : dist c (p i) ≤ R/8 ∨ 4*R ≤ dist c (p i) := by
        rcases clear' i with h|h
        · exact Or.inl (by linarith)
        exact Or.inr (by linarith)
      have z := ih w (by rwa [nw])
      rw [nw] at z
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact band pos rule nw down up z
    rw [pow_succ, ← div_div] at hv
    rcases hv with eq|eq
    · exact step _ (bnd.trans a) le_rfl (Or.inl rfl) (by linarith) (by linarith)
    exact step _ le_rfl (bnd.trans a) (Or.inr rfl) (by linarith)
      (by linarith [show 0 < r/2^g by positivity])

end Bound
end
end Max.Hypotheses.PolyMax.Conditioned.Directional
