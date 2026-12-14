import Max.Hypotheses.Electrostatics.KernelJetsCertificateRadicals
import Max.Hypotheses.Electrostatics.KernelJetsSymmetry

/-! # Realization of the integer strip certificates

Each list position gives sixteen nodes, counted with multiplicity. The
integer moments and kernel entries recover the weighted sums on the sphere
after multiplication by positive factors.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

set_option autoImplicit false
noncomputable section

open JetControl Cubic Cubic.Orbit
open scoped RealInnerProductSpace

private theorem valid_iff (x : Site) :
    valid x = true ↔ x.a + x.b + x.c = 5120 ∧
      (x.a * x.b = 0 ∨ 10 * x.c ≤ 5120) ∧ 0 < x.w := by
  simp only [valid, decide_eq_true_eq]

private theorem total (x : Site) (hx : valid x = true) :
    (x.a : ℝ) / 5120 + x.b / 5120 + x.c / 5120 = 1 := by
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, ((valid_iff x).mp hx).1]
  norm_num

def point (x : Site) (hx : valid x = true) : UnitNode Ambient :=
  ⟨!₂[Real.sqrt (x.a / 5120), Real.sqrt (x.b / 5120), Real.sqrt (x.c / 5120)], by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]
    change Real.sqrt ((x.a : ℝ) / 5120) ^ 2 + Real.sqrt ((x.b : ℝ) / 5120) ^ 2 +
      Real.sqrt ((x.c : ℝ) / 5120) ^ 2 = 1
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), total x hx]⟩

private theorem point_x (x : Site) (hx : valid x = true) :
    (point x hx).val 0 ^ 2 = x.a / 5120 :=
  Real.sq_sqrt (by positivity : 0 ≤ (x.a : ℝ) / 5120)

private theorem point_y (x : Site) (hx : valid x = true) :
    (point x hx).val 1 ^ 2 = x.b / 5120 :=
  Real.sq_sqrt (by positivity : 0 ≤ (x.b : ℝ) / 5120)

private theorem point_z (x : Site) (hx : valid x = true) :
    (point x hx).val 2 ^ 2 = x.c / 5120 :=
  Real.sq_sqrt (by positivity : 0 ≤ (x.c : ℝ) / 5120)

abbrev Perm := Bool × Signs

private theorem coords (x : Site) (hx : valid x = true) (i : Perm) :
    let u := (node (point x hx) i).val
    u 2 ^ 2 = x.c / 5120 ∧
      ((u 0 ^ 2 = x.a / 5120 ∧ u 1 ^ 2 = x.b / 5120) ∨
       (u 1 ^ 2 = x.a / 5120 ∧ u 0 ^ 2 = x.b / 5120)) := by
  constructor
  · change (Orbit.sign i.2.2.2 * (point x hx).val 2) ^ 2 = _
    rw [mul_pow, sign_sq, one_mul, point_z]
  · rcases i with ⟨_ | _, s⟩
    · right
      change (Orbit.sign s.2.1 * (point x hx).val 0) ^ 2 = _ ∧
        (Orbit.sign s.1 * (point x hx).val 1) ^ 2 = _
      simp only [mul_pow, sign_sq, one_mul, point_x, point_y, and_self]
    · left
      change (Orbit.sign s.1 * (point x hx).val 0) ^ 2 = _ ∧
        (Orbit.sign s.2.1 * (point x hx).val 1) ^ 2 = _
      simp only [mul_pow, sign_sq, one_mul, point_x, point_y, and_self]

private theorem cross_sq (x : Site) (hx : valid x = true) (i : Perm) :
    let u := (node (point x hx) i).val
    u 0 ^ 2 * u 1 ^ 2 = x.a / 5120 * (x.b / 5120) := by
  rcases (coords x hx i).2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only <;> rw [ha, hb]
  exact mul_comm _ _

theorem on_strip (x : Site) (hx : valid x = true) (i : Perm) :
    let u := (node (point x hx) i).val
    xy u = 0 ∨ u 2 ^ 2 ≤ 1 / 10 := by
  rcases ((valid_iff x).mp hx).2.1 with h | h
  · left
    have h' : (x.a : ℝ) * x.b = 0 := by exact_mod_cast h
    apply (sq_eq_zero_iff).mp
    change ((node (point x hx) i).val 0 * (node (point x hx) i).val 1) ^ 2 = 0
    rw [mul_pow, cross_sq, div_mul_div_comm, h', zero_div]
  · right
    rw [(coords x hx i).1]
    have h' : 10 * (x.c : ℝ) ≤ 5120 := by exact_mod_cast h
    linarith

theorem moment_R (x : Site) (hx : valid x = true) (i : Perm) :
    5120 ^ 2 * (x.w * R (node (point x hx) i).val) = (horizontal x : ℝ) := by
  rw [R_apply, mul_assoc (8 : ℝ), cross_sq, (coords x hx i).1,
    show 1 - (x.c : ℝ) / 5120 = x.a / 5120 + x.b / 5120 from
      sub_eq_of_eq_add (total x hx).symm]
  unfold horizontal
  push_cast
  ring

theorem moment_P (x : Site) (hx : valid x = true) (i : Perm) :
    (8 * 5120 ^ 2) * (x.w * P₄ ((node (point x hx) i).val 2)) = (fourth x : ℝ) := by
  rw [P₄, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, (coords x hx i).1]
  unfold fourth
  push_cast
  ring

private theorem swap (f : ℝ → ℝ) (x y z : ℝ) :
    signedSum f x y z = signedSum f y x z := by
  simp only [signedSum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [add_comm (Orbit.sign _ * x) (Orbit.sign _ * y)]

private theorem orbit (f : ℝ → ℝ) (u : Ambient) (v : UnitNode Ambient) :
    (∑ i, f ⟪u, (node v i).val⟫) =
      signedSum f (u 0 * v.val 0) (u 1 * v.val 1) (u 2 * v.val 2) +
      signedSum f (u 0 * v.val 1) (u 1 * v.val 0) (u 2 * v.val 2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  apply congrArg₂ (· + ·) <;>
    apply Finset.sum_congr rfl <;> intro i _ <;>
    rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_three] <;>
    simp only [Real.inner_apply, ← mul_assoc, mul_comm (u _) (v.val _)] <;> rfl

private theorem prod_sq {a b : ℕ} {x y : ℝ}
    (hx : x ^ 2 = a / 5120) (hy : y ^ 2 = b / 5120) :
    (x * y) ^ 2 = ((a * b : ℕ) : ℝ) / 5120 ^ 2 := by
  rw [mul_pow, hx, hy, div_mul_div_comm, Nat.cast_mul, sq]

theorem weight_pos (x : Site) (hx : valid x = true) : 0 < (x.w : ℝ) := by
  exact_mod_cast ((valid_iff x).mp hx).2.2

/-- Each row entry gives the kernel sum against one orbit, at any representative
of the testing orbit. The two horizontal orientations exchange the summands. -/
theorem entry_spec {n : ℕ} (hn : Even n) (x y : Site) (hx : valid x = true)
    (hy : valid y = true) (i : Perm) :
    (n.factorial : ℝ) * 5120 ^ n *
      (∑ k, (poly n).eval ⟪(node (point x hx) i).val, (node (point y hy) k).val⟫) =
      8 * (entry n x y : ℝ) := by
  let u := (node (point x hx) i).val
  let v := point y hy
  let f := fun t => (poly n).eval t
  change _ * (∑ k, f ⟪u, (node v k).val⟫) = _
  rw [orbit f u v, entry, Int.cast_add, mul_add, mul_add]
  obtain ⟨hz, h⟩ := coords x hx i
  have h₃ := prod_sq hz (point_z y hy)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact congrArg₂ (· + ·)
      (signed_spec hn _ _ _ _ _ _ (prod_sq h₁ (point_x y hy)) (prod_sq h₂ (point_y y hy)) h₃)
      (signed_spec hn _ _ _ _ _ _ (prod_sq h₁ (point_y y hy)) (prod_sq h₂ (point_x y hy)) h₃)
  · rw [swap f (u 0 * v.val 0), swap f (u 0 * v.val 1), add_comm]
    exact congrArg₂ (· + ·)
      (signed_spec hn _ _ _ _ _ _ (prod_sq h₁ (point_x y hy)) (prod_sq h₂ (point_y y hy)) h₃)
      (signed_spec hn _ _ _ _ _ _ (prod_sq h₁ (point_y y hy)) (prod_sq h₂ (point_x y hy)) h₃)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate
