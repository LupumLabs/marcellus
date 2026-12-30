import Max.Hypotheses.PolyMax.Offplane.Hessian

/-! # One variable Coulomb charge and the circle test

The distinguished label `k` is the pole. Its charge is changed with `Function.update`.
The value zero removes its contribution to the background. Even at charge zero,
equilibria exclude the pole itself, so that the radius is always positive.

`charge` is the only candidate strength for which a given point is an equilibrium.
`Point` is the test for a nondegenerate maximum on the circle. The angular derivative
vanishes and the second variation on the circle is strictly negative. Neither test
requires positivity of the candidate strength. `Maximum` is the in-plane maximum
predicate from the global reduction, expanded here to keep inquiries independent.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge

open Electrostatics Finset Challenge Offplane Function
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v x u : Space} {b a : ℝ}

/-- A nondegenerate in-plane maximum of the actual potential. -/
def Maximum (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) (x : Space) : Prop :=
  x ∈ equilibria q p ∧ ⟪v, x⟫ = b ∧
    ∀ z : Space, ⟪v, z⟫ = 0 → z ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![z, z] < 0

/-- Radius squared times the radial derivative of the background potential. -/
def charge (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (x : Space) : ℝ :=
  -dist x (p k) * ⟪field p (update q k 0) x, x - p k⟫

/-- Angular stationarity of the background on the circle about the pole. -/
def Angular (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v x : Space) : Prop :=
  ∀ z : Space, ⟪v, z⟫ = 0 → ⟪x - p k, z⟫ = 0 → ⟪field p (update q k 0) x, z⟫ = 0

/-- Circle stationarity with strictly negative second variation on the circle.
The normal multiplier is the critical charge divided by the cube of the radius. -/
def Point (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (x : Space) : Prop :=
  (∀ j, x ≠ p j) ∧ ⟪v, x⟫ = b ∧ Angular p q k v x ∧
    ∀ z : Space, ⟪v, z⟫ = 0 → ⟪x - p k, z⟫ = 0 → z ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (update q k 0) p) x ![z, z] <
        charge p q k x / dist x (p k) ^ 3 * ‖z‖ ^ 2

private theorem sum_change {E : Type*} [AddCommGroup E] (F : Fin n → ℝ → E)
    (q : Fin n → ℝ) (k : Fin n) (a c : ℝ) :
    (∑ j, F j (update q k a j)) =
      (∑ j, F j (update q k c j)) + (F k a - F k c) := by
  rw [← add_sum_erase _ (fun j => F j (update q k a j)) (mem_univ k),
    ← add_sum_erase _ (fun j => F j (update q k c j)) (mem_univ k)]
  have same : (∑ j ∈ univ.erase k, F j (update q k a j)) =
      ∑ j ∈ univ.erase k, F j (update q k c j) :=
    sum_congr rfl fun j hj => by simp [update_of_ne (ne_of_mem_erase hj)]
  rw [same, update_self, update_self]
  abel

/-- Changing a single charge adds the corresponding multiple of the reciprocal radius. -/
theorem potential_change (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n)
    (a c : ℝ) (x : Space) :
    potential (update q k a) p x =
      potential (update q k c) p x + (a - c) / dist x (p k) := by
  rw [sub_div]
  exact sum_change (fun j t => t / dist x (p j)) q k a c

/-- The change of the field is radial. -/
theorem field_change (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n)
    (a c : ℝ) (x : Space) :
    field p (update q k a) x = field p (update q k c) x +
      ((a - c) / dist x (p k) ^ 3) • (x - p k) := by
  rw [sub_div, sub_smul]
  exact sum_change (fun j t => (t / dist x (p j) ^ 3) • (x - p j)) q k a c

/-- The radial rank one term and the isotropic term in the potential Hessian. -/
theorem hessian_change (away : ∀ j, x ≠ p j) (q : Fin n → ℝ) (k : Fin n)
    (a c : ℝ) (u : Space) :
    iteratedFDeriv ℝ 2 (potential (update q k a) p) x ![u, u] =
      iteratedFDeriv ℝ 2 (potential (update q k c) p) x ![u, u] +
        (3 * (a - c) / dist x (p k) ^ 5 * ⟪x - p k, u⟫ ^ 2 -
          (a - c) / dist x (p k) ^ 3 * ‖u‖ ^ 2) := by
  rw [hessian_self away, hessian_self away]
  simp only [weight]
  rw [sum_change (fun j t => t / dist x (p j) ^ 5 * ⟪x - p j, u⟫ ^ 2) q k a c,
    sum_change (fun j t => t / dist x (p j) ^ 3) q k a c]
  ring

/-- The pole charge at an equilibrium is uniquely determined by the background. -/
theorem charge_eq (he : x ∈ equilibria (update q k a) p) : charge p q k x = a := by
  have h := mem_iff.mp he
  have hr := dist_ne_zero.mpr (h.1 k)
  have eq := congrArg (fun z => ⟪z, x - p k⟫) h.2
  simp only [field_change p q k a 0, sub_zero, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, inner_zero_left] at eq
  unfold charge
  rw [eq_neg_of_add_eq_zero_left eq]
  field_simp

/-- The tangential derivatives agree at every charge. -/
theorem angular (he : x ∈ equilibria (update q k a) p) (v : Space) : Angular p q k v x := by
  intro z _ hz
  have eq := congrArg (fun y => ⟪y, z⟫) (mem_iff.mp he).2
  simpa only [field_change p q k a 0, inner_add_left, real_inner_smul_left, hz,
    mul_zero, add_zero, inner_zero_left] using eq

/-- At the candidate charge a zero angular derivative suffices for equilibrium.
Coplanarity is needed to control the normal component of the field. -/
theorem equilibrium (level : ∀ j, ⟪v, p j⟫ = b) (plane : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (h : Angular p q k v x) :
    x ∈ equilibria (update q k (charge p q k x)) p := by
  let F := field p (update q k (charge p q k x)) x
  have hF : F = field p (update q k 0) x +
      (charge p q k x / dist x (p k) ^ 3) • (x - p k) := by
    simpa using field_change p q k (charge p q k x) 0 x
  have hv : ⟪v, F⟫ = 0 := by
    simp only [F, field, inner_sum, real_inner_smul_right, inner_sub_right, plane, level,
      sub_self, mul_zero, sum_const_zero]
  have hr := dist_ne_zero.mpr (away k)
  have hu : ⟪x - p k, F⟫ = 0 := by
    rw [real_inner_comm, hF, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← dist_eq_norm, charge]
    field_simp
    ring
  refine mem_iff.mpr ⟨away, (inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
  change ⟪F, F⟫ = 0
  conv_lhs => lhs; rw [hF]
  rw [inner_add_left, real_inner_smul_left, hu, h F hv hu, mul_zero, add_zero]

/-- The circle test on the background is exactly equilibrium and tangential negativity
of the charged Hessian at the candidate strength. -/
theorem point_iff (level : ∀ j, ⟪v, p j⟫ = b) :
    Point p q k v b x ↔
      x ∈ equilibria (update q k (charge p q k x)) p ∧ ⟪v, x⟫ = b ∧
        ∀ z : Space, ⟪v, z⟫ = 0 → ⟪x - p k, z⟫ = 0 → z ≠ 0 →
          iteratedFDeriv ℝ 2 (potential (update q k (charge p q k x)) p) x ![z, z] < 0 := by
  have test (away : ∀ j, x ≠ p j) (z : Space) (hz : ⟪x - p k, z⟫ = 0) :
      iteratedFDeriv ℝ 2 (potential (update q k (charge p q k x)) p) x ![z, z] < 0 ↔
        iteratedFDeriv ℝ 2 (potential (update q k 0) p) x ![z, z] <
          charge p q k x / dist x (p k) ^ 3 * ‖z‖ ^ 2 := by
    rw [hessian_change away q k _ 0, hz, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_sub, ← sub_eq_add_neg, sub_zero, sub_lt_zero]
  constructor
  · rintro ⟨away, plane, h, ht⟩
    exact ⟨equilibrium level plane away h, plane,
      fun z hv hz hn => (test away z hz).mpr (ht z hv hz hn)⟩
  · rintro ⟨he, plane, ht⟩
    have away := (mem_iff.mp he).1
    exact ⟨away, plane, angular he v, fun z hv hz hn => (test away z hz).mp (ht z hv hz hn)⟩

/-- Every maximum is on the circle ridge. -/
theorem point_of_maximum (level : ∀ j, ⟪v, p j⟫ = b)
    (h : Maximum p (update q k a) v b x) : Point p q k v b x := by
  rw [point_iff level, charge_eq h.1]
  exact ⟨h.1, h.2.1, fun z hv _ => h.2.2 z hv⟩

/-- At a maximum the radial curvature of the background must overcome twice the added
inverse cube weight. The direction here is the displacement, of norm the radius. -/
theorem radial_bound (level : ∀ j, ⟪v, p j⟫ = b) (h : Maximum p (update q k a) v b x) :
    iteratedFDeriv ℝ 2 (potential (update q k 0) p) x ![x - p k, x - p k] <
      -(2 * a / dist x (p k)) := by
  have away := (mem_iff.mp h.1).1
  have hr := dist_ne_zero.mpr (away k)
  have hv : ⟪v, x - p k⟫ = 0 := by rw [inner_sub_right, h.2.1, level k, sub_self]
  have hd := h.2.2 _ hv (sub_ne_zero.mpr (away k))
  rw [hessian_change away q k a 0, sub_zero, real_inner_self_eq_norm_sq, ← dist_eq_norm] at hd
  have eq : 3 * a / dist x (p k) ^ 5 * (dist x (p k) ^ 2) ^ 2 -
      a / dist x (p k) ^ 3 * dist x (p k) ^ 2 = 2 * a / dist x (p k) := by
    field_simp
    ring
  rw [eq] at hd
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge
