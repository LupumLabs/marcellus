import Max.Contact.SingularElimination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Target cancellation across a possibly singular coarse block. All factors evaluate
the two blocks of the original residual. The finite path controls use real coordinates. -/

namespace Max.WeakBlockTarget

set_option autoImplicit false

section Algebra

variable {𝕜 U V R S Y : Type*} [Field 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup R] [Module 𝕜 R] [AddCommGroup S] [Module 𝕜 S]
  [AddCommGroup Y] [Module 𝕜 Y]

/-- Register the two negative off-diagonal blocks in the original elimination equation. -/
def block (G : U ≃ₗ[𝕜] R) (K : V →ₗ[𝕜] R) (L : U →ₗ[𝕜] S) (J : V →ₗ[𝕜] S) :
    SingularElimination.Elimination 𝕜 U V R S where
  pivot := G
  upper := -K
  lower := -L
  retained := J
  lift := G.symm
  innerInverse := by ext x; simp

def factor (G : U ≃ₗ[𝕜] R) (L : U →ₗ[𝕜] S) (T₀ : U →ₗ[𝕜] Y) (F : S →ₗ[𝕜] Y) :
    R × S →ₗ[𝕜] Y := ((T₀ + F.comp L).comp G.symm.toLinearMap).coprod F

/-- The two submitted identities suffice even if the entire coarse Schur block vanishes. -/
theorem block_factor (G : U ≃ₗ[𝕜] R) (K : V →ₗ[𝕜] R) (L : U →ₗ[𝕜] S) (J : V →ₗ[𝕜] S)
    (T₀ : U →ₗ[𝕜] Y) (Θ : V →ₗ[𝕜] Y) (F : S →ₗ[𝕜] Y) (Z : V →ₗ[𝕜] U)
    (solve : G.toLinearMap.comp Z = K)
    (cancel : Θ + T₀.comp Z = F.comp (J - L.comp Z)) :
    (factor G L T₀ F).comp (block G K L J).original = T₀.coprod Θ := by
  subst K
  apply LinearMap.ext
  rintro ⟨u, v⟩
  have h := LinearMap.congr_fun cancel v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at h
  simp [factor, block, LinearMap.coprod_apply, ← sub_eq_add_neg]
  rw [eq_sub_of_add_eq h]
  abel

end Algebra

section Geometric

variable {U V S Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The first k terms of the strong geometric solve, evaluated in Horner form. -/
def geometric (Q : U →ₗ[ℝ] U) : ℕ → U →ₗ[ℝ] U
  | 0 => 0
  | k + 1 => LinearMap.id + Q.comp (geometric Q k)

/-- A checked return identity bounds its response to the original forcing. -/
theorem return_bound {q : ℝ} (hq : q < 1) {A : Type*} [SeminormedAddCommGroup A]
    {x f y : A} (returns : x = f + y) (small : ‖y‖ ≤ q * ‖x‖) :
    ‖x‖ ≤ ‖f‖ / (1 - q) := by
  have tri : ‖x‖ ≤ ‖f‖ + ‖y‖ := returns ▸ norm_add_le f y
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  linarith

theorem geometric_error (Q : U →ₗ[ℝ] U) {q : ℝ} (hq : 0 ≤ q)
    (contract : ∀ x, ‖Q x‖ ≤ q * ‖x‖) {r x : U} (solves : x = r + Q x) (k : ℕ) :
    ‖x - geometric Q k r‖ ≤ q ^ k * ‖x‖ := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    have step : x - geometric Q (k + 1) r = Q (x - geometric Q k r) := by
      change x - (r + Q (geometric Q k r)) = _
      calc
        _ = (r + Q x) - (r + Q (geometric Q k r)) := congrArg (· - _) solves
        _ = _ := by rw [map_sub]; abel
    rw [step, pow_succ']
    exact (contract _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hq)

/-- The selector bound transports the measured original residual to the strong norm.
The residual size may couple its strong and coarse coordinates. -/
theorem block_geometric_tail (G : U ≃ₗ[ℝ] U) (K : V →ₗ[ℝ] U) (L : U →ₗ[ℝ] S)
    (J : V →ₗ[ℝ] S) (T₀ : U →ₗ[ℝ] Y) (Θ : V →ₗ[ℝ] Y) (F : S →ₗ[ℝ] Y) (Z : V →ₗ[ℝ] U)
    (solve : G.toLinearMap.comp Z = K) (cancel : Θ + T₀.comp Z = F.comp (J - L.comp Z))
    (Q : U →ₗ[ℝ] U) (strong : G.toLinearMap = LinearMap.id - Q)
    {q α χ : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (contract : ∀ u, ‖Q u‖ ≤ q * ‖u‖)
    (α0 : 0 ≤ α) (row : ∀ u, ‖(T₀ + F.comp L) u‖ ≤ α * ‖u‖)
    (size : U × S → ℝ) (selector : ∀ b : U × S, ‖b.1‖ ≤ χ * size b)
    (k : ℕ) (x : U × V) :
    let b := (block G K L J).original x
    ‖(T₀.coprod Θ) x - ((T₀ + F.comp L) (geometric Q k b.1) + F b.2)‖ ≤
      (χ * α * q ^ k / (1 - q)) * size b := by
  dsimp only
  let b := (block G K L J).original x
  let u := G.symm b.1
  have gu : G u = u - Q u := LinearMap.congr_fun strong u
  have fixed : u = b.1 + Q u := by
    calc
      u = (u - Q u) + Q u := (sub_add_cancel _ _).symm
      _ = b.1 + Q u := by rw [← gu, show G u = b.1 from G.apply_symm_apply _]
  have hu := return_bound q1 fixed (contract u)
  have exactTarget := LinearMap.congr_fun (block_factor G K L J T₀ Θ F Z solve cancel) x
  change (T₀ + F.comp L) u + F b.2 = _ at exactTarget
  change ‖_ - ((T₀ + F.comp L) (geometric Q k b.1) + F b.2)‖ ≤ _ * size b
  rw [← exactTarget, add_sub_add_right_eq_sub, ← map_sub]
  calc
    ‖(T₀ + F.comp L) _‖ ≤ α * ‖u - geometric Q k b.1‖ := row _
    _ ≤ α * (q ^ k * (‖b.1‖ / (1 - q))) := by
      gcongr
      exact (geometric_error Q q0 contract fixed k).trans (by gcongr)
    _ ≤ α * (q ^ k * ((χ * size b) / (1 - q))) := by gcongr; exact selector b
    _ = _ := by ring

/-- A boundary return and transmission bound use the measured original forcing. -/
theorem boundary_return_tail {X B H Y : Type*} [SeminormedAddCommGroup H]
    [SeminormedAddCommGroup Y] (D : X → B) (size : B → ℝ) (T : X → Y) (W : B → Y)
    (trace : X → H) (transmit : H → Y) (back : H → H) (inject : B → H)
    (remainder : ∀ x, T x - W (D x) = transmit (trace x))
    (feedback : ∀ x, trace x = back (trace x) + inject (D x))
    {κ α β : ℝ} (strict : κ < 1) (stable : ∀ h, ‖back h‖ ≤ κ * ‖h‖)
    (injection : ∀ b, ‖inject b‖ ≤ β * size b) (α0 : 0 ≤ α)
    (transmission : ∀ h, ‖transmit h‖ ≤ α * ‖h‖) (x : X) :
    ‖T x - W (D x)‖ ≤ (α * β / (1 - κ)) * size (D x) := by
  have loop := return_bound strict ((feedback x).trans (add_comm _ _)) (stable (trace x))
  rw [remainder]
  calc
    _ ≤ α * ‖trace x‖ := transmission _
    _ ≤ α * (‖inject (D x)‖ / (1 - κ)) := by gcongr
    _ ≤ α * ((β * size (D x)) / (1 - κ)) := by gcongr; exact injection _
    _ = _ := by ring

end Geometric

end Max.WeakBlockTarget

/-- info: 'Max.WeakBlockTarget.block_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.block_factor

/-- info: 'Max.WeakBlockTarget.block_geometric_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.block_geometric_tail

/-- info: 'Max.WeakBlockTarget.boundary_return_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.boundary_return_tail
