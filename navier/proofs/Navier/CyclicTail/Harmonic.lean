import Navier.CyclicTail.Shell

/-! The extra Fourier pair g(±m e₁) = ±c e₂ in the strong coordinates. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def jumpInput (m : ℕ) (s : Bool) (k : Wave) : Wave :=
  fun i => if i = 0 then k i - sign s * (m : ℤ) else k i

@[simp] theorem jumpInput_reverse (m : ℕ) (s : Bool) (k : Wave) :
    jumpInput m (!s) (jumpInput m s k) = k := by
  funext i
  by_cases h : i = 0 <;> cases s <;> simp [jumpInput, sign, h]

/-- The stretching part has the same sign for both shifts. -/
def jumpBlock (m : ℕ) (s : Bool) (k : Wave) (v : Vec) : Vec :=
  let l := jumpInput m s k
  let u := project l v
  if tail k ∧ tail l then
    (1 / (weight l : ℝ)) • project k
      (((sign s : ℝ) * (k 1 : ℝ)) • u + ((m : ℝ) * u 0) • EuclideanSpace.single 1 1)
  else 0

@[simp] theorem jumpBlock_zero (m : ℕ) (s : Bool) (k : Wave) :
    jumpBlock m s k 0 = 0 := by
  simp [jumpBlock, project]

private theorem project_sum (k : Wave) (v w : Vec) :
    project k (v + w) = project k v + project k w := by
  apply ext_inner_right ℝ
  intro u
  simp only [project_inner, inner_add_left]

private theorem project_scale (k : Wave) (c : ℝ) (v : Vec) :
    project k (c • v) = c • project k v := by
  apply ext_inner_right ℝ
  intro u
  simp only [project_inner, real_inner_smul_left]

private theorem jump_add (m : ℕ) (s : Bool) (k : Wave) (v w : Vec) :
    jumpBlock m s k (v + w) = jumpBlock m s k v + jumpBlock m s k w := by
  dsimp only [jumpBlock]
  split
  · rw [project_sum _ v w, PiLp.add_apply, mul_add, smul_add, add_smul,
      add_add_add_comm, project_sum, smul_add]
  · rw [add_zero]

private theorem jump_smul (m : ℕ) (s : Bool) (k : Wave) (c : ℝ) (v : Vec) :
    jumpBlock m s k (c • v) = c • jumpBlock m s k v := by
  dsimp only [jumpBlock]
  split
  · rw [project_scale _ c v, PiLp.smul_apply, smul_eq_mul, mul_left_comm (m : ℝ) c,
      mul_smul c, smul_comm (_ * _) c, ← smul_add, project_scale, smul_comm]
  · rw [smul_zero]

theorem jumpBlock_norm (m : ℕ) (s : Bool) (k : Wave) (v : Vec) :
    ‖jumpBlock m s k v‖ ≤ (1 / 3 + (m : ℝ) / 9) * ‖v‖ := by
  let l := jumpInput m s k
  dsimp only [jumpBlock]
  split
  · rename_i h
    have h₉ : (9 : ℝ) ≤ weight l := by exact_mod_cast tail_weight h.2
    have hw : 0 < (weight l : ℝ) := by linarith only [h₉]
    have h₁ : |(k 1 : ℝ)| ^ 2 ≤ (weight l : ℝ) := by
      rw [sq_abs, ← show l 1 = k 1 from if_neg (by decide)]
      exact_mod_cast component_le_weight l 1
    have hb : |(k 1 : ℝ)| + m ≤ (weight l : ℝ) * (1 / 3 + (m : ℝ) / 9) := by
      linarith only [h₉, h₁, sq_nonneg (|(k 1 : ℝ)| - 3),
        mul_le_mul_of_nonneg_right h₉ (Nat.cast_nonneg (α := ℝ) m)]
    have hs : |(sign s : ℝ)| = 1 := by cases s <;> simp [sign]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / weight l by positivity)]
    calc
      _ ≤ 1 / (weight l : ℝ) * ((|(k 1 : ℝ)| + m) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left
          ((norm_project_le _ _).trans ((norm_add_le _ _).trans ?_)) (by positivity)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hs,
          one_mul, PiLp.norm_single, norm_one, mul_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
          add_mul, ← Real.norm_eq_abs (project _ v 0)]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_project_le _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans (norm_project_le _ _))
            (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [one_div, inv_mul_le_iff₀ hw, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · rw [norm_zero]
    positivity

private theorem jump_mass (m : ℕ) (s : Bool) (x : Lattice) :
    HasSum (fun k => ‖x (jumpInput m s k)‖ ^ 2) (‖x‖ ^ 2) := by
  let e : Wave ≃ Wave :=
    { toFun := jumpInput m s
      invFun := jumpInput m (!s)
      left_inv := jumpInput_reverse m s
      right_inv := fun k => by simpa using jumpInput_reverse m (!s) k }
  exact e.hasSum_iff.mpr (realization.parseval x)

private theorem jump_sq (m : ℕ) (s : Bool) (k : Wave) (v : Vec) :
    ‖jumpBlock m s k v‖ ^ 2 ≤ (1 / 3 + (m : ℝ) / 9) ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (jumpBlock_norm m s k v) 2

private def jumpImage (m : ℕ) (s : Bool) (x : Lattice) : Lattice :=
  ⟨fun k => jumpBlock m s k (x (jumpInput m s k)), memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ((jump_mass m s x).summable.mul_left ((1 / 3 + (m : ℝ) / 9) ^ 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun k => jump_sq m s k _)⟩

private theorem jump_bound (m : ℕ) (s : Bool) (x : Lattice) :
    ‖jumpImage m s x‖ ≤ (1 / 3 + (m : ℝ) / 9) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hasSum_le (fun k => jump_sq m s k _) (realization.parseval (jumpImage m s x))
    ((jump_mass m s x).mul_left ((1 / 3 + (m : ℝ) / 9) ^ 2))

private def jumpShift (m : ℕ) (s : Bool) : Lattice →L[ℝ] Lattice :=
  ({ toFun := jumpImage m s
     map_add' := fun x y => lp.ext (funext fun k => jump_add m s k (x _) (y _))
     map_smul' := fun c x => lp.ext (funext fun k => jump_smul m s k c (x _))
     } : Lattice →ₗ[ℝ] Lattice).mkContinuous (1 / 3 + (m : ℝ) / 9) (jump_bound m s)

def harmonic (m : ℕ) (c : ℝ) : Lattice →L[ℝ] Lattice :=
  c • ∑ s, jumpShift m s

theorem harmonic_apply (m : ℕ) (c : ℝ) (x : Lattice) (k : Wave) :
    harmonic m c x k = c • ∑ s, jumpBlock m s k (x (jumpInput m s k)) := by
  rw [harmonic, Fintype.sum_bool, Fintype.sum_bool]
  rfl

theorem harmonic_norm (m : ℕ) (c : ℝ) :
    ‖harmonic m c‖ ≤ 2 * |c| * (1 / 3 + (m : ℝ) / 9) := by
  have hb (s : Bool) : ‖jumpShift m s‖ ≤ 1 / 3 + (m : ℝ) / 9 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (jump_bound m s)
  rw [harmonic, norm_smul, Real.norm_eq_abs, Fintype.sum_bool]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hb _) (hb _)))
    (abs_nonneg _)).trans_eq ?_
  ring

/-- No retained row sees either shift when the jump exceeds the cube diameter. -/
theorem harmonic_exterior {m N : ℕ} (hm : 2 * N < m) (c : ℝ) {x : Lattice}
    (hx : exterior N x = 0) : exterior N (harmonic m c x) = harmonic m c x := by
  apply lp.ext
  funext k
  rw [exterior_apply]
  split
  · rfl
  · rename_i hk
    have hk₀ : (k 0).natAbs ≤ N := le_of_not_gt fun h => hk ⟨0, h⟩
    have hz (s : Bool) : x (jumpInput m s k) = 0 := by
      have h : N < (jumpInput m s k 0).natAbs := by
        cases s <;> simp [jumpInput, sign] <;> omega
      have e := congrArg (fun y : Lattice => y (jumpInput m s k)) hx
      change exterior N x (jumpInput m s k) = 0 at e
      rwa [exterior_apply, if_pos ⟨0, h⟩] at e
    simp [harmonic_apply, hz]

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.harmonic_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_apply

/-- info: 'Navier.CyclicTail.Lattice.harmonic_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_norm

/-- info: 'Navier.CyclicTail.Lattice.harmonic_exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.harmonic_exterior
