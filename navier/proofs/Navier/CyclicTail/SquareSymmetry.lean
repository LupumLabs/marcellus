import Navier.CyclicTail.SymmetricStencil

/-!
# Signed cyclic symmetry of grouped square blocks

Reflecting the coordinate axes multiplies edge j by the product of signs
on axes j and j+1. A parity factor at each mode absorbs that product. This
gives covariance of the whole stencil, so every path between two given
modes has the same change of sign.
-/

namespace Navier.CyclicTail.Lattice.SquareSymmetry

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

variable (r : Fin 3) (e : Fin 3 → Bool)

/-- Axis i rotates to i+r with sign e i. -/
def mode (k : Wave) : Wave := fun i => sign (e (i - r)) * k (i - r)

theorem mode_coord (k : Wave) (i : Fin 3) :
    mode r e k (i + r) = sign (e i) * k i := by
  simp [mode]

theorem mode_abs (k : Wave) (i : Fin 3) :
    (mode r e k (i + r)).natAbs = (k i).natAbs := by
  rw [mode_coord]
  cases e i <;> simp [sign]

theorem mode_injective : Function.Injective (mode r e) := by
  intro k l h
  funext i
  have hi := congrFun h (i + r)
  rw [mode_coord, mode_coord] at hi
  cases he : e i <;> simpa [he, sign] using hi

private theorem mode_weight (k : Wave) : weight (mode r e k) = weight k := by
  unfold weight
  rw [← Equiv.sum_comp (Equiv.addRight r)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change mode r e k (i + r) ^ 2 = k i ^ 2
  rw [mode_coord]
  cases e i <;> simp [sign]

private theorem mode_tail (k : Wave) : tail (mode r e k) ↔ tail k := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := (Equiv.addRight r).surjective i
    exact ⟨j, (mode_abs r e k j) ▸ hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + r, by rwa [mode_abs]⟩

def orient (b : Bool) : Equiv.Perm Bool :=
  if b then Equiv.refl _ else Equiv.boolNot

private theorem orient_not (b s : Bool) : (!(orient b s)) = orient b (!s) := by
  cases b <;> rfl

private theorem orient_sign (b s : Bool) : sign (orient b s) = sign b * sign s := by
  cases b <;> cases s <;> rfl

theorem mode_neighbor (k : Wave) (j : Fin 3) (s : Bool) :
    neighbor (mode r e k) (j + r) (orient (e j) s) = mode r e (neighbor k j s) := by
  funext i
  obtain ⟨a, ha⟩ := (Equiv.addRight r).surjective i
  change a + r = i at ha
  subst i
  simp only [neighbor, mode_coord, add_left_inj, orient_sign]
  split <;> simp_all [mul_sub]

/-- The signed permutation on the velocity coordinates. -/
def basis : Vec ≃ₗᵢ[ℝ] Vec :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun v : Vec => WithLp.toLp 2 fun i => (sign (e (i - r)) : ℝ) * v (i - r)
      map_add' := by
        intro u v
        ext i
        simp [mul_add]
      map_smul' := by
        intro a v
        ext i
        simp [mul_left_comm]
      norm_map' := by
        intro v
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          ← Equiv.sum_comp (Equiv.addRight r)]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((sign (e (i + r - r)) : ℝ) * v (i + r - r)) ^ 2 = v i ^ 2
        rw [add_sub_cancel_right]
        cases e i <;> simp [sign] } rfl

theorem basis_coord (v : Vec) (i : Fin 3) :
    basis r e v (i + r) = (sign (e i) : ℝ) * v i := by
  change (sign (e (i + r - r)) : ℝ) * v (i + r - r) = _
  rw [add_sub_cancel_right]

private theorem basis_wave (k : Wave) : waveVec (mode r e k) = basis r e (waveVec k) := by
  ext i
  change ((sign (e (i - r)) * k (i - r) : ℤ) : ℝ) = (sign (e (i - r)) : ℝ) * (k (i - r) : ℝ)
  exact Int.cast_mul _ _

theorem basis_project (k : Wave) (v : Vec) :
    project (mode r e k) (basis r e v) = basis r e (project k v) := by
  simp only [project, basis_wave, mode_weight, LinearIsometryEquiv.inner_map_map,
    map_sub, map_smul]

def factor (j : Fin 3) : ℝ := (sign (e j) : ℝ) * sign (e (j + 1))

theorem basis_edge (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec) :
    edge (mode r e k) (j + r) (orient (e j) s) (basis r e u) (basis r e v) =
      factor e j * edge k j s u v := by
  simp only [edge, mode_neighbor, mode_tail, mode_weight, add_right_comm j r 1, mode_coord,
    basis_coord, LinearIsometryEquiv.inner_map_map, orient_sign, Int.cast_mul, factor]
  split <;> ring

private theorem basis_block (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    symBlock (mode r e k) (j + r) (orient (e j) s) (basis r e v) =
      factor e j • basis r e (symBlock k j s v) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨u, rfl⟩ := (basis r e).surjective w
  rw [real_inner_smul_left, LinearIsometryEquiv.inner_map_map, symBlock_inner, symBlock_inner,
    mode_neighbor, basis_project, basis_project, orient_not, basis_edge, basis_edge]
  ring

/-- Only axes where consecutive signs differ contribute to the parity. -/
def mask (i : Fin 3) : ℤ := if e i = e (i + 1) then 0 else 1

def phase (k : Wave) : ℝ := if (∑ i, mask e i * k i) % 2 = 0 then 1 else -1

private theorem phase_abs (k : Wave) : |phase e k| = 1 := by
  unfold phase
  split <;> simp

theorem phase_neighbor (k : Wave) (j : Fin 3) (s : Bool) :
    phase e (neighbor k j s) * factor e j = phase e k := by
  have h : (∑ i, mask e i * neighbor k j s i) =
      (∑ i, mask e i * k i) - mask e j * sign s := by
    fin_cases j <;> simp [Fin.sum_univ_three, neighbor] <;> ring
  unfold phase factor
  rw [h]
  by_cases he : e j = e (j + 1)
  · rw [show mask e j = 0 by simp [mask, he], he]
    cases e (j + 1) <;> simp [sign]
  · have hf : (sign (e j) : ℝ) * sign (e (j + 1)) = -1 := by
      cases hj : e j <;> cases hi : e (j + 1) <;> simp_all [sign]
    rw [show mask e j = 1 by simp [mask, he], hf, one_mul]
    cases s <;> simp only [sign] <;> split_ifs <;> first | omega | norm_num

private theorem block_smul (k : Wave) (j : Fin 3) (s : Bool) (a : ℝ) (v : Vec) :
    symBlock k j s (a • v) = a • symBlock k j s v := by
  apply ext_inner_right ℝ
  intro u
  rw [symBlock_adjoint, real_inner_smul_left, real_inner_smul_left, symBlock_adjoint k]

theorem basis_drift (x y : Lattice)
    (h : ∀ m, y (mode r e m) = phase e m • basis r e (x m)) (k : Wave) :
    symDrift y (mode r e k) = phase e k • basis r e (symDrift x k) := by
  rw [symDrift_apply, symDrift_apply, ← Equiv.sum_comp (Equiv.addRight r), map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (orient (e j)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change symBlock (mode r e k) (j + r) (orient (e j) s)
    (y (neighbor (mode r e k) (j + r) (orient (e j) s))) = _
  rw [mode_neighbor, h, block_smul, basis_block, smul_smul, phase_neighbor]

/-- The absolute value is taken after combining all paths with the same
endpoints. The parity factors at the endpoints have absolute value one. -/
theorem square_pair (k m : Wave) (u v : Vec) :
    |⟪basis r e u, symDrift (symDrift (lp.single 2 (mode r e m) (basis r e v)))
        (mode r e k)⟫_ℝ| = |⟪u, symDrift (symDrift (lp.single 2 m v)) k⟫_ℝ| := by
  let x : Lattice := lp.single 2 m v
  let y : Lattice := lp.single 2 (mode r e m) (basis r e v)
  have hy (l : Wave) : (phase e m • y : Lattice) (mode r e l) =
      phase e l • basis r e (x l) := by
    simp only [lp.coeFn_smul, Pi.smul_apply, x, y]
    by_cases hl : l = m
    · subst l
      rw [lp.single_apply_self, lp.single_apply_self]
    · have hn : mode r e l ≠ mode r e m := (mode_injective r e).ne hl
      rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hl, map_zero, smul_zero,
        smul_zero]
  have h := basis_drift r e _ _ (basis_drift r e _ _ hy) k
  have hp := congrArg (fun z : Vec => |⟪basis r e u, z⟫_ℝ|) h
  simpa only [map_smul, lp.coeFn_smul, Pi.smul_apply, real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map, abs_mul, phase_abs, one_mul] using hp

end
end Navier.CyclicTail.Lattice.SquareSymmetry

/-- info: 'Navier.CyclicTail.Lattice.SquareSymmetry.square_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.SquareSymmetry.square_pair
