import Navier.CyclicTail.PeakCenter

/-!
# Raw signed orbits on the full lattice

A representative can have either sign in any coordinate and need not belong
to cube five. Reflections fixing a zero coordinate must carry positive sign.
The three rotations have different component labels, even on a diagonal wave.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

open scoped InnerProductSpace
open Five SquareSymmetry Symmetry

set_option autoImplicit false
noncomputable section

/-- Rotate the component to zero and forget the three wave signs. -/
def signature (u : Key) : Fin 3 → ℕ := fun i => (u.1 (i + u.2)).natAbs

theorem signature_moved (u : Key) (r : Fin 3) (e : Sector) :
    signature (moved r e u) = signature u := by
  funext i
  simp only [signature, moved, ← add_assoc, mode_abs]

/-- Change only the sign of coordinate `i`. -/
def flip (i : Fin 3) : Sector := fun j => decide (i ≠ j)

/-- The sign for one generator in the raw orbit enumeration. -/
theorem twist_flip (u : Key) (i : Fin 3) :
    twist (flip i) u =
      if (u.1 i + u.1 (i - 1) + if u.2 = i then 1 else 0) % 2 = 0 then 1 else -1 := by
  have hs : (∑ j, mask (flip i) j * u.1 j) = u.1 i + u.1 (i - 1) := by
    have hm : ∀ a b : Fin 3, mask (flip a) b =
        (if a = b then 1 else 0) + (if a - 1 = b then 1 else 0) := by decide
    simp [hm, add_mul, ite_mul, Finset.sum_add_distrib]
  rw [twist, phase, hs]
  by_cases h : u.2 = i
  · rw [h, if_pos rfl, show (sign (flip i i) : ℝ) = -1 by simp [flip, sign]]
    split_ifs <;> first | omega | norm_num
  · simp [flip, sign, Ne.symm h, h]

/-- Parity check only at coordinates where a reflection fixes the site. -/
def compatible (u : Key) : Prop :=
  ∀ i, u.1 i = 0 → (u.1 (i - 1) + if u.2 = i then 1 else 0) % 2 = 0

private theorem twist_fixed {u : Key} (hu : compatible u) {e : Sector}
    (he : reflect e u = u) : twist e u = 1 := by
  have zero (i : Fin 3) (hi : e i = false) : u.1 i = 0 := by
    have h := congrFun (congrArg Prod.fst he) i
    rw [reflect_coord, hi] at h
    simp [sign] at h
    omega
  let c (i : Fin 3) : ℤ := if e i then 0 else u.1 (i - 1)
  let d (i : Fin 3) : ℤ := if u.2 = i then (if e i then 0 else 1) else 0
  have step (i : Fin 3) : mask e i * u.1 i = c (i + 1) := by
    cases h : e i
    · simp [c, zero i h]
    · cases h' : e (i + 1) <;> simp [c, mask, h, h']
  have parity (i : Fin 3) : (c i + d i) % 2 = 0 := by
    cases h : e i
    · simpa [c, d, h] using hu i (zero i h)
    · simp [c, d, h]
  have even : ((∑ i, mask e i * u.1 i) + if e u.2 then 0 else 1) % 2 = 0 := by
    have hc : (∑ i, mask e i * u.1 i) = ∑ i, c i := by
      simp only [step]
      exact Equiv.sum_comp (Equiv.addRight 1) c
    have hd : (∑ i, d i) = if e u.2 then 0 else 1 := by simp [d]
    rw [hc, ← hd, ← Finset.sum_add_distrib, Fin.sum_univ_three]
    have := parity 0
    have := parity 1
    have := parity 2
    omega
  cases h : e u.2
  · rw [h, if_neg (by decide : false ≠ true)] at even
    have ne : (∑ i, mask e i * u.1 i) % 2 ≠ 0 := by omega
    rw [twist, phase, if_neg ne, h]
    norm_num [sign]
  · simp [h] at even
    simp [twist, phase, h, sign, even]

/-- A finite selection of distinct, admissible orbits. No coverage assumption
is needed for sparse input vectors. -/
structure Frame (ι : Type*) where
  rep : ι → Key
  outer : ∀ i, tail (rep i).1
  parity : ∀ i, compatible (rep i)
  distinct : Function.Injective (fun i => signature (rep i))

private theorem impulse_at (u : Key) (y : Lattice) :
    ⟪impulse u, y⟫_ℝ = y u.1 u.2 := by
  simp [impulse, lp.inner_single_left, EuclideanSpace.inner_single_left]

private theorem impulse_pair (u v : Key) :
    ⟪impulse u, impulse v⟫_ℝ = if v = u then 1 else 0 := by
  rw [impulse_at]
  by_cases h : u.1 = v.1
  · simp [impulse, h, Prod.ext_iff, PiLp.single_apply, eq_comm]
  · rw [impulse, lp.single_apply_ne _ _ _ h, if_neg (fun eq => h (congrArg Prod.fst eq.symm))]
    rfl

private theorem action_of_carried {r : Fin 3} {e : Sector} {x y : Lattice}
    (h : carried r e x y) : action r e x = y := by
  refine lp.ext (funext fun k => ?_)
  let l : Wave := fun i => sign (e i) * k (i + r)
  have hk : mode r e l = k := by
    funext i
    simp only [l, mode, sub_add_cancel]
    cases e (i - r) <;> simp [sign]
  rw [← hk, action_mode r e x l, h l]

theorem fixed_iff_carried (y : Lattice) :
    candidate y = y ↔ ∀ r e, carried r e y y := by
  rw [candidate_eq_iff]
  refine ⟨fun h r e => ?_, fun h r e => action_of_carried (h r e)⟩
  simpa only [h r e] using action_mode r e y

private theorem action_impulse (u : Key) (r : Fin 3) (e : Sector) :
    action r e (impulse u) = twist e u • impulse (moved r e u) :=
  action_of_carried (carried_impulse r e u)

private theorem candidate_entry (u v : Key) :
    ⟪impulse u, candidate (impulse v)⟫_ℝ =
      (1 / 24 : ℝ) * ∑ r : Fin 3, ∑ e : Sector,
        twist e v * (if moved r e v = u then 1 else 0) := by
  simp only [candidate, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, action_impulse, real_inner_smul_right,
    inner_sum, impulse_pair]

private theorem candidate_diagonal (u : Key) (h : compatible u) :
    (3 * (mult u.1 : ℝ)) * ⟪impulse u, candidate (impulse u)⟫_ℝ = 1 := by
  rw [candidate_entry, Finset.sum_eq_single (0 : Fin 3)]
  · have term (e : Sector) :
        twist e u * (if moved 0 e u = u then (1 : ℝ) else 0) =
          if reflect e u = u then 1 else 0 := by
      change twist e u * (if reflect e u = u then (1 : ℝ) else 0) = _
      split
      · rename_i he
        rw [twist_fixed h he, one_mul]
      · rw [mul_zero]
    simp only [term]
    linarith only [fixed_count u]
  · intro r _ hr
    refine Finset.sum_eq_zero fun e _ => ?_
    have ne : moved r e u ≠ u := by
      intro eq
      have hs : u.2 + r = u.2 := congrArg Prod.snd eq
      exact hr (add_left_cancel (hs.trans (add_zero _).symm))
    simp [ne]
  · simp

private theorem candidate_exterior (R : ℕ) (y : Lattice) :
    exterior R (candidate y) = candidate (exterior R y) := by
  have h := rivals_inside R y
  simp only [inside, sub_apply, ContinuousLinearMap.id_apply,
    map_sub, sub_right_inj] at h
  simp only [rivals_apply, map_sub, sub_right_inj] at h
  exact h.symm

private theorem exterior_impulse (R : ℕ) (u : Key) :
    exterior R (impulse u) = if outsideCube R u.1 then impulse u else 0 := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  by_cases h : k = u.1
  · subst k
    unfold outsideCube
    split <;> rfl
  · have hi : impulse u k = 0 := lp.single_apply_ne _ _ _ h
    split_ifs <;> simp only [hi, lp.coeFn_zero, Pi.zero_apply]

namespace Frame

variable {ι : Type*} (F : Frame ι)

/-- The multiplicity of a raw coefficient in the physical norm. -/
def gamma (i : ι) : ℝ := 3 * (mult (F.rep i).1 : ℝ)

theorem gamma_pos (i : ι) : 0 < F.gamma i :=
  mul_pos (by norm_num) (by exact_mod_cast mult_pos (F.rep i).1)

/-- Scale the average of the 24 transported impulses to have entry one at
the representative. -/
def atom (i : ι) : Lattice := F.gamma i • candidate (impulse (F.rep i))

theorem atom_fixed (i : ι) : candidate (F.atom i) = F.atom i := by
  rw [atom, map_smul, candidate_idem]

theorem atom_exterior (i : ι) (R : ℕ) :
    exterior R (F.atom i) = if outsideCube R (F.rep i).1 then F.atom i else 0 := by
  rw [atom, map_smul, candidate_exterior, exterior_impulse]
  split <;> simp

theorem atom_inner (i : ι) (y : Lattice) :
    ⟪F.atom i, y⟫_ℝ = F.gamma i * candidate y (F.rep i).1 (F.rep i).2 := by
  rw [atom, real_inner_smul_left, candidate_inner, impulse_at]

private theorem atom_off (i : ι) (v : Key)
    (h : ∀ r e, moved r e (F.rep i) ≠ v) : ⟪impulse v, F.atom i⟫_ℝ = 0 := by
  simp [atom, real_inner_smul_right, candidate_entry, h]

private theorem atom_rep [DecidableEq ι] (i j : ι) :
    ⟪impulse (F.rep i), F.atom j⟫_ℝ = if j = i then 1 else 0 := by
  split
  · subst j
    rw [atom, real_inner_smul_right]
    exact candidate_diagonal (F.rep i) (F.parity i)
  · rename_i ne
    apply F.atom_off
    intro r e h
    exact ne (F.distinct ((signature_moved (F.rep j) r e).symm.trans (congrArg signature h)))

variable [Fintype ι]

def synth (x : ι → ℝ) : Lattice := ∑ i, x i • F.atom i

def mass (x : ι → ℝ) : ℝ := ∑ i, F.gamma i * x i ^ 2

def unitSeed (x : ι → ℝ) : Lattice := (Real.sqrt (F.mass x))⁻¹ • F.synth x

theorem deleted_synth (x : ι → ℝ) : deletedFixed (F.synth x) := by
  have h (i : ι) : outsideCube 2 (F.rep i).1 := F.outer i
  constructor <;> simp only [synth, map_sum, map_smul, atom_exterior, h, if_true, atom_fixed]

/-- A larger frame may include zero padding up to the postaction halo. -/
theorem support_synth_of_zero (x : ι → ℝ) {R : ℕ}
    (h : ∀ i, outsideCube R (F.rep i).1 → x i = 0) : exterior R (F.synth x) = 0 := by
  simp only [synth, map_sum, map_smul, atom_exterior]
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · rename_i hi
    rw [h i hi, zero_smul]
  · rw [smul_zero]

theorem support_synth (x : ι → ℝ) {R : ℕ} (h : ∀ i, ¬outsideCube R (F.rep i).1) :
    exterior R (F.synth x) = 0 :=
  F.support_synth_of_zero x fun i hi => (h i hi).elim

theorem synth_rep (x : ι → ℝ) (i : ι) : F.synth x (F.rep i).1 (F.rep i).2 = x i := by
  classical
  rw [← impulse_at, synth, inner_sum]
  simp [real_inner_smul_right, atom_rep]

/-- The same raw coefficient, with the prescribed sign, at each transported site. -/
theorem synth_moved (x : ι → ℝ) (i : ι) (r : Fin 3) (e : Sector) :
    F.synth x (moved r e (F.rep i)).1 (moved r e (F.rep i)).2 = twist e (F.rep i) * x i := by
  have h := (fixed_iff_carried _).mp (F.deleted_synth x).2 r e
  simp only [moved, h (F.rep i).1, PiLp.smul_apply, smul_eq_mul, basis_coord, synth_rep, twist,
    mul_assoc]

theorem synth_off (x : ι → ℝ) (v : Key) (h : ∀ i r e, moved r e (F.rep i) ≠ v) :
    F.synth x v.1 v.2 = 0 := by
  rw [← impulse_at, synth, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_right, atom_off _ i v (h i), mul_zero]

theorem synth_sub (x y : ι → ℝ) : F.synth (x - y) = F.synth x - F.synth y := by
  simp only [synth, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem synth_smul (a : ℝ) (x : ι → ℝ) : F.synth (a • x) = a • F.synth x := by
  simp only [synth, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem synth_inner (x y : ι → ℝ) :
    ⟪F.synth x, F.synth y⟫_ℝ = ∑ i, F.gamma i * x i * y i := by
  conv_lhs => lhs; unfold synth
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, atom_inner, (F.deleted_synth y).2, synth_rep]
  ring

theorem norm_synth_sq (x : ι → ℝ) : ‖F.synth x‖ ^ 2 = F.mass x := by
  rw [← real_inner_self_eq_norm_sq, synth_inner]
  simp only [mass, sq, mul_assoc]

theorem mass_pos_iff (x : ι → ℝ) : 0 < F.mass x ↔ x ≠ 0 := by
  rw [← norm_synth_sq, sq_pos_iff, norm_ne_zero_iff]
  constructor
  · rintro hn rfl
    exact hn (by simp [synth])
  · intro hn hz
    apply hn
    funext i
    rw [← F.synth_rep x i, hz]
    rfl

theorem deleted_unitSeed (x : ι → ℝ) : deletedFixed (F.unitSeed x) := by
  constructor <;> rw [unitSeed, map_smul]
  · rw [(F.deleted_synth x).1]
  · rw [(F.deleted_synth x).2]

theorem support_unitSeed_of_zero (x : ι → ℝ) {R : ℕ}
    (h : ∀ i, outsideCube R (F.rep i).1 → x i = 0) : exterior R (F.unitSeed x) = 0 := by
  rw [unitSeed, map_smul, support_synth_of_zero _ _ h, smul_zero]

theorem support_unitSeed (x : ι → ℝ) {R : ℕ} (h : ∀ i, ¬outsideCube R (F.rep i).1) :
    exterior R (F.unitSeed x) = 0 := by
  rw [unitSeed, map_smul, support_synth _ _ h, smul_zero]

theorem norm_unitSeed (x : ι → ℝ) (h : 0 < F.mass x) : ‖F.unitSeed x‖ = 1 := by
  have hn : ‖F.synth x‖ = Real.sqrt (F.mass x) := by
    rw [← norm_synth_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [unitSeed, norm_smul, hn, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne']

end Frame
end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.twist_flip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.twist_flip

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.fixed_iff_carried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.fixed_iff_carried

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.gamma_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.gamma_pos

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.atom_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.atom_fixed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.atom_exterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.atom_exterior

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.atom_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.atom_inner

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.deleted_synth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.deleted_synth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_synth_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_synth_of_zero

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_synth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_synth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_rep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_rep

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_moved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_moved

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_off' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_off

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_sub

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_smul

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth_inner

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.norm_synth_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.norm_synth_sq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.mass_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.mass_pos_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.deleted_unitSeed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.deleted_unitSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_unitSeed_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_unitSeed_of_zero

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_unitSeed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.support_unitSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.norm_unitSeed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.norm_unitSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.signature_moved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.signature_moved
