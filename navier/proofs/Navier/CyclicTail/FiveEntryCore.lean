import Navier.CyclicTail.FiveKey
import Navier.CyclicTail.FractionBlock

/-! Single-site and nearest-neighbor formulas for the corrected cube-five form. -/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace

set_option autoImplicit false

def distance (k l : Wave) : ℕ :=
  (k 0 - l 0).natAbs + (k 1 - l 1).natAbs + (k 2 - l 2).natAbs

namespace Entry

def axis (k l : Wave) : Fin 3 :=
  if k 0 = l 0 then if k 1 = l 1 then 2 else 1 else 0

def side (k l : Wave) (j : Fin 3) : Bool := decide (l j < k j)

theorem distance_zero {k l : Wave} (h : distance k l = 0) : k = l := by
  unfold distance at h
  funext i
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

theorem distance_neighbor (k : Wave) (j : Fin 3) (s : Bool) :
    distance k (neighbor k j s) = 1 := by
  fin_cases j <;> cases s <;> simp +decide [distance, neighbor, sign]

theorem distance_one {k l : Wave} (h : distance k l = 1) :
    neighbor k (axis k l) (side k l (axis k l)) = l := by
  unfold distance at h
  funext i
  unfold axis
  split_ifs <;> fin_cases i <;> simp +decide [neighbor, side, sign] <;> (try split_ifs) <;> omega

private theorem neighbor_unique {k : Wave} {j i : Fin 3} {s r : Bool}
    (h : neighbor k i r = neighbor k j s) : i = j ∧ r = s := by
  have hi := congrFun h i
  by_cases e : i = j
  · subst j
    cases r <;> cases s <;> simp [neighbor, sign] at hi ⊢ <;> omega
  · cases r <;> simp [neighbor, sign, e] at hi

private theorem drift_neighbor (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    symDrift (lp.single 2 (neighbor k j s) v) k = symBlock k j s v := by
  have z (i : Fin 3) (r : Bool) (hne : ¬(i = j ∧ r = s)) :
      symBlock k i r ((lp.single 2 (neighbor k j s) v : Lattice) (neighbor k i r)) = 0 := by
    rw [lp.single_apply_ne _ _ _ (mt neighbor_unique hne), symBlock_zero]
  rw [symDrift_apply, Finset.sum_eq_single j, Finset.sum_eq_single s]
  · rw [lp.single_apply_self]
  · exact fun r _ hr => z _ _ fun e => hr e.2
  · simp
  · exact fun i _ hi => Finset.sum_eq_zero fun r _ => z _ _ fun e => hi e.1
  · simp

private theorem drift_off {k l : Wave} (h : distance k l ≠ 1) (v : Vec) :
    symDrift (lp.single 2 l v) k = 0 := by
  rw [symDrift_apply]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
  have ne : neighbor k j s ≠ l := fun e => h (e ▸ distance_neighbor k j s)
  rw [lp.single_apply_ne _ _ _ ne, symBlock_zero]

private theorem offsite {u v : Key} (hu : inCore u.1) (hv : inCore v.1) (hne : u.1 ≠ v.1) :
    coeff u v = -(max (mult u.1) (mult v.1) : ℕ) *
      ⟪symDrift (impulse v) u.1, EuclideanSpace.single u.2 (1 : ℝ)⟫_ℝ := by
  unfold coeff Direct.entry impulse
  rw [Direct.boundary_orthogonal hu.2.2 hv.2.2 hne, lp.inner_single_left,
    lp.single_apply_ne _ _ _ hne, inner_zero_right, symDrift_inner,
    real_inner_comm, lp.inner_single_right]
  ring

theorem far {u v : Key} (hu : inCore u.1) (hv : inCore v.1) (h : 1 < distance u.1 v.1) :
    coeff u v = 0 := by
  have ne : u.1 ≠ v.1 := by
    intro e
    simp [distance, e] at h
  rw [offsite hu hv ne, impulse, drift_off (ne_of_gt h), inner_zero_left, mul_zero]

theorem adjacent {u v : Key} (hu : inCore u.1) (hv : inCore v.1) (h : distance u.1 v.1 = 1) :
    coeff u v = -(max (mult u.1) (mult v.1) : ℕ) *
      ⟪symBlock u.1 (axis u.1 v.1) (side u.1 v.1 (axis u.1 v.1))
        (EuclideanSpace.single v.2 1), EuclideanSpace.single u.2 (1 : ℝ)⟫_ℝ := by
  have ne : u.1 ≠ v.1 := by
    intro e
    simp [distance, e] at h
  rw [offsite hu hv ne, impulse]
  have he := drift_neighbor u.1 (axis u.1 v.1) (side u.1 v.1 (axis u.1 v.1))
    (EuclideanSpace.single v.2 1)
  rw [distance_one h] at he
  rw [he]

private theorem outside_step {k : Wave} (hk : inCore k) (j : Fin 3) (s : Bool) :
    (∃ i, 5 < (neighbor k j s i).natAbs) ↔ k j = 5 ∧ s = false := by
  have lower := hk.1 j
  have upper : (k j).natAbs ≤ 5 := le_of_not_gt fun h => hk.2.2 ⟨j, h⟩
  constructor
  · rintro ⟨i, hi⟩
    by_cases e : i = j
    · subst i
      cases s <;> simp [neighbor, sign] at hi ⊢ <;> omega
    · exact False.elim (hk.2.2 ⟨i, by simpa only [neighbor, if_neg e] using hi⟩)
  · rintro ⟨h, rfl⟩
    exact ⟨j, by simp [neighbor, sign, h]⟩

noncomputable def face (k : Wave) (a b j : Fin 3) : ℝ :=
  if k j = 5 then
    ⟪symBlock (neighbor k j false) j true (EuclideanSpace.single a 1),
      symBlock (neighbor k j false) j true (EuclideanSpace.single b 1)⟫_ℝ
  else 0

private theorem boundary {k : Wave} (hk : inCore k) (a b : Fin 3) :
    ⟪exterior 5 (symDrift (impulse (k, a))), exterior 5 (symDrift (impulse (k, b)))⟫_ℝ =
      ∑ j, face k a b j := by
  rw [exterior_inner, exterior_idem, symDrift_inner, impulse, lp.inner_single_left,
    symDrift_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have back := drift_neighbor (neighbor k j false) j true (EuclideanSpace.single b 1)
  rw [show neighbor (neighbor k j false) j true = k from neighbor_reverse k j false] at back
  simp only [Fintype.sum_bool, exterior_apply, outside_step hk, Bool.true_eq_false, and_false,
    and_true, if_false, symBlock_zero, zero_add, impulse, back, face]
  split
  · rw [real_inner_comm, symBlock_adjoint k, real_inner_comm]
    rfl
  · simp

theorem onsite {k : Wave} (hk : inCore k) (a b : Fin 3) :
    coeff (k, a) (k, b) = mult k * ((if a = b then q else 0) -
      (face k a b 0 + face k a b 1 + face k a b 2) / (q - t)) := by
  have h : distance k k ≠ 1 := by simp [distance]
  unfold coeff Direct.entry
  rw [boundary hk, Fin.sum_univ_three, impulse, impulse, lp.inner_single_left,
    lp.single_apply_self, lp.inner_single_right, drift_off h, inner_zero_left]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- Round the scaled magnitude to nearest, with ties away from zero. -/
def nearest (n : ℤ) (d : ℕ) : ℤ :=
  let a : ℕ := (2 ^ 49 * n.natAbs + d) / (2 * d)
  if n < 0 then -(a : ℤ) else (a : ℤ)

theorem nearest_bound (n : ℤ) {d : ℕ} (hd : 0 < d) :
    |2 ^ 80 * ((n : ℝ) / d) - 2 ^ 32 * (nearest n d : ℝ)| ≤ 2 ^ 31 := by
  let x := 2 ^ 49 * n.natAbs + d
  let a := x / (2 * d)
  have lo : (a : ℝ) * (2 * d) ≤ 2 ^ 49 * (n.natAbs : ℝ) + d := by
    exact_mod_cast Nat.div_mul_le_self x (2 * d)
  have hi : 2 ^ 49 * (n.natAbs : ℝ) + d < (a : ℝ) * (2 * d) + 2 * d := by
    exact_mod_cast Nat.lt_div_mul_add (a := x) (b := 2 * d) (by omega)
  have ha : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hreal : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [ha] at lo hi
  rw [abs_le, show nearest n d = if n < 0 then -(a : ℤ) else (a : ℤ) from rfl]
  split
  next hn =>
    rw [abs_of_neg (by exact_mod_cast hn : (n : ℝ) < 0)] at lo hi
    push_cast
    constructor <;> field_simp <;> linarith only [lo, hi]
  next hn =>
    rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hn : 0 ≤ (n : ℝ))] at lo hi
    push_cast
    constructor <;> field_simp <;> linarith only [lo, hi]

end Entry
end Navier.CyclicTail.Lattice.Five
