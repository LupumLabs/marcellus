import Navier.CyclicTail.FiveColumn
import Navier.CyclicTail.FiveEntryCore

/-! Rational entries of the directed amplitude-twenty operator in signed columns. -/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

private def projected (u : Key) (i : Fin 3) : ℚ :=
  (if i = u.2 then 1 else 0) - (u.1 u.2 : ℚ) / weight u.1 * u.1 i

private def directedEdge (u v : Key) : ℚ :=
  let j := Entry.axis u.1 v.1
  let s := Entry.side u.1 v.1 j
  10 * ((sign s : ℚ) * u.1 (j + 1) * (∑ i, projected u i * projected v i) +
    projected u (j + 1) * projected v j) / weight v.1

/-- Sector dependence enters through validity of the two keys. Rows index outputs. -/
def directed (_σ : Sector) (u v : Key) : ℚ :=
  if distance u.1 v.1 = 1 then
    (max (mult u.1) (mult v.1) : ℕ) * directedEdge u v
  else if u = v then mult u.1 else 0

theorem directed_zero (σ : Sector) (u v : Key) (h : distance u.1 v.1 ≠ 1) (hne : u ≠ v) :
    directed σ u v = 0 := by
  rw [directed, if_neg h, if_neg hne]

/-- The same edge in both directions, with orbit masses four and eight. -/
theorem directed_unequal :
    directed ![false, false, false] (![4, 1, 0], 2) (![4, 1, 1], 0) = 320 / 81 ∧
    directed ![false, false, false] (![4, 1, 1], 0) (![4, 1, 0], 2) = -560 / 153 := by
  decide +kernel

noncomputable section

private def forward : SignedForm where
  form x y := ⟪x, drift y⟫_ℝ
  scale a c u v := by rw [map_smul, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  sum_left S f v := sum_inner S f (drift v)
  sum_right S f v := by rw [map_sum, inner_sum]
  invariant r e := fun h g => carried_inner r e h (carried_forward r e g)

private def transposeForm (B : SignedForm) : SignedForm where
  form x y := B.form y x
  scale a c u v := by rw [B.scale, mul_comm c]
  sum_left S f v := B.sum_right S f v
  sum_right S f v := B.sum_left S f v
  invariant r e := fun h g => B.invariant r e g h

/-- A contributing reflection must leave the smaller orbit's representative fixed. -/
private theorem fixed_of_neighbor {u v : Key} (hu : inCore u.1) (hv : inCore v.1)
    (hle : mult u.1 ≤ mult v.1) {e : Sector} {j : Fin 3} {s : Bool}
    (h : neighbor u.1 j s = (reflect e v).1) : reflect e u = u := by
  refine Prod.ext (funext fun i => ?_) (by simp [reflect, moved])
  rw [reflect_coord]
  cases he : e i
  · simp only [sign, Bool.false_eq_true, if_false, neg_one_mul]
    by_contra bad
    have hi := congrFun h i
    rw [reflect_coord, he] at hi
    have hu0 := hu.1 i
    have hv0 := hv.1 i
    have eq : i = j := by
      by_contra ne
      simp [neighbor, ne, sign] at hi
      omega
    subst j
    have hz : v.1 i = 0 := by
      cases s <;> simp [neighbor, sign] at hi <;> omega
    apply (not_lt_of_ge hle)
    unfold mult
    refine Finset.prod_lt_prod (fun _ _ => by split <;> decide) ?_ ⟨i, Finset.mem_univ _, ?_⟩
    · intro a _
      by_cases ha : a = i
      · simp [ha, hz, show u.1 i ≠ 0 by omega]
      have ha' := congrFun h a
      rw [reflect_coord] at ha'
      cases ea : e a <;> simp [neighbor, ha, ea, sign] at ha' <;> simp [ha']
    · simp [hz, show u.1 i ≠ 0 by omega]
  · simp [sign]

private theorem fixed_pair (B : SignedForm) {σ : Sector} {u : Key} (hu : valid σ u)
    (e : Sector) (v : Key) (he : reflect e u = u) :
    amp σ e v * B.kernel u (reflect e v) = B.kernel u v := by
  have h := B.invariant 0 e (carried_impulse 0 e u) (carried_impulse 0 e v)
  rw [B.scale] at h
  change twist e u * twist e v * B.kernel (reflect e u) (reflect e v) = B.kernel u v at h
  have hc : char σ e = twist e u := by
    have ha : char σ e * twist e u = 1 := amp_fixed hu he
    calc
      _ = char σ e * (twist e u * twist e u) := by rw [twist_sq, mul_one]
      _ = _ := by rw [← mul_assoc, ha, one_mul]
  rw [amp, hc, ← h, he]

private theorem ordered (B : SignedForm)
    (support : ∀ u v, B.kernel u v ≠ 0 → ∃ j s, neighbor u.1 j s = v.1)
    {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v) (hle : mult u.1 ≤ mult v.1) :
    B.form (column σ u) (column σ v) = (mult v.1 : ℝ) * B.kernel u v := by
  have hsum :
      (mult u.1 : ℝ) * (∑ f : Sector, amp σ f v * B.kernel u (reflect f v)) =
        8 * B.kernel u v := by
    rw [← fixed_count u, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    split
    · rename_i he
      rw [one_mul, fixed_pair B hu f v he]
    · rename_i he
      have hz : B.kernel u (reflect f v) = 0 := by
        by_contra hn
        obtain ⟨j, s, h⟩ := support u (reflect f v) hn
        exact he (fixed_of_neighbor hu.1 hv.1 hle h)
      rw [hz, mul_zero, zero_mul]
  rw [B.column_form, if_pos rfl, SignedForm.entry]
  linarith only [congrArg (fun z : ℝ => (mult v.1 : ℝ) * z) hsum]

private theorem forward_support (u v : Key) (h : forward.kernel u v ≠ 0) :
    ∃ j s, neighbor u.1 j s = v.1 := by
  by_contra! off
  apply h
  change ⟪impulse u, drift (impulse v)⟫_ℝ = 0
  rw [impulse, lp.inner_single_left, drift_action]
  simp only [impulse, lp.single_apply_ne _ _ _ (off _ _)]
  simp [block, project]

private theorem column_forward {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v) :
    ⟪column σ u, drift (column σ v)⟫_ℝ =
      (max (mult u.1) (mult v.1) : ℕ) * forward.kernel u v := by
  rcases le_total (mult u.1) (mult v.1) with h | h
  · rw [max_eq_right h]
    exact ordered forward forward_support hu hv h
  · rw [max_eq_left h]
    refine ordered (transposeForm forward) ?_ hv hu h
    intro x y hxy
    obtain ⟨j, s, hs⟩ := forward_support y x hxy
    exact ⟨j, !s, by rw [← hs, neighbor_reverse]⟩

private theorem at_neighbor (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    drift (lp.single 2 (neighbor k j s) v) k = block k j s v := by
  have z (i : Fin 3) (r : Bool) (hne : ¬(i = j ∧ r = s)) :
      block k i r ((lp.single 2 (neighbor k j s) v : Lattice) (neighbor k i r)) = 0 := by
    have ne : neighbor k i r ≠ neighbor k j s := by
      intro h
      have hi := congrFun h i
      by_cases e : i = j
      · subst j
        cases r <;> cases s <;> simp [neighbor, sign] at hi hne <;> omega
      · cases r <;> simp [neighbor, sign, e] at hi
    rw [lp.single_apply_ne _ _ _ ne]
    simp [block, project]
  rw [drift_action, Finset.sum_eq_single j, Finset.sum_eq_single s]
  · rw [lp.single_apply_self]
  · exact fun r _ hr => z _ _ fun e => hr e.2
  · simp
  · exact fun i _ hi => Finset.sum_eq_zero fun r _ => z _ _ fun e => hi e.1
  · simp

private theorem projected_cast (u : Key) (i : Fin 3) :
    (projected u i : ℝ) = project u.1 (EuclideanSpace.single u.2 1) i := by
  by_cases h : i = u.2 <;> simp [h, projected, project, EuclideanSpace.inner_single_right, waveVec]

private theorem directedEdge_cast {u v : Key} (hu : inCore u.1) (hv : inCore v.1)
    (h : distance u.1 v.1 = 1) :
    (directedEdge u v : ℝ) = (20 / 6 : ℝ) * forward.kernel u v := by
  let j := Entry.axis u.1 v.1
  let s := Entry.side u.1 v.1 j
  have step : neighbor u.1 j s = v.1 := Entry.distance_one h
  have hd := at_neighbor u.1 j s (EuclideanSpace.single v.2 1)
  rw [step] at hd
  change _ = _ * ⟪impulse u, drift (impulse v)⟫_ℝ
  rw [impulse, impulse, lp.inner_single_left, hd, real_inner_comm, block_inner]
  simp only [edge, step, if_pos (And.intro hu.2.1 hv.2.1)]
  simp only [directedEdge, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sum,
    Rat.cast_intCast, Rat.cast_ofNat, projected_cast, PiLp.inner_apply, Real.inner_apply]
  dsimp only [j, s]
  ring

theorem directed_eq {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v) :
    ⟪column σ u, atAmplitude 20 (column σ v)⟫_ℝ = (directed σ u v : ℝ) := by
  rw [atAmplitude, add_apply, id_apply, smul_apply, inner_add_right, real_inner_smul_right,
    column_inner hu hv, column_forward hu hv, directed]
  by_cases h : distance u.1 v.1 = 1
  · have ne : u ≠ v := by
      rintro rfl
      simp [distance] at h
    rw [if_neg (fun hu' => ne hu'.2), if_pos h, Rat.cast_mul, Rat.cast_natCast,
      directedEdge_cast hu.1 hv.1 h]
    ring
  · have hz : forward.kernel u v = 0 := by
      by_contra hn
      obtain ⟨j, s, hs⟩ := forward_support u v hn
      exact h (hs ▸ Entry.distance_neighbor u.1 j s)
    rw [if_neg h, hz]
    by_cases he : u = v <;> simp [he]

end
end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.directed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.directed_eq
