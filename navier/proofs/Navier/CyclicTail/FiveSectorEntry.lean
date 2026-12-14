import Navier.CyclicTail.FiveSectorOrbit

/-! Count relative reflections in the corrected matrix on the octant. -/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

theorem mult_pos (k : Wave) : 0 < mult k := by
  exact Finset.prod_pos fun _ _ => by split <;> decide

private theorem reflect_fixed (u : Key) (e : Sector) :
    reflect e u = u ↔ ∀ i, u.1 i = 0 ∨ e i = true := by
  constructor
  · intro h i
    have hi := congrFun (congrArg Prod.fst h) i
    rw [reflect_coord] at hi
    cases he : e i
    · simp [sign, he] at hi
      exact Or.inl (by omega)
    · exact Or.inr rfl
  · intro h
    refine Prod.ext (funext fun i => ?_) (by simp [reflect, moved])
    rw [reflect_coord]
    rcases h i with hz | he
    · simp [hz]
    · simp [he, sign]

theorem fixed_count (u : Key) :
    (mult u.1 : ℝ) * (∑ e : Sector, if reflect e u = u then (1 : ℝ) else 0) = 8 := by
  let f := fun i (b : Bool) => if u.1 i = 0 ∨ b = true then (1 : ℝ) else 0
  have prod (e : Sector) :
      (if reflect e u = u then (1 : ℝ) else 0) = ∏ i, f i (e i) := by
    split
    · rename_i he
      exact (Finset.prod_eq_one fun i _ => if_pos ((reflect_fixed u e).mp he i)).symm
    · rename_i he
      rw [reflect_fixed] at he
      obtain ⟨i, hi⟩ := not_forall.mp he
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  simp only [prod, ← Fintype.prod_sum f, mult, Nat.cast_prod, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _ : Fin 3, (2 : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : u.1 i = 0 <;> norm_num [hi, f, Fintype.sum_bool]
    _ = 8 := by norm_num

private abbrev kernel (u v : Key) := Direct.entry 5 q t (impulse u) (impulse v)

private theorem adjacent {u v : Key} (hu : ¬outsideCube 5 u.1) (hv : ¬outsideCube 5 v.1)
    (h : kernel u v ≠ 0) (ne : u.1 ≠ v.1) : ∃ j s, neighbor v.1 j s = u.1 := by
  by_contra off
  have h0 : symDrift (impulse u) v.1 = 0 := by
    rw [symDrift_apply]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
    rw [impulse, lp.single_apply_ne _ _ _ (show neighbor v.1 j s ≠ u.1 from
      fun he => off ⟨j, s, he⟩), symBlock_zero]
  apply h
  unfold kernel Direct.entry
  unfold impulse at h0 ⊢
  rw [lp.inner_single_right, lp.inner_single_right, h0, inner_zero_left,
    lp.single_apply_ne _ _ _ ne.symm, inner_zero_left,
    Direct.boundary_orthogonal hu hv ne]
  simp

private theorem abs_reflect (e : Sector) (v : Key) (i : Fin 3) :
    ((reflect e v).1 i).natAbs = (v.1 i).natAbs := by
  rw [reflect_coord]
  cases e i <;> simp [sign]

/-- When the smaller orbit has a nonzero coordinate, that coordinate
cannot be reversed by a contributing relative reflection. -/
private theorem fixed_of_entry {u v : Key} (hu : inCore u.1) (hv : inCore v.1)
    (hle : mult u.1 ≤ mult v.1) (e : Sector) (h : kernel u (reflect e v) ≠ 0) :
    reflect e u = u := by
  refine (reflect_fixed u e).mpr fun i => ?_
  by_contra bad
  push Not at bad
  have hi : (reflect e v).1 i = - v.1 i := by simp [reflect_coord, sign, bad.2]
  have hu0 := hu.1 i
  have hv0 := hv.1 i
  have ne : u.1 i ≠ (reflect e v).1 i := by omega
  have hv' : ¬outsideCube 5 (reflect e v).1 :=
    mt (outside_mode 0 e 5 v.1).mp hv.2.2
  obtain ⟨j, s, hj⟩ := adjacent hu.2.2 hv' h (fun eq => ne (congrFun eq i))
  have he := congrFun hj i
  have hij : i = j := by
    by_contra hn
    exact ne (by simpa only [neighbor, if_neg hn] using he.symm)
  subst j
  have hz : v.1 i = 0 := by
    cases s <;> simp [neighbor, hi, sign] at he <;> omega
  have heq : (∏ a ∈ Finset.univ.erase i, if u.1 a = 0 then 1 else 2) =
      ∏ a ∈ Finset.univ.erase i, if v.1 a = 0 then 1 else (2 : ℕ) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha' : (reflect e v).1 a = u.1 a := by
      simpa only [neighbor, if_neg (Finset.mem_erase.mp ha).1] using congrFun hj a
    have hab := abs_reflect e v a
    rw [ha'] at hab
    have hiff : u.1 a = 0 ↔ v.1 a = 0 := by omega
    simp only [hiff]
  have hm : mult u.1 = mult v.1 * 2 := by
    unfold mult
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun a => if v.1 a = 0 then 1 else (2 : ℕ))
        (Finset.mem_univ i), heq, if_neg bad.1, if_pos hz, mul_one]
  have := mult_pos v.1
  omega

private theorem fixed_term {σ : Sector} {u : Key} (hu : valid σ u)
    (e : Sector) (v : Key) (he : reflect e u = u) :
    amp σ e v * kernel u (reflect e v) = kernel u v := by
  have h := entry_moved 0 e u v
  change twist e u * twist e v * kernel (reflect e u) (reflect e v) = kernel u v at h
  rw [he] at h
  have hc : char σ e = twist e u := by
    have ha : char σ e * twist e u = 1 := amp_fixed hu he
    calc
      _ = char σ e * (twist e u * twist e u) := by rw [twist_sq, mul_one]
      _ = _ := by rw [← mul_assoc, ha, one_mul]
  rwa [amp, hc]

private theorem relative_sum {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v)
    (hle : mult u.1 ≤ mult v.1) :
    (mult u.1 : ℝ) * (∑ f : Sector, amp σ f v * kernel u (reflect f v)) = 8 * kernel u v := by
  rw [← fixed_count u, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  split
  · rename_i he
    rw [one_mul, fixed_term hu f v he]
  · rename_i he
    have hz : kernel u (reflect f v) = 0 :=
      of_not_not (mt (fixed_of_entry hu.1 hv.1 hle f) he)
    rw [hz, mul_zero, zero_mul]

theorem entry_sum {ι : Type*} (S : Finset ι) (f : ι → Lattice) (y : Lattice) :
    Direct.entry 5 q t (∑ i ∈ S, f i) y = ∑ i ∈ S, Direct.entry 5 q t (f i) y := by
  simp only [Direct.entry, map_sum, sum_inner, Finset.mul_sum, Finset.sum_div,
    Finset.sum_sub_distrib]

theorem entry_sum_right {ι : Type*} (S : Finset ι) (f : ι → Lattice) (x : Lattice) :
    Direct.entry 5 q t x (∑ i ∈ S, f i) = ∑ i ∈ S, Direct.entry 5 q t x (f i) := by
  rw [Direct.entry_symm, entry_sum]
  exact Finset.sum_congr rfl fun _ _ => Direct.entry_symm _ _

private theorem translated_term (σ τ e f : Sector) (u v : Key) :
    amp σ e u * amp τ (translate e f) v * kernel (reflect e u) (reflect (translate e f) v) =
      char σ e * char τ e * (amp τ f v * kernel u (reflect f v)) := by
  have h := entry_moved 0 e u (reflect f v)
  change twist e u * twist e (reflect f v) * kernel (reflect e u)
    (reflect e (reflect f v)) = kernel u (reflect f v) at h
  rw [twist_reflect] at h
  rw [amp_translate, reflect_translate, ← h]
  unfold amp
  ring

private theorem column_entry (σ τ : Sector) (u v : Key) :
    Direct.entry 5 q t (column σ u) (column τ v) =
      ((mult u.1 : ℝ) / 8 * ((mult v.1 : ℝ) / 8)) *
      ((if σ = τ then (8 : ℝ) else 0) *
        (∑ f : Sector, amp τ f v * kernel u (reflect f v))) := by
  rw [column, column, entry_scale, entry_sum, ← char_orth, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [entry_sum_right, ← Equiv.sum_comp (translate e), Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [entry_scale]
  exact translated_term σ τ e f u v

theorem entry_orth {σ τ : Sector} (ne : σ ≠ τ) (u v : Key) :
    Direct.entry 5 q t (column σ u) (column τ v) = 0 := by
  rw [column_entry, if_neg ne, zero_mul, mul_zero]

private theorem entry_ordered {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v)
    (hle : mult u.1 ≤ mult v.1) :
    Direct.entry 5 q t (column σ u) (column σ v) = coeff u v := by
  rw [column_entry, if_pos rfl, coeff, max_eq_right hle]
  change _ = (mult v.1 : ℝ) * kernel u v
  linarith only [congrArg (fun z : ℝ => (mult v.1 : ℝ) * z) (relative_sum hu hv hle)]

theorem entry_column {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v) :
    Direct.entry 5 q t (column σ u) (column σ v) = coeff u v := by
  rcases le_total (mult u.1) (mult v.1) with h | h
  · exact entry_ordered hu hv h
  · rw [Direct.entry_symm, entry_ordered hv hu h, coeff, coeff, max_comm, Direct.entry_symm]

end
end Navier.CyclicTail.Lattice.Five
