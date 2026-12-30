import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar

/-! # A reversed distance ratio at every pair of split maxima

At a maximum the signed height moment has the opposite sign to the height
of the observation. A pair of maxima on opposite sides therefore requires
a pair of active positive labels on opposite sides for which the relative
distance order is reversed. The two labels are strict, so no positive
label on the marked line can serve.

This comparison works with any numbers of sources on either side and any
strengths at the marks. A single near label must realize the reversal
against some far label for every upper and lower observation pair.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplit

open Electrostatics Challenge Ridge RidgeFar DefectBasic Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {X Y v e : Space} {b : ℝ}

private theorem reverse_order {w r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hx : ∑ j, w j < 0) (hy : 0 < ∑ j, w j * r j ^ 3) :
    ∃ k j, 0 < w k ∧ w j < 0 ∧ r j < r k := by
  obtain ⟨i,pos⟩ : ∃ i, 0 < w i * r i ^ 3 := by
    by_contra! bad
    exact hy.not_ge (sum_nonpos fun j _ => bad j)
  let good := univ.filter fun j => 0 < w j
  have hi : i ∈ good := mem_filter.mpr ⟨mem_univ _,pos_of_mul_pos_left pos (pow_pos (hr _) _).le⟩
  obtain ⟨k,hk,top⟩ := good.exists_max_image r ⟨i,hi⟩
  have neg := mul_neg_of_neg_of_pos hx (pow_pos (hr k) 3)
  rw [sum_mul] at neg
  obtain ⟨j,lt⟩ : ∃ j, w j * r k ^ 3 < w j * r j ^ 3 := by
    by_contra! bad
    exact (neg.trans hy).not_ge (sum_le_sum fun j _ => bad j)
  refine ⟨k,j,(mem_filter.mp hk).2,?_⟩
  rcases lt_trichotomy (w j) 0 with dn | eq | up
  · exact ⟨dn, lt_of_not_ge fun le => lt.not_ge (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (hr _).le le 3) dn.le)⟩
  · simp [eq] at lt
  exact (lt.not_ge (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hr _).le (top _ (mem_filter.mpr ⟨mem_univ _,up⟩)) 3) up.le)).elim

/-- Weighted first moment of one source about the marked line. -/
def term (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (e X : Space) (j : Fin n) :=
  weight p q X j * ⟪e, p j - p i⟫

/-- The height moment at equilibrium is the total weight times the observation height. -/
theorem moment (eq : X ∈ equilibria q p) (i : Fin n) (e : Space) :
    ∑ j, term p q i e X j = (∑ j, weight p q X j) * ⟪e, X - p i⟫ := by
  have h := congrArg (fun z => ⟪e, z⟫) (mem_iff.mp eq).2
  simp only [field, inner_sum, real_inner_smul_right, inner_zero_right] at h
  symm
  rw [← sub_eq_zero, sum_mul, ← sum_sub_distrib, ← h]
  refine sum_congr rfl fun j _ => ?_
  rw [term, ← mul_sub, ← inner_sub_right, sub_sub_sub_cancel_right]

private theorem active (f : Frame p i l v e b) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    {j : Fin n} (nz : term p q i e X j ≠ 0) :
    0 < q j ∧ 0 < weight p q X j := by
  have ji : j ≠ i := fun eq => nz (by simp [term,eq])
  have jl : j ≠ l := fun eq => nz (by simp [term,eq,f.perp])
  have u : 0 < q j := (pos j ji jl).lt_of_ne fun eq => nz (by simp [term,weight,← eq])
  exact ⟨u, (div_nonneg u.le (pow_nonneg dist_nonneg 3)).lt_of_ne fun eq =>
    nz (by rw [term,weight,← eq,zero_mul])⟩

/-- Some active near label has strictly larger upper-to-lower distance ratio
than some active far label. The strengths need not be the same. -/
theorem reversal (f : Frame p i l v e b) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (mx : Maximum p q v b X) (my : Maximum p q v b Y)
    (up : 0 < ⟪e, X - p i⟫) (dn : ⟪e, Y - p i⟫ < 0) :
    ∃ k j, 0 < q k ∧ 0 < q j ∧ 0 < ⟪e, p k - p i⟫ ∧ ⟪e, p j - p i⟫ < 0 ∧
      dist X (p j) / dist Y (p j) < dist X (p k) / dist Y (p k) := by
  have off := (mem_iff.mp mx.1).1
  have out := (mem_iff.mp my.1).1
  have hx : ∑ j, term p q i e X j < 0 := by
    rw [moment mx.1]
    exact mul_neg_of_neg_of_pos
      (((Offplane.crest_iff f.unit f.level mx.2.1 off).mp mx.2.2).1) up
  have hy : 0 < ∑ j, term p q i e X j * (dist X (p j) / dist Y (p j)) ^ 3 := by
    have eq (j : Fin n) : term p q i e X j * (dist X (p j) / dist Y (p j)) ^ 3 =
        term p q i e Y j := by
      have hr := dist_pos.mpr (off j)
      have hs := dist_pos.mpr (out j)
      unfold term weight
      field_simp
    simp only [eq, moment my.1]
    exact mul_pos_of_neg_of_neg
      (((Offplane.crest_iff f.unit f.level my.2.1 out).mp my.2.2).1) dn
  obtain ⟨k,j,hk,hj,lt⟩ := reverse_order
    (fun j => div_pos (dist_pos.mpr (off j)) (dist_pos.mpr (out j))) hx hy
  obtain ⟨qk,wk⟩ := active f pos hk.ne'
  obtain ⟨qj,wj⟩ := active f pos hj.ne
  exact ⟨k,j,qk,qj,pos_of_mul_pos_right hk wk.le,neg_of_mul_neg_right hj wj.le,lt⟩

/-- With exactly one near label the larger ratio must be the pole's. -/
theorem single (s : Single p q i l k v e b)
    (mx : Maximum p q v b X) (my : Maximum p q v b Y)
    (up : 0 < ⟪e, X - p i⟫) (dn : ⟪e, Y - p i⟫ < 0) :
    ∃ j, 0 < q j ∧ ⟪e, p j - p i⟫ < 0 ∧
      dist X (p j) / dist Y (p j) < dist X (p k) / dist Y (p k) := by
  obtain ⟨a,j,qa,qj,ha,hj,lt⟩ :=
    reversal s.toFrame (fun m hi hl => (s.pos m hi hl).le) mx my up dn
  have eq : a = k := Set.mem_singleton_iff.mp ((sources s).symm ▸
    (show a ∈ {m | 0 < q m ∧ p m ∈ side p i e} from ⟨qa,ha⟩))
  exact ⟨j,qj,hj,by rwa [← eq]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplit
