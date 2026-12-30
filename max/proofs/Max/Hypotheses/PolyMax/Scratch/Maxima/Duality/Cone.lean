import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Jet

/-! # The abstract exclusion argument

The dual cone in S coordinates consists of forms nonnegative on every rank-one product.
It is enough that one of the matrix slots act nontrivially. Nonnegativity on all physical
sources will imply these two hypotheses in `Limits`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Cone

open Jet Module Filter Topology
set_option autoImplicit false
noncomputable section

/-- The linear functional induced by a paired linear form on the first matrix. -/
def first (L : Dual ℝ Two) : Dual ℝ Sym where
  toFun S := L ((0, S), 0)
  map_add' A B := by
    rw [← map_add]
    simp [Prod.mk_add_mk]
  map_smul' c A := by
    simp only [RingHom.id_apply, ← map_smul]
    simp [Prod.smul_def]

/-- The linear functional induced on the second matrix. -/
def second (L : Dual ℝ Two) : Dual ℝ Sym where
  toFun S := L (0, (0, S))
  map_add' A B := by
    rw [← map_add]
    simp [Prod.mk_add_mk]
  map_smul' c A := by
    simp only [RingHom.id_apply, ← map_smul]
    simp [Prod.smul_def]

/-- Test a linear functional against all rank-one matrices. -/
def Positive (F : Dual ℝ Sym) : Prop := ∀ d, 0 ≤ F (outer d)

/-- The necessary sign of a form on the two matrix slots. -/
def Admissible (L : Dual ℝ Two) : Prop := Positive (first L) ∧ Positive (second L)

/-- At least one second derivative is really used. -/
def Active (L : Dual ℝ Two) : Prop := first L ≠ 0 ∨ second L ≠ 0

/-- A certificate tests the two marked sites with the opposite sign to all the other
physical sources. Neither equality at a marked site nor a dipole condition is imposed. -/
structure Certificate (x y a b : V) (L : Dual ℝ Two) : Prop where
  ne : L ≠ 0
  left : L (source x y a) ≤ 0
  right : L (source x y b) ≤ 0
  other : ∀ p, p ≠ x → p ≠ y → p ≠ a → p ≠ b → 0 ≤ L (source x y p)

/-- The determinant condition for the open cone of negative definite matrices. -/
theorem neg_iff (S : Sym) : Neg S ↔ S.1 < 0 ∧ S.2.1 ^ 2 < S.1 * S.2.2 := by
  constructor
  · intro h
    have ha : S.1 < 0 := by simpa [quad_apply] using h (1, 0) (by simp)
    have ne : (-S.2.1, S.1) ≠ (0 : V) := fun e => ha.ne (congrArg Prod.snd e)
    have hn := h (-S.2.1, S.1) ne
    simp only [quad_apply] at hn
    refine ⟨ha, ?_⟩
    apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr ha.le)
    linarith only [hn]
  rintro ⟨ha, det⟩ w ne
  rw [quad_apply]
  by_cases h : w.2 = 0
  · have hx : w.1 ≠ 0 := fun h' => ne (Prod.ext h' h)
    simpa [h] using mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hx)
  apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr ha.le)
  linarith only [sq_nonneg (S.1 * w.1 + S.2.1 * w.2),
    mul_pos (sub_pos.mpr det) (sq_pos_of_ne_zero h)]

theorem isOpen_neg : IsOpen {S | Neg S} := by
  simp_rw [neg_iff, Set.setOf_and]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- A rank-one test suffices to give the correct weak sign on a negative definite matrix. -/
theorem nonpos {F : Dual ℝ Sym} (hf : Positive F) {S : Sym} (hs : Neg S) : F S ≤ 0 := by
  obtain ⟨ha, det⟩ := (neg_iff S).mp hs
  have e : S.1 • S = outer (S.1, S.2.1) +
      (S.1 * S.2.2 - S.2.1 ^ 2) • outer (0, 1) := by
    ext <;> simp [outer]; ring
  have h := congrArg F e
  rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h' := add_nonneg (hf (S.1, S.2.1))
    (mul_nonneg (sub_nonneg.mpr det.le) (hf (0, 1)))
  exact nonpos_of_mul_nonneg_right (h.symm ▸ h') ha

/-- A nonzero test has strict sign on the open negative cone. -/
theorem strict {F : Dual ℝ Sym} (hf : Positive F) (ne : F ≠ 0) {S : Sym} (hs : Neg S) :
    F S < 0 := by
  by_contra! hn
  have all (T : Sym) : F T ≤ 0 := by
    have lim : Tendsto (fun t : ℝ => S + t • T) (𝓝[>] 0) (𝓝 S) := by
      have h := (show Continuous (fun t : ℝ => S + t • T) by fun_prop).tendsto 0
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    obtain ⟨t, ht, hneg⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (lim.eventually (isOpen_neg.eventually_mem hs))).exists
    have sign := nonpos hf hneg
    rw [map_add, map_smul, smul_eq_mul] at sign
    exact nonpos_of_mul_nonpos_right (by linarith) (show 0 < t from ht)
  apply ne
  apply LinearMap.ext
  intro T
  have h := all (-T)
  rw [map_neg] at h
  exact le_antisymm (all T) (neg_nonpos.mp h)

/-- At a critical pair the linear form splits into its two matrix tests. -/
theorem split {J : Two} (hx : J.1.1 = 0) (hy : J.2.1 = 0) (L : Dual ℝ Two) :
    L J = first L J.1.2 + second L J.2.2 := by
  change L J = L ((0, J.1.2), 0) + L (0, (0, J.2.2))
  rw [← map_add]
  congr 1
  ext <;> simp [hx, hy]

/-- Abstract dual exclusion. A nonnegative test value is incompatible with two
dominant critical jets whenever the matrix tests are admissible and active. -/
theorem exclude {L : Dual ℝ Two} (adm : Admissible L) (act : Active L) {J : Two}
    (sign : 0 ≤ L J) (hx : Dominant J.1) (hy : Dominant J.2) : False := by
  rw [split hx.1 hy.1] at sign
  apply sign.not_gt
  rcases act with h | h
  · exact add_neg_of_neg_of_nonpos (strict adm.1 h hx.2) (nonpos adm.2 hy.2)
  exact add_neg_of_nonpos_of_neg (nonpos adm.1 hx.2) (strict adm.2 h hy.2)

/-- Evaluation on the paired jet is a sum of evaluations on actual point sources. -/
theorem sum_nonneg {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ} {x y : V} {L : Dual ℝ Two}
    (sign : ∀ j, 0 ≤ q j * L (source x y (p j))) : 0 ≤ L (paired p x y q) := by
  rw [paired_eq, map_sum]
  exact Finset.sum_nonneg fun j _ => by rw [map_smul, smul_eq_mul]; exact sign j

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Cone
