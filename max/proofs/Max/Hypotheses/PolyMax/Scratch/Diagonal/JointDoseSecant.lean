import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSpread

/-! # Exact dose identity on a common coordinate plane

Apply the scalar mean value theorem separately to the three original
force components. Rows may be evaluated at different points. Cramer's
rule kills the transverse secant without any division by a Jacobian.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSecant

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteSpine JointWeakDeleteMerge JointMixedLinear JointMixedSliceMap
open JointMixedSliceGain JointOrderScale JointOrderSpread
open scoped Matrix
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q R b : Fin n → ℝ}
  {x y z : Space} {A : Mat} {k : Axis} {t u : ℝ}

def Rows (p : Fin n → Space) (q : Fin n → ℝ) (V : Set Space) (A : Mat) :=
  ∀ i, ∃ w ∈ V, ∀ j, A i j = J p q w i j

def column (p : Fin n → Space) (b : Fin n → ℝ) (A : Mat) (k : Axis) (z : Space) :=
  read A k (field p b z)

theorem secant {V : Set Space} (cv : Convex ℝ V) (clear : ∀ w ∈ V, ∀ i, w ≠ p i)
    (hy : y ∈ V) (hz : z ∈ V) (q : Fin n → ℝ) :
    ∃ A, Rows p q V A ∧
      A *ᵥ FoldCramer.coord (z-y) = FoldCramer.coord (field p q z - field p q y) := by
  let w (a : ℝ) := y + a • (z-y)
  have mem (a) (ha : a ∈ Icc (0:ℝ) 1) : w a ∈ V := cv.add_smul_sub_mem hy hz ha
  have one (i : Axis) :
      ∃ v ∈ V, (J p q v *ᵥ FoldCramer.coord (z-y)) i =
        FoldCramer.coord (field p q z - field p q y) i := by
    let f (a : ℝ) := field p q (w a) i
    let g (a : ℝ) := fderiv ℝ (field p q) (w a) (z-y) i
    have hd (a) (ha : a ∈ Icc (0:ℝ) 1) : HasDerivAt f (g a) a := by
      have dw : HasDerivAt w (z-y) a := by
        simpa only [one_smul] using (((hasDerivAt_id' a).smul_const (z-y)).const_add y)
      have df := (analyticAt_field (clear _ (mem a ha)) q).differentiableAt.hasFDerivAt
      exact (coord i).hasFDerivAt.comp_hasDerivAt a (df.comp_hasDerivAt a dw)
    obtain ⟨a,ha,eq⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => hd a (Ioo_subset_Icc_self ha))
    have hit := mem a (Ioo_subset_Icc_self ha)
    have e : J p q (w a) = EventPhysical.coeff p q (w a) := by
      ext c d
      exact (EventPhysical.entries (clear _ hit) q c d).symm
    refine ⟨_,hit,?_⟩
    rw [e,FoldCramer.entry]
    change g a = field p q z i - field p q y i
    simpa [f,w] using eq
  choose v inV eq using one
  exact ⟨Matrix.of fun i j => J p q (v i) i j,
    fun i => ⟨_,inV i,fun _ => rfl⟩,funext eq⟩

theorem balance (sec :
    A *ᵥ FoldCramer.coord (z-y) = FoldCramer.coord (field p q z - field p q y))
    (same : y k = z k) (hy : Equilibrium p (load q Q t) y)
    (hz : Equilibrium p (load q R u) z) :
    t * column p (Q-q) A k y = u * column p (R-q) A k z := by
  have zero : read A k (field p q z - field p q y) = 0 := by
    change A.cramer (FoldCramer.coord (field p q z - field p q y)) k = 0
    rw [Matrix.cramer_eq_adjugate_mulVec,← sec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec]
    change A.det * (z k-y k) = 0
    rw [same,sub_self,mul_zero]
  have value {w : Space} {a : ℝ} {P : Fin n → ℝ} (h : Equilibrium p (load q P a) w) :
      field p q w = -(a • field p (P-q) w) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← JointMixedImpulse.affine]
    exact h.2
  rw [value hz,value hy,map_sub,map_neg,map_neg,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at zero
  exact neg_injective (sub_eq_zero.mp zero).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSecant
