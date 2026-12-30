import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCharge
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSupport

/-! # What must fail on a charged heavy row

The first visible gain range cannot carry weight. At higher depths
the local tests still constrain small donors, close pairs and projected
changes. The same list of opposing labels fails at every valid depth.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSupport

open Electrostatics Conditioned Resolution Resolution.SplitScale
open Level JointTailCensus JointMixedStrong JointWeakFloor JointTailComponent
open JointMixedRoot JointMixedReplacement JointWeakDeleteCharge
open JointWeakDeleteCensus JointWeakDeleteCertificate JointWeakDeleteSignal
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m L r l : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x : Space} {τ : ℝ} {j : Fin n}

omit [NeZero n] in
theorem exists_gain (root : Nondegenerate p q x) : ∃ G, Gain p q x G := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ (field p q) x)
    (LinearMap.ker_eq_bot.mpr root.2.1) (LinearMap.range_eq_top.mpr root.2.2)
  obtain ⟨G,h⟩ := pow_unbounded_of_one_lt (slope p q x * ‖e.symm.toContinuousLinearMap‖)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨G,fun v => ?_⟩
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have inv : ‖v‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e v‖ := by
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e v)
  exact (mul_le_mul_of_nonneg_left inv sn).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

theorem depth (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) (gain : Gain p q x L) :
    2^JointPolynomialCrowd.level n < 2*(L-34)+94 := by
  have act : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  have old := (JointTailCensus.regular s x hx).1
  have mem : x ∈ cell p q (JointPolynomialCrowd.level n) x :=
    mem_connectedComponentIn (Component.core_small act (Component.root_core act old))
  by_contra! fine
  have hi : Gain p q x (L-34+2*0+34) := fun v => (gain v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _))
  exact JointMixedSupport.hidden hn hp hq h s hx pos le_rfl (L := L-34) (W := 0)
    (by simpa using fine) x mem (Or.inl hi)

theorem witness (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hr : 1 ≤ r) (mem : x ∈ big s τ j r l) :
    ∃ T : Finset (Fin n), l < T.card ∧ (∃ G, Gain p q x G) ∧ ∀ G, Gain p q x G →
      2^JointPolynomialCrowd.level n < 2*(G-34)+94 ∧
      ∀ i ∈ T, i ≠ j ∧ against p q i x ∧
        gap p x * slope p q x < 2^(2*G+19) * signal p q i j x ∧
        (gap p x * slope p q x < 2^(G+12) * signal p q i j x ∨
          ∀ u, fderiv ℝ (field p q) x u = RaySignedPair.change (q i) x (p j) (p i) →
            reach p x G < 2 * ‖u‖) ∧
        ∀ R A, ¬MatrixTest p q i j x R A := by
  obtain ⟨row,many⟩ := Finset.mem_filter.mp mem
  obtain ⟨hx,high⟩ := Finset.mem_filter.mp row
  have pos : 0 < JointMixedRoot.weight s τ x := by
    by_contra! low
    rw [nonpos_iff_eq_zero.mp low,tsub_zero,mul_one] at high
    exact (show (1:ℝ≥0∞) ≤ r by exact_mod_cast hr).not_gt high
  have root := JointTailCensus.regular s x hx
  refine ⟨_,many,exists_gain root,fun G g => ⟨depth hn hp hq h s hx pos g,?_⟩⟩
  intro i hi
  obtain ⟨ne,sgn,no⟩ := sender hi
  have un := (Finset.mem_filter.mp hi).1
  exact ⟨ne,sgn,expensive ⟨j,hq j⟩ root g un,directional g un,
    fun R A test => no (Or.inr ⟨R,A,test⟩)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSupport
