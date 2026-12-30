import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceWeak

/-! # Four maximal minors on the retained mixed components

At the original depth the count is O(n^4) per donor. Every
singular observation succeeds at some precision, which may
depend on that point and the array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceCost

open Electrostatics Conditioned SignSpread FoldSpectral
open JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointMixedComponent JointMixedQuiet JointMixedSliceMap JointMixedSliceSpeed
open JointMixedSliceChannel JointMixedRegularTest JointMixedMinority JointMixedRegions
open JointPolynomialPrice
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {C : Block} {w : Point}

theorem linear_count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ T : Finset Space,
      (flagged p q i j (linear n) T).card ≤ K*n^4 := by
  obtain ⟨K,h⟩ := JointMixedQuiet.count
  refine ⟨K*2^3,?_⟩
  intro n _ p q i j r d T
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have le := (JointPolynomialPrice.range n).1
  calc
    _ ≤ K*n*(linear n+1)^3 := h r d _ _
    _ ≤ K*n*(2*n)^3 := by gcongr; omega
    _ = _ := by ring

theorem observed (r : Ready p q) (d : Directed q i j)
    (s : w ∈ singular p q (merge q i j)) :
    ∃ m, ∃ v, w ∈ hits p q (merge q i j) v m := by
  let Q := merge q i j
  let a := load q Q w.1
  obtain ⟨E,f⟩ := JointMixedChecks.frame s
  obtain ⟨proj,jac,_⟩ := JointMixedPrecision.factors r d s f
  obtain ⟨v,hv⟩ := JointMixedSliceFrame.coordinate E
  have sp : 0 < rate p q Q w :=
    (usable (aligned d) (active (r.prepared.active i) d.ne) s.1 s.2.1.1).pos
  have mp : 0 < |minor p q Q v w| := by
    rw [minor,sectionAt,JointMixedSliceFrame.at_fold f s.2.2,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg (sq_nonneg _),real_inner_smul_right,abs_mul,abs_of_pos sp]
    exact mul_pos (mul_pos (pow_pos jac _) (mul_pos sp proj)) (by linarith)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt
    (slope p a w.2 ^ 3 / |minor p q Q v w|) (by norm_num : (1:ℝ)<2)
  refine ⟨m,v,s.1,s.2.1,?_⟩
  rw [tol,inv_mul_le_iff₀ (by positivity)]
  exact (div_le_iff₀ mp).mp hm.le

theorem finite (r : Ready p q) (d : Directed q i j) (hc : C ∈ mixed p q i j T) :
    ∃ m, JointMixedSlicePrice.Visible p q i j m C := by
  obtain ⟨w,hw,s,_⟩ := fold r d hc
  obtain ⟨m,v,g⟩ := observed r d s
  exact ⟨m,v,w,hw,g⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceCost
