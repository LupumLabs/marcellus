import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRim

/-! # Only polynomially many strong visible starts travel far

Measure physical time. A lift between two flanking roots stays
within 2^(-m-50) of the starting time even at a fold. This test
also applies with the two arrays interchanged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseLong

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteSpine JointMixedSliceMap JointMixedSliceGain JointMixedRegularTest
open JointOrderScale JointOrderCoord JointOrderCurve JointMixedContinuum
open JointDoseStrong JointDoseRim
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {T : Finset Space} {x y : Space} {k : Axis} {w : Point} {K : Set Space}

def Far (d : ℕ) (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  ∃ C : Set Point, ∃ b : Point, MinimalJoin (0,x) b C ∧ C ⊆ graph p q Q ∧
    (∀ z, ((0:ℝ),z) ∈ C → z = x ∨ ((0:ℝ),z) = b) ∧ ∃ w ∈ C, tol d ≤ |w.1|

abbrev Long := @Far n 50

omit [NeZero n] in
theorem weaken {a b : ℕ} (le : a ≤ b) (h : Far a p q Q x) : Far b p q Q x := by
  obtain ⟨C,u,join,sub,ends,v,hv,big⟩ := h
  exact ⟨C,u,join,sub,ends,v,hv,le_trans (show tol b ≤ tol a from
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) le)) big⟩

theorem short (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (sub : K ⊆ room p q Q k m) (hw : w ∈ curve p q Q k (index m) K) :
    |w.1| < tol (m+50) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hw
  have off := (sub hu).1.1.1
  have safe := safety off live act
  have gt : tol m / 256 * (gap p u * slope p q u) <
      JointDosePower.magnitude p (Q-q) u := (sub hu).2
  have bp := (mul_pos (gap_pos off) (slope_pos act off)).trans_le
    (le_max_left (gap p u * slope p (Q-q) u) ‖field p (Q-q) u‖)
  have h : scaleTime p q (Q-q) u * gap p u < 256 / tol m := by
    rw [scaleTime,div_mul_eq_mul_div,div_lt_div_iff₀ bp (pos m)]
    unfold JointDosePower.magnitude at gt
    linarith only [gt]
  change |0 + scaleTime p q (Q-q) u * v k| < _
  rw [zero_add,abs_mul,abs_of_pos safe.pos]
  calc
    _ ≤ scaleTime p q (Q-q) u * limit p u (index m+1) :=
      mul_le_mul_of_nonneg_left ((coord_le k v).trans hv.1) safe.pos.le
    _ = fraction (index m+1) * (scaleTime p q (Q-q) u * gap p u) := by rw [limit,mul_left_comm]
    _ < fraction (index m+1) * (256 / tol m) :=
      mul_lt_mul_of_pos_left h (frac_pos _)
    _ = tol (m+50) := by
      unfold fraction tol
      rw [show index m + 1 + 54 = m + 50 + (m+8) by unfold index; omega,
        pow_add _ (m+50),pow_add _ m 8]
      field_simp
      norm_num

theorem extremal (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (tx : x ∈ T) (h : Test p q Q k m x) (long : Far (m+50) p q Q x) :
    ∃ s, x ∈ rim p q Q k m T s := by
  by_contra! no
  obtain ⟨K,sub,cp,pc,hx,a,ha,b,hb,_,_,ra,rb,lo,hi⟩ := flanks live act tx h no
  obtain ⟨C,u,join,phys,only,v,hv,large⟩ := long
  have zoneSub := sub.trans inter_subset_left
  obtain ⟨cc,cn,_⟩ := lifted live act cp pc zoneSub hx h.1
  obtain ⟨inc,coord⟩ := follows live act zoneSub
  have sa : a ≠ x := fun e => lo.ne (e ▸ rfl)
  have sb : b ≠ x := fun e => hi.ne' (e ▸ rfl)
  have stuck := JointOrderTrap.trap join cc cn (JointOrderCoord.continuous k)
    inc phys coord (start zoneSub hx h.1) (start zoneSub ha ra) (start zoneSub hb rb)
    lo hi (fun l => (only _ l).resolve_left sa) (fun l => (only _ l).resolve_left sb)
  exact large.not_gt (short live act sub (stuck hv))

def strongRoots (p : Fin n → Space) (q Q : Fin n → ℝ) (m : ℕ) (T : Finset Space) :=
  T.filter fun x => ∃ k, Test p q Q k m x

def travelers (p : Fin n → Space) (q Q : Fin n → ℝ) (m : ℕ) (T : Finset Space) :=
  (strongRoots p q Q m T).filter (Long p q Q)

def excursions (p : Fin n → Space) (q Q : Fin n → ℝ) (m : ℕ) (T : Finset Space) :=
  (strongRoots p q Q m T).filter (Far (m+50) p q Q)

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → (∃ i, (Q-q) i ≠ 0) → ∀ (m : ℕ) (T : Finset Space),
        (excursions p q Q m T).card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,h⟩ := JointDoseRim.cost
  refine ⟨6*K,?_⟩
  intro n _ p q Q live act m T
  let f (t : Axis × Bool) := rim p q Q t.1 m T t.2
  have sub : excursions p q Q m T ⊆ Finset.univ.biUnion f := by
    intro x hx
    obtain ⟨mem,long⟩ := Finset.mem_filter.mp hx
    obtain ⟨tx,k,test⟩ := Finset.mem_filter.mp mem
    obtain ⟨s,hs⟩ := extremal live act tx test long
    exact Finset.mem_biUnion.mpr ⟨(k,s),Finset.mem_univ _,hs⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _
    (K*n*(m+1)^3) (fun _ _ => h live act _ _ _ _)).trans ?_)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool,show Fintype.card Axis = 3 from
    Fintype.card_fin 3]
  exact le_of_eq (by ring)

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → (∃ i, (Q-q) i ≠ 0) → ∀ (m : ℕ) (T : Finset Space),
        (travelers p q Q m T).card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,h⟩ := price
  refine ⟨K,?_⟩
  intro n _ p q Q live act m T
  refine (Finset.card_le_card ?_).trans (h (p := p) live act m T)
  intro x hx
  exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hx).imp_right (weaken (by omega)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseLong
