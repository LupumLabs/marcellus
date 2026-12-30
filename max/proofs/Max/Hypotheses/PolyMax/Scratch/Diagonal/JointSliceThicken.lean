import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceClosed
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSlab

/-! # Surround closed inequalities by one regularized superlevel

On any compact enclosure, first thicken every inequality a little.
Then cut off a still smaller positive level of the product. This
regularization contains the whole original set and stays inside
any prescribed open neighborhood, with no extra variables.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceThicken

open JointSliceClosed JointSlicePenalty JointSliceRefuge Set Filter Topology MvPolynomial
set_option autoImplicit false
noncomputable section

variable {σ ι : Type*} {K : Set (σ → ℝ)} {p : ι → MvPolynomial σ ℝ}

variable [Fintype σ] [Fintype ι] {D : ℕ} {ε : ℝ}

/-- Obtain a compact local polynomial superlevel between the original
and shifted feasible sets. Its boundary has few exceptional times. -/
theorem surround (cp : IsCompact K) (inside : feasible K (shift p ε) ⊆ interior K)
    (he : 0 < ε) (deg : ∑ j, (p j).totalDegree ≤ D) (i : σ) :
    ∃ (A : Set (σ → ℝ)) (B : Finset ℝ), B.card ≤ (2*D+2)^Fintype.card σ ∧
      IsCompact A ∧ feasible K p ⊆ A ∧ A ⊆ feasible K (shift p ε) ∧
      ∀ x ∈ A, x i ∉ B → Rise i A x := by
  let q := shift p ε
  let P := ∏ j, q j
  have dP : P.totalDegree ≤ D := by
    refine (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum ?_).trans deg)
    intro j _
    exact (totalDegree_add ..).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)])
  have pos (x) (hx : x ∈ feasible K p) (j) : 0 < eval x (q j) := by
    simp only [q,shift,map_add,eval_C]
    exact add_pos_of_nonneg_of_pos (hx.2 j) he
  let g := penalty σ D
  have all : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ feasible K p, δ * eval x g < eval x P := by
    apply (compact cp p).eventually_forall_of_forall_eventually
    intro x hx
    have ph : 0 < eval x P := by
      rw [show P = ∏ j, q j from rfl,map_prod]
      exact Finset.prod_pos fun j _ => pos x hx j
    exact (continuous_fst.mul (g.continuous_eval.comp continuous_snd)).continuousAt.eventually_lt
      (P.continuous_eval.comp continuous_snd).continuousAt (by simpa)
  obtain ⟨δ,hd,sub⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (all.filter_mono nhdsWithin_le_nhds)).exists
  let R := cut P D δ
  let U := interior K ∩ {x | ∀ j, 0 < eval x (q j)}
  have op : IsOpen U := by
    apply isOpen_interior.inter
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (q j).continuous_eval
  let A := feasible K q ∩ {x | 0 ≤ eval x R}
  have eq : A = localSet U R := by
    ext x
    constructor
    · intro h
      have strict := JointSlicePenalty.inside hd h.2
      change 0 < eval x (∏ j, q j) at strict
      rw [map_prod] at strict
      exact ⟨⟨inside h.1,fun j => lt_of_le_of_ne (h.1.2 j) fun e =>
        strict.ne' (Finset.prod_eq_zero (Finset.mem_univ j) e.symm)⟩,h.2⟩
    exact fun h => ⟨⟨interior_subset h.1.1,fun j => (h.1.2 j).le⟩,h.2⟩
  obtain ⟨B,bd,reg⟩ := events dP hd i
  refine ⟨A,B,bd,(compact cp q).inter_right (isClosed_le continuous_const R.continuous_eval),
    fun x hx => ⟨⟨hx.1,fun j => (pos x hx j).le⟩,?_⟩,inter_subset_left,?_⟩
  · change 0 ≤ eval x (cut P D δ)
    rw [cut,map_sub,map_mul,eval_C,sub_nonneg]
    exact (sub x hx).le
  rw [eq]
  exact fun x hx nt => enter op hx (reg x nt)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceThicken
