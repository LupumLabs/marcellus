import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLocate

/-! # Dyadic classes of the largest unsigned source contribution

The k-th class tests the maximum of n times gap times each
inverse-cube weight in (w/4,w], where w = 4^L t / 4^k.
Each class uses the same 2n² spatial shells, one possible shell
per ordered pair of source labels and choice of scale.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayers

open Resolution.SplitScale RayGrid RayLocate Set Finset

set_option autoImplicit false
noncomputable section

variable {n k L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {t : ℝ} {S : Set Space}

def weight (t : ℝ) (L k : ℕ) := (4:ℝ)^L * t / 4^k

def band (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (t : ℝ) (L k : ℕ) :=
  S ∩ {x | (∀ i, (n:ℝ) * term p q x i ≤ weight t L k) ∧
    ∃ j, weight t L k / 4 < (n:ℝ) * term p q x j}

theorem gap_cont (p : Fin n → Space) : Continuous (gap p) := by
  have h := Continuous.finset_inf' (f := fun i x => dist x (p i)) univ_nonempty
    (fun _ _ => continuous_id.dist continuous_const)
  convert h using 1
  funext x
  rw [Finset.inf'_apply]
  rfl

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (ms : MeasurableSet S)
    (t : ℝ) (L k : ℕ) : MeasurableSet (band p q S t L k) := by
  have h (i) : Measurable (fun x => (n:ℝ) * term p q x i) := by
    have hg := (gap_cont p).measurable
    unfold term
    fun_prop
  apply ms.inter
  rw [show {x | (∀ i, (n:ℝ) * term p q x i ≤ weight t L k) ∧
      ∃ j, weight t L k / 4 < (n:ℝ) * term p q x j} =
    (⋂ i, {x | (n:ℝ) * term p q x i ≤ weight t L k}) ∩
      ⋃ j, {x | weight t L k / 4 < (n:ℝ) * term p q x j} by ext; simp]
  exact (MeasurableSet.iInter fun i => measurableSet_le (h i) measurable_const).inter
    (MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (h j))

theorem controlled (h : x ∈ band p q S t L k) :
    gap p x * Conditioned.slope p q x ≤ weight t L k := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ hn
  rw [Conditioned.slope,mul_sum,mul_sum]
  apply (sum_le_sum fun i (_ : i ∈ Finset.univ) => h.2.1 i).trans_eq
  simp

theorem covered (off : ∀ i, x ≠ p i) (live : ∀ i, q i ≠ 0)
    (tp : 0 < t) (h : x ∈ band p q S t L k) :
    ∃ z : Pair n, Shell p (anchor p z) (radius p q (weight t L k/n) z) x := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨j,lo⟩ := h.2.2
  exact locate off (live j) (by unfold weight; positivity)
    (by rw [div_right_comm,div_le_iff₀ hn,mul_comm]; exact lo.le)
    (by rw [le_div_iff₀ hn,mul_comm]; exact h.2.1 j)

theorem assign (off : ∀ i, x ≠ p i) (live : ∀ i, q i ≠ 0)
    (mem : x ∈ S) (h : ∀ i, (n:ℝ) * term p q x i ≤ 4^L * t) :
    ∃ k, x ∈ band p q S t L k := by
  obtain ⟨j,_,hi⟩ := exists_max_image univ (fun i => (n:ℝ) * term p q x i) univ_nonempty
  have pos : 0 < (n:ℝ) * term p q x j := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    exact mul_pos hn (mul_pos (gap_pos off)
      (div_pos (abs_pos.mpr (live j)) (pow_pos (dist_pos.mpr (off j)) 3)))
  obtain ⟨k,lo,up⟩ := exists_nat_pow_near ((one_le_div pos).mpr (h j))
    (by norm_num : (1:ℝ) < 4)
  rw [le_div_iff₀ pos,mul_comm] at lo
  rw [div_lt_iff₀ pos,pow_succ] at up
  refine ⟨k,mem,fun i => (hi i (mem_univ _)).trans ((le_div_iff₀ (by positivity)).mpr lo),
    j,?_⟩
  rw [weight,div_lt_iff₀ (by norm_num : (0:ℝ) < 4),div_lt_iff₀ (by positivity)]
  linarith only [up]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLayers
