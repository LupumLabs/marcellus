import Max.Hypotheses.PolyMax.Challenge.Record.Adaptive.Gain

/-! # Open scale-free tests for the split branches -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Conditioned Filter Topology

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ ε : ℝ} {D : Type*} {l : Filter D}
    {a : D → Fin n → Space} {r : D → Fin n → ℝ} {y : D → Space}

/-- Open witnesses that every center has adaptive threshold above δ.
Two site labels may coincide, so the witness for each center is explicit. -/
def GapFloor (p : Fin n → Space) (x : Space) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ j, ∃ i, p j ≠ p i ∧
    δ < (min (dist (p j) (p i) / dist x (p j)) (dist x (p j) / dist (p j) (p i)) / 2)^L

theorem gapFloor_small (off : ∀ k, x ≠ p k) (other : ∀ j, ∃ i, p j ≠ p i) (L : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), GapFloor p x L δ := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨i,ne⟩ := other j
  have h := dist_pos.mpr ne
  have t := dist_pos.mpr (off j)
  have pos : 0 < (min (dist (p j) (p i) / dist x (p j))
      (dist x (p j) / dist (p j) (p i)) / 2)^L := by positivity
  exact ((gt_mem_nhds pos : ∀ᶠ δ in 𝓝 (0:ℝ), _).filter_mono nhdsWithin_le_nhds).mono fun _ hδ =>
    ⟨i,ne,hδ⟩

theorem GapFloor.stable (h : GapFloor p x L δ) (off : ∀ k, x ≠ p k)
    (ha : Tendsto a l (𝓝 p)) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ t in l, GapFloor (a t) (y t) L δ := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨i,ne,large⟩ := h j
  have d := (tendsto_pi_nhds.mp ha j).dist (tendsto_pi_nhds.mp ha i)
  have t := hy.dist (tendsto_pi_nhds.mp ha j)
  have g := (d.div t (dist_ne_zero.mpr (off j))).min (t.div d (dist_ne_zero.mpr ne))
  filter_upwards [d.eventually (lt_mem_nhds (dist_pos.mpr ne)),
    ((g.div_const 2).pow L).eventually (lt_mem_nhds large)] with u nz high
  exact ⟨i,dist_pos.mp nz,high⟩

theorem GapFloor.smul (h : GapFloor p x L δ) {s : ℝ} (hs : 0 < s) :
    GapFloor (s • p) (s • x) L δ := by
  intro j
  obtain ⟨i,ne,large⟩ := h j
  refine ⟨i,(smul_right_injective Space hs.ne').ne ne,?_⟩
  simpa only [Pi.smul_apply,dist_smul₀,Real.norm_of_nonneg hs.le,
    mul_div_mul_left _ _ hs.ne'] using large

theorem Ahead.stable (h : Ahead p q x i j) (off : ∀ k, x ≠ p k)
    (ha : Tendsto a l (𝓝 p)) (hr : Tendsto r l (𝓝 q)) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ t in l, Ahead (a t) (r t) (y t) i j := by
  obtain ⟨pos,neg,c,b,hb,sep,gain⟩ := h
  have A := tendsto_pi_nhds.mp ha
  have B := tendsto_pi_nhds.mp hr
  have hm (k) : Tendsto (fun t => mass (a t) (r t) (y t) k) l (𝓝 (mass p q x k)) :=
    (B k).abs.div ((hy.sub (A k)).norm.pow 3)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off k))))
  have rem : Tendsto (fun t => remMass (a t) (r t) (y t) i j) l (𝓝 (remMass p q x i j)) :=
    tendsto_finsetSum _ fun k _ => hm k
  have near : ∀ᶠ t in l, ∀ k, dist (a t c) (a t k) < b * dist (y t) (a t c) ∨
      dist (y t) (a t c) < b * dist (a t c) (a t k) := by
    refine eventually_all.mpr fun k => ?_
    have d := (A c).dist (A k)
    have e := hy.dist (A c)
    rcases sep k with lo|hi
    · exact (d.eventually_lt (e.const_mul b) lo).mono fun _ v => Or.inl v
    · exact (e.eventually_lt (d.const_mul b) hi).mono fun _ v => Or.inr v
  have bound := ((((hm i).add (hm j)).add rem).const_mul b).add (rem.const_mul 4)
  filter_upwards [(B i).eventually (lt_mem_nhds pos),(B j).eventually (gt_mem_nhds neg),near,
    bound.eventually_lt (((hm i).sub (hm j)).abs.const_mul 2) gain] with t pos' neg' sep' gain'
  exact ⟨pos',neg',c,b,hb,sep',gain'⟩

theorem Ahead.smul (h : Ahead p q x i j) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Ahead (s • p) (t • q) (s • x) i j := by
  obtain ⟨pos,neg,l,b,hb,sep,gain⟩ := h
  refine ⟨mul_pos ht pos,mul_neg_of_pos_of_neg ht neg,l,b,hb,fun k => ?_,?_⟩
  · simp only [Pi.smul_apply,dist_smul₀,Real.norm_of_nonneg hs.le]
    rcases sep k with lo|hi
    · exact Or.inl (by rw [mul_left_comm b]; exact mul_lt_mul_of_pos_left lo hs)
    · exact Or.inr (by rw [mul_left_comm b]; exact mul_lt_mul_of_pos_left hi hs)
  have m : 0 < t / s^3 := by positivity
  have rem : remMass (s • p) (t • q) (s • x) i j = t/s^3 * remMass p q x i j := by
    simp only [remMass,mass_smul hs ht,Finset.mul_sum]
  rw [rem,mass_smul hs ht,mass_smul hs ht,← mul_sub,abs_mul,abs_of_pos m]
  linarith only [mul_lt_mul_of_pos_left gain m]

private theorem Link.mono (h : Link ε p q x i j) (le : ε ≤ δ) : Link δ p q x i j := by
  have m : 0 ≤ mass p q x i := by unfold mass; positivity
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left le _)
    (by unfold mass; positivity)) h.close,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left le _) (norm_nonneg _)) h.aligned,
    fun k ki kj => (h.small k ki kj).trans_le (mul_le_mul_of_nonneg_right le m),
    h.weak.trans_le (mul_le_mul_of_nonneg_right le m)⟩

theorem Pair.mono (h : Pair ε p q x i j) (le : ε ≤ δ) : Pair δ p q x i j :=
  ⟨h.opposite,h.left.mono le,h.right.mono le⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
