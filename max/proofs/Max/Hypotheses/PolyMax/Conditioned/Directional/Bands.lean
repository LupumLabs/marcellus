import Max.Hypotheses.PolyMax.Conditioned.Directional.Geometry

/-! # Two transition bands per chart

Outside the main block, the clearance is comparable to one of two
fixed intersite distances. A finite cover by annuli with displaced
centers gives blocks with no inner sites. This also avoids evaluating
a cleared radial polynomial at its exceptional center.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Packing.Charts Finset Metric

set_option autoImplicit false
noncomputable section

variable {n a k L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {c : Chart Space} {r D : ℝ}

/-- The two radii concern actual sites, so a chart cutoff lying inside
a long empty interval does not by itself trigger a transition band. -/
private theorem scales (p : Fin n → Space) (c : Chart Space) :
    ∃ D : ℝ,
      (∀ i ∈ c.near p, dist c.center (p i) ≤ D) ∧ D ≤ c.radius ∨
      (∀ i ∈ c.near p, dist c.center (p i) ≤ D) ∧ D ≤ 0 := by
  by_cases h : (c.near p).Nonempty
  · obtain ⟨i,hi,hi'⟩ := (c.near p).exists_max_image (fun i => dist c.center (p i)) h
    exact ⟨_,Or.inl ⟨hi',(mem_filter.mp hi).2⟩⟩
  exact ⟨0,Or.inr ⟨fun i hi => (h ⟨i,hi⟩).elim,le_rfl⟩⟩

private def Band (D r : ℝ) : Prop := r ≤ 2^18*D ∧ D ≤ 2^18*r

private theorem bands [DecidableEq Space] (p : Fin n → Space) (c : Chart Space) :
    ∃ D E : ℝ, ∀ x r, Fits (univ.image p) c x r →
      ¬ (core p c).Gap p (dist x c.center) 14 → Band D r ∨ Band E r := by
  classical
  obtain ⟨D,A⟩ := scales p c
  let far := (c.near p)ᶜ
  have outer : ∃ E : ℝ, (∀ i ∈ far, E ≤ dist c.center (p i)) ∧
      (far.Nonempty → ∃ i ∈ far, dist c.center (p i) = E) := by
    by_cases ne : far.Nonempty
    · obtain ⟨i,hi,le⟩ := far.exists_min_image (fun i => dist c.center (p i)) ne
      exact ⟨_,le,fun _ => ⟨i,hi,rfl⟩⟩
    exact ⟨0,fun _ _ => dist_nonneg,fun e => (ne e).elim⟩
  obtain ⟨E,low,hit⟩ := outer
  refine ⟨D,E,fun x r fit bad => ?_⟩
  have hr := fit.positive
  have ne := fit.minimal _ fit.center
  have close := fit.close
  have le : D ≤ c.radius := A.elim (fun h => h.2) (fun h => h.2.trans fit.nonneg)
  have up := le.trans fit.upper
  by_cases small : Band D r
  · exact Or.inl small
  right
  by_contra other
  apply bad
  refine ⟨hr.trans_le ne,fun i hi => ?_,fun i hi => ?_⟩
  · have a : dist c.center (p i) ≤ D := A.elim (fun a => a.1 i hi) (fun a => a.1 i hi)
    have t : 2^18 * D < r := lt_of_not_ge fun h => small ⟨h,by norm_num; linarith⟩
    change dist c.center (p i) ≤ _
    norm_num at t ⊢
    linarith
  · have hf : i ∈ far := mem_compl.mpr hi
    obtain ⟨j,hj,rfl⟩ := hit ⟨i,hf⟩
    have hn := mem_compl.mp hj
    have lt : c.radius < dist c.center (p j) := lt_of_not_ge fun h =>
      hn (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hfar := fit.far (p j) (mem_image_of_mem p (mem_univ j)) lt
    have t : 2^18 * r < dist c.center (p j) :=
      lt_of_not_ge fun h => other ⟨by norm_num; linarith,h⟩
    change 4 * ((2:ℝ)^14 * dist x c.center) ≤ dist c.center (p i)
    norm_num at t ⊢
    linarith [low i hf]

private def Net (S : Finset Space) : Prop :=
  ∀ x a : Space, ∀ D : ℝ, 0 < D → dist x a ≤ 2^19*D →
    ∃ z ∈ S, D/2^41 ≤ dist x (D • z + a) ∧ dist x (D • z + a) ≤ D/2^39

private theorem net : ∃ S : Finset Space, Net S := by
  let A (z : Space) := {x : Space | dist x z ∈ Set.Ioo (1/2^41) (1/2^39)}
  have op (z) : IsOpen (A z) := isOpen_Ioo.preimage (continuous_id.dist continuous_const)
  have sub : closedBall (0 : Space) (2^19) ⊆ ⋃ z, A z := by
    intro x _
    obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x := x) (r := 1/2^40) |>.mpr (by positivity)
    apply Set.mem_iUnion.mpr
    refine ⟨z,show dist x z ∈ Set.Ioo _ _ from ?_⟩
    rw [dist_comm,mem_sphere.mp hz]
    norm_num
  obtain ⟨S,cover⟩ := (isCompact_closedBall _ _).elim_finite_subcover A op sub
  refine ⟨S,fun x a D pos le => ?_⟩
  have mem : D⁻¹ • (x-a) ∈ closedBall (0 : Space) (2^19) := by
    rw [mem_closedBall, dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
      ← dist_eq_norm, inv_mul_eq_div]
    exact (div_le_iff₀ pos).mpr le
  obtain ⟨z,hz,small⟩ := Set.mem_iUnion₂.mp (cover mem)
  have h := dist_smul₀ D (D⁻¹ • (x-a)) z
  rw [smul_inv_smul₀ pos.ne', Real.norm_eq_abs, abs_of_pos pos] at h
  refine ⟨z,hz,?_⟩
  rw [← dist_sub_right x _ a,add_sub_cancel_right,h]
  exact ⟨by simpa only [mul_one_div] using (mul_le_mul_of_nonneg_left small.1.le pos.le),
    by simpa only [mul_one_div] using (mul_le_mul_of_nonneg_left small.2.le pos.le)⟩

private def localBlock (n : ℕ) (a : Space) (D : ℝ) (z : Space) : Block n :=
  ⟨D • z + a,∅⟩

private theorem local_cover [DecidableEq Space] {S : Finset Space} (N : Net S)
    (fit : Fits (univ.image p) c x r) (band : Band D r)
    (test : Test p q x r a k) (small : cost n a k ≤ 21*L) :
    ∃ z ∈ S, (localBlock n c.center D z).Covers p q (22*L+cost n 60 60) x := by
  have hr := fit.positive
  obtain ⟨a,b⟩ := band
  norm_num at a b
  obtain ⟨z,hz,lo,hi⟩ := N x c.center D (by linarith) (by norm_num; linarith [fit.close])
  let t := dist x (D • z + c.center)
  change D/2^41 ≤ t at lo
  change t ≤ D/2^39 at hi
  norm_num at lo hi
  have pos : 0 < t := by linarith
  have minimum (i) : r ≤ dist x (p i) := fit.minimal _ (mem_image_of_mem p (mem_univ i))
  have clear (i) : t/2 ≤ dist x (p i) := by linarith [minimum i]
  have cert := test.adjust (L := 60) pos clear (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨z,hz,t,_,_,0,cert,⟨pos,by simp [localBlock],?_⟩,rfl,by rw [cost_add]; omega⟩
  intro i _
  change 4 * ((2:ℝ)^14 * t) ≤ dist (D • z + c.center) (p i)
  have tri : dist x (p i) ≤ t + dist (D • z + c.center) (p i) := dist_triangle _ _ _
  norm_num
  linarith [minimum i]

/-- A bounded number of blocks for any fitted chart. -/
theorem cover : ∃ M : ℕ, ∀ {n : ℕ} [DecidableEq Space] (p : Fin n → Space)
    (c : Chart Space), ∃ S : Finset (Block n), S.card ≤ M ∧
    ∀ {L : ℕ} {q : Fin n → ℝ} {x : Space} {r : ℝ}, Fits (univ.image p) c x r →
      Eligible p q L x → ∃ s ∈ S, s.Covers p q (22*L+cost n 60 60) x := by
  classical
  obtain ⟨T,ht⟩ := net
  refine ⟨1+2*T.card,fun {n} _ p c => ?_⟩
  obtain ⟨D,E,cases⟩ := bands p c
  let A := T.image (localBlock n c.center D)
  let B := T.image (localBlock n c.center E)
  refine ⟨insert (core p c) (A ∪ B),?_,fun fit ok => ?_⟩
  · have le := card_insert_le (core p c) (A ∪ B)
    have ha : A.card ≤ T.card := card_image_le
    have hb : B.card ≤ T.card := card_image_le
    have := card_union_le A B
    omega
  rcases alternative fit ok with good|⟨⟨a,k,hk,test⟩,bad⟩
  · exact ⟨_,mem_insert_self ..,good⟩
  rcases cases _ _ fit bad with gap|gap
  · obtain ⟨z,hz,g⟩ := local_cover ht fit gap test hk
    exact ⟨_,mem_insert_of_mem (mem_union_left B (mem_image_of_mem _ hz)),g⟩
  obtain ⟨z,hz,g⟩ := local_cover ht fit gap test hk
  exact ⟨_,mem_insert_of_mem (mem_union_right A (mem_image_of_mem _ hz)),g⟩

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
