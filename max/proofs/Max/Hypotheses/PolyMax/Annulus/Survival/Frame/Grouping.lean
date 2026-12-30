import Max.Hypotheses.PolyMax.Annulus.Survival.Frame.Packing

/-! # Grouping nearby evaluations

Keep taking disjoint groups of k close points as long as possible. A maximal
separated subset of the remaining points covers them by balls with fewer
than k labels each. We will apply this in the dual of the space of rows.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Frame

open Finset Module

set_option autoImplicit false
noncomputable section

variable {I E : Type} {k : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {r : ℝ} {x : I → E}

private lemma leftover (dim : finrank ℂ E ≤ 5) (pos : 0 < r) (bd : ∀ i, ‖x i‖ ≤ 1)
    (J : Finset I)
    (stop : ¬∃ e : Fin k ↪ I, (∀ i, e i ∈ J) ∧
      ∀ i j, dist (x (e i)) (x (e j)) ≤ 4 * r) :
    (J.card : ℝ) ≤ k * (((r+1)/r)^10) := by
  classical
  let spaced (s : Finset I) := ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r+r ≤ dist (x i) (x j)
  have start : ∅ ∈ J.powerset.filter spaced := by simp [spaced]
  obtain ⟨A, mem, maxA⟩ := (J.powerset.filter spaced).exists_max_image card ⟨_, start⟩
  obtain ⟨inside, ha⟩ := mem_filter.mp mem
  have sub := mem_powerset.mp inside
  have small : (A.card : ℝ) ≤ ((r+1)/r)^10 := by
    rw [← Fintype.card_coe A]
    exact packing dim (fun i : A => x i.val) pos zero_le_one (fun i => bd i.val)
      (fun i j ne => ha _ i.property _ j.property (fun e => ne (Subtype.ext e)))
  let near (i : I) := J.filter fun j => dist (x i) (x j) < r+r
  have cover : J ⊆ A.biUnion near := by
    intro i hi
    by_contra no
    have far (j) (hj : j ∈ A) : r+r ≤ dist (x j) (x i) :=
      le_of_not_gt fun h => no (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hi,h⟩⟩)
    have outside : i ∉ A := by
      intro h
      have bad := far i h
      rw [dist_self] at bad
      linarith
    have add : insert i A ∈ J.powerset.filter spaced := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hi sub, ?_⟩
      intro a ma b mb ne
      rcases mem_insert.mp ma with rfl | pa <;> rcases mem_insert.mp mb with rfl | pb
      · exact (ne rfl).elim
      · rw [dist_comm]; exact far _ pb
      · exact far _ pa
      · exact ha _ pa _ pb ne
    have absurd := maxA _ add
    rw [card_insert_of_notMem outside] at absurd
    omega
  have few (i : I) : (near i).card ≤ k := by
    by_contra! hi
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin k) (β := ↥(near i)) (by simpa using hi.le)
    refine stop ⟨e.trans (Function.Embedding.subtype _),
      fun j => (mem_filter.mp (e j).property).1, ?_⟩
    intro j l
    apply le_trans (dist_triangle_left _ _ (x i))
    change dist (x i) (x (e j).val) + dist (x i) (x (e l).val) ≤ _
    linarith [(mem_filter.mp (e j).property).2, (mem_filter.mp (e l).property).2]
  have bound : J.card ≤ A.card * k := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ i ∈ A, (near i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A, k := sum_le_sum fun i _ => few i
    _ = _ := by simp
  rw [mul_comm]
  exact (show (J.card : ℝ) ≤ A.card * (k:ℝ) from by exact_mod_cast bound).trans
    (mul_le_mul_of_nonneg_right small (by positivity))

private theorem divide (dim : finrank ℂ E ≤ 5) (pos : 0 < r) (bd : ∀ i, ‖x i‖ ≤ 1)
    (hk : 0 < k) (J : Finset I) :
    ∃ m : ℕ, ∃ G : Fin m × Fin k ↪ I, (∀ ij, G ij ∈ J) ∧
      (J.card : ℝ) ≤ k * (m + ((r+1)/r)^10) ∧
      ∀ i j l, dist (x (G (i,j))) (x (G (i,l))) ≤ 4 * r := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases can : ∃ e : Fin k ↪ I, (∀ i, e i ∈ J) ∧
        ∀ i j, dist (x (e i)) (x (e j)) ≤ 4 * r
    · obtain ⟨e, me, he⟩ := can
      let S := univ.image e
      have sub : S ⊆ J := image_subset_iff.mpr fun i _ => me i
      have ne : S.Nonempty := ⟨e ⟨0,hk⟩, mem_image_of_mem _ (mem_univ _)⟩
      obtain ⟨m, G, mg, large, close⟩ := ih _ (sdiff_ssubset sub ne)
      have different (j : Fin k) (y) : G y ≠ e j := by
        intro eq
        exact (mem_sdiff.mp (mg y)).2 (eq.symm ▸ mem_image_of_mem _ (mem_univ _))
      let g (y : Fin (m+1) × Fin k) := Fin.cases (motive := fun _ => I) (e y.2) (fun i => G (i,y.2)) y.1
      have inject : Function.Injective g := by
        rintro ⟨i,j⟩ ⟨l,h⟩
        induction i using Fin.cases <;> induction l using Fin.cases <;> simp only
          [g, Fin.cases_zero, Fin.cases_succ]
        · exact fun h => congrArg (Prod.mk 0) (e.injective h)
        · exact fun h => (different _ _ h.symm).elim
        · exact fun h => (different _ _ h).elim
        · exact fun h => congrArg (fun p : Fin m × Fin k => (p.1.succ, p.2)) (G.injective h)
      refine ⟨m+1, ⟨g,inject⟩, ?_, ?_, ?_⟩
      · rintro ⟨i,j⟩
        induction i using Fin.cases with
        | zero => exact me j
        | succ i => exact (mem_sdiff.mp (mg (i,j))).1
      · have count := card_sdiff_add_card_eq_card sub
        rw [show S.card = k by simp [S, card_image_of_injective _ e.injective]] at count
        rw [← count]
        push_cast
        linarith
      · intro i j l
        induction i using Fin.cases with
        | zero => exact he j l
        | succ i => exact close i j l
    · refine ⟨0, ⟨fun p => Fin.elim0 p.1, fun p => Fin.elim0 p.1⟩,
        fun p => Fin.elim0 p.1, ?_, fun i => Fin.elim0 i⟩
      simpa using leftover dim pos bd J can

/-- Group labels uniformly for every linear test with bounded maximum on
those labels. The number omitted is at most k times the packing bound. -/
theorem close_groups [Fintype I] (v : I → Fin 5 → ℂ) (hk : 0 < k) {X : ℝ} (big : 5 ≤ X) :
    ∃ m : ℕ, ∃ G : Fin m × Fin k ↪ I,
      (Fintype.card I : ℝ) ≤ k * (m + X^110) ∧
      ∀ (a : Fin 5 → ℂ) (N : ℝ), 0 < N → (∀ i, ‖rows v a i‖ ≤ N) →
        ∀ i j l, X^10 * ‖rows v a (G (i,j)) - rows v a (G (i,l))‖ ≤ N := by
  let E := (rows v).range
  let ev (i : I) : E →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp E.subtypeL
  have dim : finrank ℂ (E →L[ℂ] ℂ) ≤ 5 := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := ℂ)).finrank_eq,
      Module.finrank_linearMap_self]
    exact rows_rank v
  have unit (i : I) : ‖ev i‖ ≤ 1 := by
    refine (ev i).opNorm_le_bound zero_le_one ?_
    intro a
    rw [one_mul]
    exact norm_le_pi_norm a.val i
  let r := 1 / (4 * X^10)
  have Xp : 0 < X := by linarith
  have pos : 0 < r := by unfold r; positivity
  obtain ⟨m, G, _, bound, close⟩ := divide (x := ev) dim pos unit hk univ
  refine ⟨m,G,?_,?_⟩
  · rw [card_univ] at bound
    have ratio : (r+1)/r ≤ X^11 := calc
      _ = 1 + 4 * X^10 := by unfold r; field_simp
      _ ≤ X^11 := by
        rw [show X^11 = X^10 * X by ring]
        nlinarith [one_le_pow₀ (show 1 ≤ X by linarith) (n := 10)]
    have tail := pow_le_pow_left₀ (show 0 ≤ (r+1)/r by positivity) ratio 10
    rw [← pow_mul] at tail
    exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl tail) (by positivity))
  · intro a N hN bound i j l
    let f : E := ⟨rows v a, a, rfl⟩
    have norm : ‖f‖ ≤ N := (pi_norm_le_iff_of_nonneg hN.le).mpr bound
    have h := close i j l
    rw [dist_eq_norm] at h
    have b := ((ev (G (i,j)) - ev (G (i,l))).le_opNorm f).trans
      (mul_le_mul h norm (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left b (show 0 ≤ X^10 by positivity)).trans_eq ?_
    unfold r
    field_simp

end

end Max.Hypotheses.PolyMax.Annulus.Survival.Frame
