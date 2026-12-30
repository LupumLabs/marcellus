import Max.Hypotheses.PolyMax.Lift

/-! # A bounded number of distance partitions

If the distance functions have more than K restrictions to the current
set, choose K+1 of them. At each point two have to agree. Each such
bisector is proper on the affine hull, so at most three cuts suffice.
-/

namespace Max.Hypotheses.PolyMax

open Max.Hypotheses.Electrostatics
open Finset Submodule Module Topology Filter

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {K B : ℕ}

private def lift (x : Space) : ℝ × Space := (1,x)
private def hull (S : Finset Space) := span ℝ (lift '' (S : Set Space))

private def row (p : Space) : ℝ × Space →ₗ[ℝ] ℝ :=
  ‖p‖^2 • LinearMap.fst ℝ ℝ Space -
    (2:ℝ) • (innerSL ℝ p).toLinearMap.comp (LinearMap.snd ℝ ℝ Space)

private theorem bisector (a b x : Space) :
    lift x ∈ LinearMap.ker (row a - row b) ↔ dist x a = dist x b := by
  rw [LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, row, lift, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.comp_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_eq_mul, mul_one]
  rw [← sq_eq_sq₀ (dist_nonneg (x := x) (y := a)) (dist_nonneg (x := x) (y := b)),
    dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_comm x a, real_inner_comm x b]
  constructor <;> intro h <;> linarith

private theorem rank_drop {a b : Space} {S T : Finset Space} (sub : T ⊆ S)
    (eq : ∀ x ∈ T, dist x a = dist x b)
    (ne : (fun x : S => dist x.val a) ≠ (fun x : S => dist x.val b)) :
    finrank ℝ (hull T) < finrank ℝ (hull S) := by
  have le : hull T ≤ LinearMap.ker (row a - row b) := by
    apply span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact (bisector ..).mpr (eq x hx)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (span_mono (Set.image_mono sub)) fun h => ne ?_
  funext x
  exact (bisector ..).mp ((h.trans le) (subset_span ⟨x.val, x.property, rfl⟩))

private theorem positive_rank {S : Finset Space} (ne : S.Nonempty) : 0 < finrank ℝ (hull S) := by
  obtain ⟨x,hx⟩ := ne
  apply Nat.pos_of_ne_zero
  intro zero
  have mem : lift x ∈ hull S := subset_span ⟨x,hx,rfl⟩
  rw [Submodule.finrank_eq_zero.mp zero, Submodule.mem_bot] at mem
  exact one_ne_zero (congrArg Prod.fst mem : (1:ℝ) = 0)

/-- A common labeling can be charged once at a leaf. Its labels can
vary between leaves. Only the per-point distance count is an input. -/
theorem bisector_bound (S : Finset Space)
    (few : ∀ x ∈ S, (univ.image (fun i => dist x (p i))).card ≤ K)
    (leaf : ∀ T : Finset Space, T ⊆ S → ∀ l : ι → Fin K,
      (∀ i j, l i = l j → ∀ x ∈ T, dist x (p i) = dist x (p j)) → T.card ≤ B) :
    S.card ≤ (K+1)^6 * B := by
  classical
  suffices bound : ∀ d : ℕ, ∀ T : Finset Space, T ⊆ S →
      finrank ℝ (hull T) ≤ d+1 → T.card ≤ (K+1)^(2*d) * B by
    refine bound 3 S (Subset.refl _) ?_
    exact (Submodule.finrank_le (hull S)).trans (by simp [Space, Module.finrank_prod])
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro T sub dim
    let profiles (i : ι) (x : T) := dist x.val (p i)
    let R := Set.range profiles
    letI : Fintype R := Set.fintypeRange profiles
    by_cases small : Fintype.card R ≤ K
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card R ≤ Fintype.card (Fin K) by rwa [Fintype.card_fin])
      refine (leaf T sub (fun i => e (Set.rangeFactorization profiles i)) ?_).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
      intro i j eq x hx
      exact congrFun (congrArg Subtype.val (e.injective eq) : profiles i = profiles j) ⟨x,hx⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (K+1)) ≤ Fintype.card R by rw [Fintype.card_fin]; omega)
    choose idx hidx using fun i => (e i).property
    let part (u : Fin (K+1) × Fin (K+1)) :=
      T.filter fun x => u.1 ≠ u.2 ∧ dist x (p (idx u.1)) = dist x (p (idx u.2))
    have covers : T ⊆ univ.biUnion part := by
      intro x hx
      let f (i : Fin (K+1)) := dist x (p (idx i))
      have bad : ¬ Function.Injective f := by
        intro hinj
        have le : (univ.image f).card ≤ K :=
          (card_le_card (show univ.image f ⊆ univ.image (fun i => dist x (p i)) by
            intro y hy
            obtain ⟨i, _, rfl⟩ := mem_image.mp hy
            exact mem_image_of_mem _ (mem_univ (idx i)))).trans (few x (sub hx))
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at le
        omega
      unfold Function.Injective at bad
      push Not at bad
      obtain ⟨i,j,hij,ne⟩ := bad
      exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hx,ne,hij⟩⟩
    have child (u) (ne : (part u).Nonempty) : finrank ℝ (hull (part u)) ≤ d := by
      have diff := (mem_filter.mp ne.choose_spec).2.1
      have neq : profiles (idx u.1) ≠ profiles (idx u.2) := by
        rw [hidx, hidx]
        exact fun h => diff (e.injective (Subtype.ext h))
      exact Nat.le_of_lt_succ ((rank_drop (filter_subset _ T)
        (fun _ hx => (mem_filter.mp hx).2.2) neq).trans_le dim)
    rcases T.eq_empty_or_nonempty with empty | nonempty
    · simp [empty]
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp (covers hx)
    have hd : 0 < d := (positive_rank ⟨x,hu⟩).trans_le (child u ⟨x,hu⟩)
    have each (v) : (part v).card ≤ (K+1)^(2*(d-1))*B := by
      rcases (part v).eq_empty_or_nonempty with empty | ne
      · simp [empty]
      exact ih (d-1) (by omega) _ ((filter_subset _ _).trans sub)
        ((child v ne).trans (by omega))
    refine ((card_le_card covers).trans card_biUnion_le).trans
      ((sum_le_sum (fun v _ => each v)).trans ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, ← sq, ← pow_add, show 2 + 2*(d-1) = 2*d by omega]

/-- The partition into shells is allowed to change from root to root. -/
theorem distance_count {q : ι → ℝ} (S : Finset Space)
    (root : ∀ x ∈ S, Equilibrium p q x)
    (iso : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Equilibrium p q y → y = x)
    (few : ∀ x ∈ S, (univ.image (fun i => dist x (p i))).card ≤ K) :
    S.card ≤ (K+1)^6 * 8^(3+K) := by
  refine bisector_bound S few fun T sub l equal => ?_
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    labeled_equilibrium_bound (p := p) (q := q) (x := fun t : T => t.val)
      l (fun i j eq t => equal i j eq t.val t.property) Subtype.val_injective
      (fun t => root t.val (sub t.property)) (fun t => iso t.val (sub t.property))

end
end Max.Hypotheses.PolyMax
