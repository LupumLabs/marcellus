import Max.Hypotheses.Electrostatics.KelvinPairLaw

/-! # Charge law for four augmented pairs

At two physical samples with distinct projective weights, the distance
scales are constant on pairs. A relation supported on two pairs with
different scales separates their contributions to the two gradient tests.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open SevenSystem Module

set_option autoImplicit false

section Pairs

variable {κ : Type*} [Fintype κ] {U : Submodule ℝ (κ → ℝ)} {σ : κ → κ}

private theorem two_zeros (dim : finrank ℝ U = 3) (i j : κ) :
    ∃ w ∈ U, w ≠ 0 ∧ w i = 0 ∧ w j = 0 := by
  let f : U →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w => (w.val i, w.val j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [finrank_prod, dim])
  obtain ⟨w, hw, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have eq := LinearMap.mem_ker.mp hw
  exact ⟨w.val, w.property, fun e => nz (Subtype.ext e), congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem involution (dim : finrank ℝ U = 3)
    (small : ∀ w ∈ U, w ≠ 0 → (Finset.univ.filter fun i => w i = 0).card ≤ 4)
    (ne : ∀ i, σ i ≠ i) (pair : ∀ w ∈ U, ∀ i, w i = 0 → w (σ i) = 0)
    {r : κ → ℝ} (vary : ∀ i, ∃ j, r i ≠ r j) (same : ∀ i, r (σ i) = r i) :
    Function.Involutive σ := by
  classical
  intro i
  by_contra wrong
  obtain ⟨j, diff⟩ := vary i
  obtain ⟨w, hw, nw, wi, wj⟩ := two_zeros dim i j
  let A : Finset κ := {i, σ i, σ (σ i)}
  let B : Finset κ := {j, σ j}
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have left : r k = r i := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp [same]
    have right : r k = r j := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hk'
      rcases hk' with rfl | rfl <;> simp [same]
    exact diff (left.symm.trans right)
  have sub : A ∪ B ⊆ Finset.univ.filter fun k => w k = 0 := by
    intro k hk
    simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with (h | h | h) | h | h <;> simp [h, wi, wj, pair w hw i wi,
      pair w hw _ (pair w hw i wi), pair w hw j wj]
  have bound := (Finset.card_le_card sub).trans (small w hw nw)
  rw [Finset.card_union_of_disjoint dis] at bound
  simp [A, B, (ne i).symm, (ne j).symm, (ne (σ i)).symm, Ne.symm wrong] at bound

private theorem four_support [DecidableEq κ] (size : Fintype.card κ = 8)
    (dim : finrank ℝ U = 3)
    (small : ∀ w ∈ U, w ≠ 0 → (Finset.univ.filter fun i => w i = 0).card ≤ 4)
    (inv : Function.Involutive σ) (ne : ∀ i, σ i ≠ i)
    (pair : ∀ w ∈ U, ∀ i, w i = 0 → w (σ i) = 0)
    {i j : κ} (ji : j ≠ i) (nj : j ≠ σ i) :
    ∃ w ∈ U, ∀ k, w k ≠ 0 ↔ k ∈ ({i, σ i, j, σ j} : Finset κ) := by
  let A : Finset κ := {i, σ i, j, σ j}
  have ni : σ j ≠ i := fun e => nj (by rw [← e, inv j])
  have ca : A.card = 4 := by
    simp [A, ji.symm, (ne i).symm, nj.symm, ni.symm, (inv.injective.ne ji).symm, (ne j).symm]
  have cb : Aᶜ.card = 4 := by rw [Finset.card_compl, size, ca]
  have closed (k) (hk : k ∈ Aᶜ) : σ k ∈ Aᶜ := by
    simp only [Finset.mem_compl] at hk ⊢
    intro h
    apply hk
    rw [← inv k]
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h <;> simp [h, inv _]
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < Aᶜ.card by omega)
  obtain ⟨l, hl, miss⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({k, σ k} : Finset κ).card < Aᶜ.card by rw [Finset.card_pair (ne k).symm, cb]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at miss
  have nk : σ l ≠ k := fun e => miss.2 (by rw [← e, inv l])
  have eq : ({k, σ k, l, σ l} : Finset κ) = Aᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hk (Finset.insert_subset (closed k hk)
        (Finset.insert_subset hl (Finset.singleton_subset_iff.mpr (closed l hl))))
    simp [cb, (ne k).symm, Ne.symm miss.1, Ne.symm miss.2, nk.symm,
      (inv.injective.ne miss.1).symm, (ne l).symm]
  obtain ⟨w, hw, nw, wk, wl⟩ := two_zeros dim k l
  have zeros : Aᶜ = Finset.univ.filter fun m => w m = 0 := by
    apply Finset.eq_of_subset_of_card_le _ ((small w hw nw).trans cb.ge)
    rw [← eq]
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h <;> simp [h, wk, wl, pair w hw k wk, pair w hw l wl]
  refine ⟨w, hw, fun m => ?_⟩
  have e := Finset.ext_iff.mp zeros m
  simpa only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not, A]
    using not_congr e.symm

private theorem separated_sum (inv : Function.Involutive σ) (ne : ∀ i, σ i ≠ i)
    {r : κ → ℝ} (same : ∀ i, r (σ i) = r i) {i j : κ} (diff : r i ≠ r j)
    {w : κ → ℝ} (supp : ∀ k, w k ≠ 0 ↔ k = i ∨ k = σ i ∨ k = j ∨ k = σ j)
    (D E : κ → ℝ) (scale : ∀ k, E k = r k * D k)
    (d : ∑ k, w k * D k ^ 2 = 0) (e : ∑ k, w k * E k ^ 2 = 0)
    (pos : ∀ k, 0 < r k) :
    w i * D i ^ 2 + w (σ i) * D (σ i) ^ 2 = 0 := by
  classical
  have ji : j ≠ i := fun h => diff (congrArg r h.symm)
  have nj : j ≠ σ i := fun h => diff ((congrArg r h).trans (same i)).symm
  have ni : σ j ≠ i := fun h => nj (by rw [← h, inv j])
  have test (F : κ → ℝ) (z : ∑ k, w k * F k ^ 2 = 0) :
      w i * F i ^ 2 + w (σ i) * F (σ i) ^ 2 +
      (w j * F j ^ 2 + w (σ j) * F (σ j) ^ 2) = 0 := by
    have h : ∑ k ∈ ({i, σ i, j, σ j} : Finset κ), w k * F k ^ 2 = 0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans z
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, ← supp] at hk
      rw [not_ne_iff.mp hk, zero_mul]
    simpa [Finset.sum_insert, ji.symm, (ne i).symm, (ne j).symm, nj.symm, ni.symm,
      (inv.injective.ne ji).symm, add_assoc] using h
  have h := test E e
  simp only [scale, same] at h
  have sq : r i ^ 2 ≠ r j ^ 2 := (sq_eq_sq₀ (pos i).le (pos j).le).not.mpr diff
  apply mul_left_cancel₀ (sub_ne_zero.mpr sq)
  linear_combination h - r j ^ 2 * test D d

omit [Fintype κ] in
private theorem charge_cubes {Q D : κ → ℝ} (pos : ∀ k, 0 < D k) (i j : κ)
    (h : Q i / D i ^ 3 * D i ^ 2 + Q j / D j ^ 3 * D j ^ 2 = 0) :
    Q i ^ 2 * (Q i / D i ^ 3) + Q j ^ 2 * (Q j / D j ^ 3) = 0 := by
  have eq : Q i / D i = -(Q j / D j) := by
    have nd (k) := (pos k).ne'
    field_simp [nd] at h ⊢
    linear_combination h
  have cube := congrArg (fun z : ℝ => z ^ 3) eq
  simp only [div_pow] at cube
  linear_combination cube

private theorem law_of_samples (size : Fintype.card κ = 8) (dim : finrank ℝ U = 3)
    (small : ∀ w ∈ U, w ≠ 0 → (Finset.univ.filter fun i => w i = 0).card ≤ 4)
    (paired : ∀ i : κ, ∃ j ≠ i, ∀ w ∈ U, w j = 0 → w i = 0)
    {Q D E : κ → ℝ} (active : ∀ i, Q i ≠ 0) (pd : ∀ i, 0 < D i) (pe : ∀ i, 0 < E i)
    (hd : (fun i => Q i / D i ^ 3) ∈ U) (he : (fun i => Q i / E i ^ 3) ∈ U)
    (d : ∀ w ∈ U, ∑ i, w i * D i ^ 2 = 0) (e : ∀ w ∈ U, ∑ i, w i * E i ^ 2 = 0)
    (vary : ∀ i, ∃ j, E i / D i ≠ E j / D j) :
    ∃ σ : κ → κ, Function.Involutive σ ∧ (∀ i, σ i ≠ i) ∧
      ∀ w ∈ U, ∀ i, Q i ^ 2 * w i + Q (σ i) ^ 2 * w (σ i) = 0 := by
  classical
  choose σ ne hz using paired
  let r (i) := E i / D i
  let f (i) := Q i / D i ^ 3
  have fn (i) : f i ≠ 0 := div_ne_zero (active i) (pow_ne_zero _ (pd i).ne')
  have cross (w) (hw : w ∈ U) (i) : w (σ i) * f i = f (σ i) * w i := by
    exact sub_eq_zero.mp (hz i _ (U.sub_mem (U.smul_mem (w (σ i)) hd)
      (U.smul_mem (f (σ i)) hw)) (show w (σ i) * f (σ i) - f (σ i) * w (σ i) = 0 by ring))
  have pair (w) (hw : w ∈ U) (i) (wi : w i = 0) : w (σ i) = 0 :=
    (mul_eq_zero.mp ((cross w hw i).trans (by rw [wi, mul_zero]))).resolve_right (fn i)
  have pos (i) : 0 < r i := div_pos (pe _) (pd _)
  have same (i) : r (σ i) = r i := by
    apply (Odd.pow_inj (by decide : Odd 3)).mp
    have h := cross _ he i
    unfold r
    unfold f at h
    rw [div_pow, div_pow]
    have nd (k) := (pd k).ne'
    have nq (k) := (pe k).ne'
    field_simp [active, nd, nq] at h ⊢
    linear_combination -h
  have inv := involution dim small ne pair vary same
  refine ⟨σ, inv, ne, fun w hw i => ?_⟩
  obtain ⟨j, diff⟩ := vary i
  have ji : j ≠ i := fun h => diff (congrArg r h.symm)
  have nj : j ≠ σ i := fun h => diff ((congrArg r h).trans (same i)).symm
  obtain ⟨v, hv, supp⟩ := four_support size dim small inv ne pair ji nj
  simp only [Finset.mem_insert, Finset.mem_singleton] at supp
  have vi : v i ≠ 0 := (supp i).mpr (.inl rfl)
  have h := separated_sum inv ne same diff supp D E
    (fun k => (div_mul_cancel₀ _ (pd k).ne').symm) (d v hv) (e v hv) pos
  have zero : f i * D i ^ 2 + f (σ i) * D (σ i) ^ 2 = 0 := by
    apply mul_left_cancel₀ vi
    linear_combination f i * h - D (σ i) ^ 2 * cross v hv i
  have law : Q i ^ 2 * f i + Q (σ i) ^ 2 * f (σ i) = 0 := charge_cubes pd i (σ i) zero
  apply mul_left_cancel₀ (fn i)
  linear_combination w i * law + Q (σ i) ^ 2 * cross w hw i

end Pairs

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {C : ℝ}

/-- Four pairs of proportional coordinates force a fixed-point-free
involution and the squared charge law on every real graph relation. -/
theorem graph_pairing [FiniteDimensional ℝ V] (size : Fintype.card ι = 7)
    (dim : finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (nz : C ≠ 0)
    (inf : Set.Infinite {x | Exceptional p q x ∧ potential p q x = C})
    (paired : ∀ i : Option ι, ∃ j ≠ i, ∀ w ∈ graph p, w j = 0 → w i = 0) :
    ∃ σ : Option ι → Option ι, Function.Involutive σ ∧ (∀ i, σ i ≠ i) ∧
      ∀ w ∈ graph p, ∀ i : Option ι, i.elim (-C) q ^ 2 * w i + (σ i).elim (-C) q ^ 2 * w (σ i) = 0 := by
  have eight : Fintype.card (Option ι) = 8 := by rw [Fintype.card_option, size]
  have rank : finrank ℝ (graph p) = 3 := by
    rw [← finrank_complexify, graph_finrank size dim span]
  have small (w) (hw : w ∈ graph p) (nw : w ≠ 0) :
      (Finset.univ.filter fun i => w i = 0).card ≤ 4 := by
    have mem : (fun i => (w i : ℂ)) ∈ complexify (graph p) := ⟨hw, (graph p).zero_mem⟩
    have ne : (fun i => (w i : ℂ)) ≠ 0 := fun h =>
      nw (funext fun i => Complex.ofReal_eq_zero.mp (congrFun h i))
    have four := graph_support_four hp mem ne
    have count := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i = 0)
    rw [Finset.card_univ, eight] at count
    simp only [ne_eq, Complex.ofReal_eq_zero] at four
    omega
  let D (x : V) (i : Option ι) := i.elim 1 (fun j => dist x (p j))
  have pos (x) (hx : Exceptional p q x) (i : Option ι) : 0 < D x i := by
    cases i with
    | none => exact one_pos
    | some j => exact dist_pos.mpr (hx.1.1 j)
  have grad (x) (w) (hw : w ∈ graph p) : ∑ i, w i * D x i ^ 2 = 0 := by
    simpa [Fintype.sum_option, D] using hw.2 x
  obtain ⟨_, k, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  obtain ⟨j, many⟩ := infinite_ratio hq span (fun _ hx => hx.1) inf k
  obtain ⟨x, hx, ex⟩ := inf.nonempty
  obtain ⟨_, ⟨y, ⟨hy, ey⟩, rfl⟩, diff⟩ := many.exists_notMem_finite
    (Set.finite_singleton (weight p q x j / weight p q x k))
  refine law_of_samples eight rank small paired (Q := fun i => i.elim (-C) q)
    (fun i => by cases i <;> simp [nz, hq]) (pos x hx) (pos y hy)
    (graph_weights hx ex) (graph_weights hy ey) (grad x) (grad y) ?_
  intro i
  by_contra! same
  have eq : dist y (p j) / dist x (p j) = dist y (p k) / dist x (p k) :=
    (same (some j)).symm.trans (same (some k))
  apply diff
  have dx (l) := dist_ne_zero.mpr (hx.1.1 l)
  have dy (l) := dist_ne_zero.mpr (hy.1.1 l)
  simp only [Set.mem_singleton_iff, weight]
  have h := congrArg (fun z : ℝ => z ^ 3) eq
  field_simp [dx, dy, hq] at h ⊢
  linear_combination -h

end Max.Hypotheses.Electrostatics.Kelvin
