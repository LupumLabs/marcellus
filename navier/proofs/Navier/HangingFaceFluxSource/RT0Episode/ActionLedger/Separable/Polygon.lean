import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Faces

/-! # The flattened separable polygon as a region

A convex polygon in the unit square is `max_i ℓ'_i(x₁) ≤ x₂ ≤ min_j ℓ_j(x₁)`, `x₁ ∈ [p, q]`, with
affine faces. Each face is active on an interval, so at most two points per upper face cut `[p, q]`
into stretches with one active upper face, and likewise below. Adding the curvature roots of the
upper faces, respectively the lower ones, and flattening gives cuts `Ph`, `Pl` of
`[F_a(p), F_a(q)]` as `Region` requires, with `|Ph| ≤ 2 + 2|U| + |U|(2n₁ + 2n₂ - 2)` and the same
for `Pl` with `|L|`, where `deg Pⱼ, deg Qⱼ ≤ nⱼ`.
-/

open Polynomial MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

noncomputable section

/-! ## Active faces -/

section Chain

variable {ι : Type*} {F : Finset ι} (hF : F.Nonempty) (k b : ι → ℝ)

/-- The upper chain `min_j (k_j x + b_j)`. -/
def upperChain (x : ℝ) : ℝ := F.inf' hF fun j => k j * x + b j

/-- The lower chain `max_i (k_i x + b_i)`. -/
def lowerChain (x : ℝ) : ℝ := F.sup' hF fun j => k j * x + b j

theorem upperChain_continuous : Continuous (upperChain hF k b) := by
  unfold upperChain
  exact Continuous.finset_inf'_apply hF fun j _ => by fun_prop

theorem lowerChain_continuous : Continuous (lowerChain hF k b) := by
  unfold lowerChain
  exact Continuous.finset_sup'_apply hF fun j _ => by fun_prop

/-- Each upper face is active on an interval. -/
theorem upper_active_ordConnected {j : ι} (hj : j ∈ F) :
    {x | upperChain hF k b x = k j * x + b j}.OrdConnected := by
  refine ⟨fun x hx x' hx' y hy => ?_⟩
  simp only [mem_setOf_eq] at hx hx' ⊢
  rcases (hy.1.trans hy.2).eq_or_lt with h | h
  · have : y = x := le_antisymm (h ▸ hy.2) hy.1
    rw [this, hx]
  set θ := (y - x) / (x' - x)
  have θ₀ : 0 ≤ θ := div_nonneg (by linarith [hy.1]) (by linarith)
  have θ₁ : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hy.2])
  have ey : y = (1 - θ) * x + θ * x' := by simp only [θ]; field_simp; ring
  refine le_antisymm (Finset.inf'_le (fun j => k j * y + b j) hj)
    (Finset.le_inf' _ _ fun i hi => ?_)
  have ix : upperChain hF k b x ≤ k i * x + b i := Finset.inf'_le (fun j => k j * x + b j) hi
  have ix' : upperChain hF k b x' ≤ k i * x' + b i :=
    Finset.inf'_le (fun j => k j * x' + b j) hi
  rw [hx] at ix
  rw [hx'] at ix'
  rw [ey]
  nlinarith

/-- Each lower face is active on an interval. -/
theorem lower_active_ordConnected {j : ι} (hj : j ∈ F) :
    {x | lowerChain hF k b x = k j * x + b j}.OrdConnected := by
  refine ⟨fun x hx x' hx' y hy => ?_⟩
  simp only [mem_setOf_eq] at hx hx' ⊢
  rcases (hy.1.trans hy.2).eq_or_lt with h | h
  · have : y = x := le_antisymm (h ▸ hy.2) hy.1
    rw [this, hx]
  set θ := (y - x) / (x' - x)
  have θ₀ : 0 ≤ θ := div_nonneg (by linarith [hy.1]) (by linarith)
  have θ₁ : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hy.2])
  have ey : y = (1 - θ) * x + θ * x' := by simp only [θ]; field_simp; ring
  refine le_antisymm (Finset.sup'_le _ _ fun i hi => ?_)
    (Finset.le_sup' (fun j => k j * y + b j) hj)
  have ix : k i * x + b i ≤ lowerChain hF k b x := Finset.le_sup' (fun j => k j * x + b j) hi
  have ix' : k i * x' + b i ≤ lowerChain hF k b x' :=
    Finset.le_sup' (fun j => k j * x' + b j) hi
  rw [hx] at ix
  rw [hx'] at ix'
  rw [ey]
  nlinarith

/-- A set of at most `2|F|` points cuts `[p, q]` into stretches on which one face is active. -/
theorem chain_cut {p q : ℝ} (chain : ℝ → ℝ) (hc : Continuous chain)
    (active : ∀ j ∈ F, {x | chain x = k j * x + b j}.OrdConnected)
    (cover : ∀ x, ∃ j ∈ F, chain x = k j * x + b j) :
    ∃ X : Finset ℝ, X.card ≤ 2 * F.card ∧ ∀ x₀ x₁, p ≤ x₀ → x₀ < x₁ → x₁ ≤ q →
      (∀ e ∈ X, e ∉ Ioo x₀ x₁) → ∃ j ∈ F, ∀ x ∈ Icc x₀ x₁, chain x = k j * x + b j := by
  classical
  set A : ι → Set ℝ := fun j => Ioo (p - 1) (q + 1) ∩ {x | chain x = k j * x + b j}
  refine ⟨F.biUnion fun j => ends (A j), ?_, fun x₀ x₁ h₀ hx h₁ hX => ?_⟩
  · refine (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun j _ => ends_card (A j)).trans ?_)
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  set m := (x₀ + x₁) / 2
  have hm : m ∈ Ioo x₀ x₁ := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  obtain ⟨j, hj, hjm⟩ := cover m
  have oc : (A j).OrdConnected := ordConnected_Ioo.inter (active j hj)
  have mem (e : ℝ) (he : e ∈ ends (A j)) : e ∉ Ioo x₀ x₁ :=
    hX e (Finset.mem_biUnion.2 ⟨j, hj, he⟩)
  rcases split_interval oc (fun x hx => hx.1) (mem _ (by simp [ends]))
      (mem _ (by simp [ends])) with hsub | hdis
  · refine ⟨j, hj, ?_⟩
    have eq : EqOn chain (fun x => k j * x + b j) (Ioo x₀ x₁) := fun x hx' => (hsub hx').2
    have := Set.EqOn.of_subset_closure eq hc.continuousOn (by fun_prop : Continuous
      fun x => k j * x + b j).continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo hx.ne])
    exact fun x hx' => this hx'
  · exact absurd ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, hjm⟩ (hdis m hm)

end Chain

/-! ## The flattened polygon -/

private theorem arc_congr {J : Set ℝ} (hJ : IsOpen J) {h g h₁ h₂ : ℝ → ℝ} (A : Arc J h h₁ h₂)
    (e : EqOn g h J) : Arc J g h₁ h₂ :=
  ⟨hJ, fun z hz => (A.d₁ z hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hJ.mem_nhds hz) e), A.d₂, A.c₂⟩

/-- The flattened separable polygon is a region. Let `a = P₁/Q₁` and `c = P₂/Q₂` on `[0, 1]` with
positive polynomials of degrees at most `n₁`, `n₂`, let `ψ` invert `F_a = ∫₀ √a`, and let the
polygon be `max_{i ∈ L} ℓ'_i ≤ x₂ ≤ min_{j ∈ U} ℓ_j` over `[p, q] ⊆ [0, 1]`, inside the unit
square with `max < min` on `(p, q)`. Then its flattening, between `F_c ∘ max ∘ ψ` and
`F_c ∘ min ∘ ψ` over `[F_a(p), F_a(q)]`, is a `Region` whose upper cut has at most
`2 + 2|U| + |U|(2n₁ + 2n₂ - 2)` points and whose lower cut has at most
`2 + 2|L| + |L|(2n₁ + 2n₂ - 2)`. -/
theorem polygon_region {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]} {n₁ n₂ : ℕ}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y)
    (dP₁ : P₁.natDegree ≤ n₁) (dQ₁ : Q₁.natDegree ≤ n₁) (dP₂ : P₂.natDegree ≤ n₂)
    (dQ₂ : Q₂.natDegree ≤ n₂) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    {ι κ : Type*} {U : Finset ι} {L : Finset κ} (hU : U.Nonempty) (hL : L.Nonempty)
    (k b : ι → ℝ) (k' b' : κ → ℝ)
    (inside : ∀ x ∈ Icc p q, 0 ≤ lowerChain hL k' b' x ∧ upperChain hU k b x ≤ 1)
    (strict : ∀ x ∈ Ioo p q, lowerChain hL k' b' x < upperChain hU k b x) :
    ∃ Ph Pl : Finset ℝ, Ph.card ≤ 2 + 2 * U.card + U.card * (2 * n₁ + 2 * n₂ - 2) ∧
      Pl.card ≤ 2 + 2 * L.card + L.card * (2 * n₁ + 2 * n₂ - 2) ∧
      Region (∫ y in (0 : ℝ)..p, Real.sqrt (a y)) (∫ y in (0 : ℝ)..q, Real.sqrt (a y))
        (fun u => ∫ y in (0 : ℝ)..lowerChain hL k' b' (ψ u), Real.sqrt (c y))
        (fun u => ∫ y in (0 : ℝ)..upperChain hU k b (ψ u), Real.sqrt (c y)) Ph Pl ∧
      (∀ cd ∈ consecutive Ph, ∃ j ∈ U, ∀ u ∈ Ioo cd.1 cd.2,
        upperChain hU k b (ψ u) = k j * ψ u + b j) ∧
      ∀ cd ∈ consecutive Pl, ∃ i ∈ L, ∀ u ∈ Ioo cd.1 cd.2,
        lowerChain hL k' b' (ψ u) = k' i * ψ u + b' i := by
  classical
  have cA := ratio_continuousOn ha pos₁
  have cC := ratio_continuousOn hc pos₂
  have pA (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < a x := by
    rw [ha x hx]; exact div_pos (pos₁ x hx).1 (pos₁ x hx).2
  have pC (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < c y := by
    rw [hc y hy]; exact div_pos (pos₂ y hy).1 (pos₂ y hy).2
  have Pa := positive_sqrt cA pA
  have Pc := positive_sqrt cC pC
  set Fa : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, Real.sqrt (a y)
  have Fa_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Fa x = flat a x := (flat_eq hx).symm
  have pI : p ∈ Icc (0 : ℝ) 1 := ⟨hp, hpq.le.trans hq⟩
  have qI : q ∈ Icc (0 : ℝ) 1 := ⟨hp.trans hpq.le, hq⟩
  have pqI (x : ℝ) (hx : x ∈ Icc p q) : x ∈ Icc (0 : ℝ) 1 := ⟨hp.trans hx.1, hx.2.trans hq⟩
  have Fmono {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
      Fa x < Fa x' ↔ x < x' := by
    rw [Fa_eq x hx, Fa_eq x' hx']
    exact Pa.strictMono.lt_iff_lt
  -- `ψ` inverts `F_a` on `[0, 1]`.
  have one : flat a 1 = ∫ y in (0 : ℝ)..1, Real.sqrt (a y) := flat_eq ⟨zero_le_one, le_rfl⟩
  have Fbox (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Fa x ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) := by
    rw [Fa_eq x hx, ← one]
    have z : flat a 0 = 0 := prim_self _ _ _
    exact ⟨(le_of_eq z.symm).trans (Pa.strictMono.monotone hx.1), Pa.strictMono.monotone hx.2⟩
  have ψF (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ψ (Fa x) = x := by
    obtain ⟨hm, he⟩ := hψ _ (Fbox x hx)
    apply Pa.strictMono.injective
    change flat a _ = flat a _
    rw [flat_eq hm, he, Fa_eq x hx]
  -- On `[F_a(p), F_a(q)]`, `ψ` lands in `[p, q]`, monotonically.
  have ψmem (u : ℝ) (hu : u ∈ Icc (Fa p) (Fa q)) : ψ u ∈ Icc p q ∧ Fa (ψ u) = u := by
    have hu' : u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) :=
      ⟨(Fbox p pI).1.trans hu.1, hu.2.trans (Fbox q qI).2⟩
    obtain ⟨hm, he⟩ := hψ u hu'
    have he' : Fa (ψ u) = u := he
    refine ⟨⟨?_, ?_⟩, he'⟩
    · by_contra h
      push Not at h
      have := (Fmono hm pI).2 h
      rw [he'] at this
      linarith [hu.1]
    · by_contra h
      push Not at h
      have := (Fmono qI hm).2 h
      rw [he'] at this
      linarith [hu.2]
  have ψiso (u : ℝ) (hu : u ∈ Icc (Fa p) (Fa q)) : ψ u = Pa.iso.symm u := by
    have e := (ψmem u hu).2
    rw [Fa_eq _ (pqI _ (ψmem u hu).1)] at e
    calc ψ u = Pa.iso.symm (flat a (ψ u)) := (Pa.symm_prim _).symm
      _ = Pa.iso.symm u := by rw [e]
  -- The chains on `[p, q]`.
  have order : ∀ x ∈ Icc p q, lowerChain hL k' b' x ≤ upperChain hU k b x := by
    have cl : IsClosed {x | lowerChain hL k' b' x ≤ upperChain hU k b x} :=
      isClosed_le (lowerChain_continuous hL k' b') (upperChain_continuous hU k b)
    have := cl.closure_subset_iff.2 fun x hx => (strict x hx).le
    rw [closure_Ioo hpq.ne] at this
    exact this
  have upI (x : ℝ) (hx : x ∈ Icc p q) : upperChain hU k b x ∈ Icc (0 : ℝ) 1 :=
    ⟨(inside x hx).1.trans (order x hx), (inside x hx).2⟩
  have loI (x : ℝ) (hx : x ∈ Icc p q) : lowerChain hL k' b' x ∈ Icc (0 : ℝ) 1 :=
    ⟨(inside x hx).1, (order x hx).trans (inside x hx).2⟩
  obtain ⟨XU, hXU, cutU⟩ := chain_cut (p := p) (q := q) (F := U) k b (upperChain hU k b)
    (upperChain_continuous hU k b) (fun j hj => upper_active_ordConnected hU k b hj)
    fun x => Finset.exists_mem_eq_inf' hU fun j => k j * x + b j
  obtain ⟨XL, hXL, cutL⟩ := chain_cut (p := p) (q := q) (F := L) k' b' (lowerChain hL k' b')
    (lowerChain_continuous hL k' b') (fun j hj => lower_active_ordConnected hL k' b' hj)
    fun x => Finset.exists_mem_eq_sup' hL fun j => k' j * x + b' j
  -- Curvature roots.
  set roots : ℝ → ℝ → Finset ℝ := fun kk bb =>
    if kk = 0 ∨ curvature P₁ Q₁ P₂ Q₂ kk bb = 0 then ∅ else
      (curvature P₁ Q₁ P₂ Q₂ kk bb).roots.toFinset
  have rcard (kk bb : ℝ) : (roots kk bb).card ≤ 2 * n₁ + 2 * n₂ - 2 := by
    simp only [roots]
    split_ifs
    · simp
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (curvature_natDegree_le dP₁ dQ₁ dP₂ dQ₂ kk bb))
  have sign (kk bb x₀ x₁ : ℝ) (noR : ∀ r ∈ roots kk bb, r ∉ Ioo x₀ x₁) :
      ((∀ x ∈ Ioo x₀ x₁, 0 ≤ kk * (curvature P₁ Q₁ P₂ Q₂ kk bb).eval x) ∨
        ∀ x ∈ Ioo x₀ x₁, kk * (curvature P₁ Q₁ P₂ Q₂ kk bb).eval x < 0) ∧
      ((∀ x ∈ Ioo x₀ x₁, kk * (curvature P₁ Q₁ P₂ Q₂ kk bb).eval x ≤ 0) ∨
        ∀ x ∈ Ioo x₀ x₁, 0 < kk * (curvature P₁ Q₁ P₂ Q₂ kk bb).eval x) := by
    by_cases deg : kk = 0 ∨ curvature P₁ Q₁ P₂ Q₂ kk bb = 0
    · have z (x : ℝ) : kk * (curvature P₁ Q₁ P₂ Q₂ kk bb).eval x = 0 := by
        rcases deg with h | h
        · rw [h, zero_mul]
        · rw [h, eval_zero, mul_zero]
      exact ⟨Or.inl fun x _ => (z x).ge, Or.inl fun x _ => (z x).le⟩
    · have hr : roots kk bb = (curvature P₁ Q₁ P₂ Q₂ kk bb).roots.toFinset := by
        simp only [roots, if_neg deg]
      push Not at deg
      have nz (x : ℝ) (hx : x ∈ Ioo x₀ x₁) : (curvature P₁ Q₁ P₂ Q₂ kk bb).eval x ≠ 0 :=
        fun h => noR x (by rw [hr, Multiset.mem_toFinset, mem_roots deg.2]; exact h) hx
      rcases sign_of_no_root nz with hpos | hneg <;> rcases lt_or_gt_of_ne deg.1 with hk | hk
      · exact ⟨Or.inr fun x hx => mul_neg_of_neg_of_pos hk (hpos x hx),
          Or.inl fun x hx => (mul_neg_of_neg_of_pos hk (hpos x hx)).le⟩
      · exact ⟨Or.inl fun x hx => (mul_pos hk (hpos x hx)).le,
          Or.inr fun x hx => mul_pos hk (hpos x hx)⟩
      · exact ⟨Or.inl fun x hx => (mul_pos_of_neg_of_neg hk (hneg x hx)).le,
          Or.inr fun x hx => mul_pos_of_neg_of_neg hk (hneg x hx)⟩
      · exact ⟨Or.inr fun x hx => mul_neg_of_pos_of_neg hk (hneg x hx),
          Or.inl fun x hx => (mul_neg_of_pos_of_neg hk (hneg x hx)).le⟩
  -- The cuts: active-face ends and curvature roots, upper and lower separately.
  set Xh : Finset ℝ := insert p (insert q (XU ∪ U.biUnion fun j => roots (k j) (b j)))
  set Xl : Finset ℝ := insert p (insert q (XL ∪ L.biUnion fun i => roots (k' i) (b' i)))
  set Ph := (Xh.filter (· ∈ Icc p q)).image Fa
  set Pl := (Xl.filter (· ∈ Icc p q)).image Fa
  have cardh : Ph.card ≤ 2 + 2 * U.card + U.card * (2 * n₁ + 2 * n₂ - 2) := by
    have bU : (U.biUnion fun j => roots (k j) (b j)).card ≤ U.card * (2 * n₁ + 2 * n₂ - 2) :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun j _ => rcard _ _).trans
        (by rw [Finset.sum_const, smul_eq_mul]))
    have u₁ := Finset.card_union_le XU (U.biUnion fun j => roots (k j) (b j))
    have i₁ := Finset.card_insert_le q (XU ∪ U.biUnion fun j => roots (k j) (b j))
    have i₂ := Finset.card_insert_le p (insert q (XU ∪ U.biUnion fun j => roots (k j) (b j)))
    have f₁ := Finset.card_filter_le Xh (· ∈ Icc p q)
    have m₁ := Finset.card_image_le (s := Xh.filter (· ∈ Icc p q)) (f := Fa)
    linarith
  have cardl : Pl.card ≤ 2 + 2 * L.card + L.card * (2 * n₁ + 2 * n₂ - 2) := by
    have bL : (L.biUnion fun i => roots (k' i) (b' i)).card ≤ L.card * (2 * n₁ + 2 * n₂ - 2) :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun i _ => rcard _ _).trans
        (by rw [Finset.sum_const, smul_eq_mul]))
    have u₁ := Finset.card_union_le XL (L.biUnion fun i => roots (k' i) (b' i))
    have i₁ := Finset.card_insert_le q (XL ∪ L.biUnion fun i => roots (k' i) (b' i))
    have i₂ := Finset.card_insert_le p (insert q (XL ∪ L.biUnion fun i => roots (k' i) (b' i)))
    have f₁ := Finset.card_filter_le Xl (· ∈ Icc p q)
    have m₁ := Finset.card_image_le (s := Xl.filter (· ∈ Icc p q)) (f := Fa)
    linarith
  have pXh : p ∈ Xh := Finset.mem_insert_self _ _
  have qXh : q ∈ Xh := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have pXl : p ∈ Xl := Finset.mem_insert_self _ _
  have qXl : q ∈ Xl := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have XUX {y : ℝ} (hy : y ∈ XU) : y ∈ Xh :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
  have XLX {y : ℝ} (hy : y ∈ XL) : y ∈ Xl :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
  have RUX {j : ι} (hj : j ∈ U) {y : ℝ} (hy : y ∈ roots (k j) (b j)) : y ∈ Xh :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨j, hj, hy⟩)))
  have RLX {i : κ} (hi : i ∈ L) {y : ℝ} (hy : y ∈ roots (k' i) (b' i)) : y ∈ Xl :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, hi, hy⟩)))
  -- A consecutive pair of a flattened cut comes from consecutive points `x < x'` in `[p, q]`.
  have pair (X : Finset ℝ) (cd : ℝ × ℝ)
      (hcd : cd ∈ consecutive ((X.filter (· ∈ Icc p q)).image Fa)) :
      ∃ x x', x ∈ Icc p q ∧ x' ∈ Icc p q ∧ x < x' ∧ cd.1 = Fa x ∧ cd.2 = Fa x' ∧
        ∀ y ∈ X, y ∉ Ioo x x' := by
    obtain ⟨hpP, hlt, hcons⟩ := Finset.mem_filter.1 hcd
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hpP
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 h₁
    obtain ⟨x', hx', ex'⟩ := Finset.mem_image.1 h₂
    have xI := (Finset.mem_filter.1 hx).2
    have xI' := (Finset.mem_filter.1 hx').2
    have xx : x < x' := (Fmono (pqI x xI) (pqI x' xI')).1 (by rw [ex, ex']; exact hlt)
    refine ⟨x, x', xI, xI', xx, ex.symm, ex'.symm, fun y hy hyI => ?_⟩
    have yI : y ∈ Icc p q := ⟨xI.1.trans hyI.1.le, hyI.2.le.trans xI'.2⟩
    rcases hcons (Fa y) (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, yI⟩, rfl⟩) with h | h
    · rw [← ex] at h
      exact absurd ((Fmono (pqI x xI) (pqI y yI)).2 hyI.1) (not_lt.2 h)
    · rw [← ex'] at h
      exact absurd ((Fmono (pqI y yI) (pqI x' xI')).2 hyI.2) (not_lt.2 h)
  -- Over a stretch the flattened chain is the flattened active face.
  have Fle {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (h : x ≤ x') :
      Fa x ≤ Fa x' := by
    rw [Fa_eq x hx, Fa_eq x' hx']
    exact Pa.strictMono.monotone h
  have ψrange {x x' : ℝ} (xI : x ∈ Icc p q) (xI' : x' ∈ Icc p q) (u : ℝ)
      (hu : u ∈ Ioo (Fa x) (Fa x')) : ψ u ∈ Icc x x' := by
    have hu' : u ∈ Icc (Fa p) (Fa q) :=
      ⟨(Fle pI (pqI x xI) xI.1).trans hu.1.le, hu.2.le.trans (Fle (pqI x' xI') qI xI'.2)⟩
    obtain ⟨hψI, hψe⟩ := ψmem u hu'
    have l : x ≤ ψ u := by
      by_contra h
      push Not at h
      have := (Fmono (pqI _ hψI) (pqI x xI)).2 h
      rw [hψe] at this
      linarith [hu.1]
    have r : ψ u ≤ x' := by
      by_contra h
      push Not at h
      have := (Fmono (pqI x' xI') (pqI _ hψI)).2 h
      rw [hψe] at this
      linarith [hu.2]
    exact ⟨l, r⟩
  have chain_eq (chain : ℝ → ℝ) (kk bb : ℝ) {x x' : ℝ} (xI : x ∈ Icc p q) (xI' : x' ∈ Icc p q)
      (act : ∀ y ∈ Icc x x', chain y = kk * y + bb) :
      EqOn (fun u => ∫ y in (0 : ℝ)..chain (ψ u), Real.sqrt (c y))
        (fun u => ∫ y in (0 : ℝ)..kk * ψ u + bb, Real.sqrt (c y)) (Ioo (Fa x) (Fa x')) := by
    intro u hu
    simp only
    rw [act (ψ u) (ψrange xI xI' u hu)]
  have memI (X : Finset ℝ) (u : ℝ) (hu : u ∈ (X.filter (· ∈ Icc p q)).image Fa) :
      u ∈ Icc (Fa p) (Fa q) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    have xI := (Finset.mem_filter.1 hx).2
    exact ⟨Fle pI (pqI x xI) xI.1, Fle (pqI x xI) qI xI.2⟩
  refine ⟨Ph, Pl, cardh, cardl, ⟨(Fmono pI qI).2 hpq, ?_, ?_, fun u hu => ?_,
    Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨pXh, le_rfl, hpq.le⟩, rfl⟩,
    Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨qXh, hpq.le, le_rfl⟩, rfl⟩, memI Xh,
    Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨pXl, le_rfl, hpq.le⟩, rfl⟩,
    Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨qXl, hpq.le, le_rfl⟩, rfl⟩, memI Xl, ?_, ?_⟩,
    fun cd hcd => ?_, fun cd hcd => ?_⟩
  · -- `lo` is continuous on `[F_a(p), F_a(q)]`.
    refine ((Pc.continuous.comp ((lowerChain_continuous hL k' b').comp
      Pa.iso.symm.continuous)).continuousOn).congr fun u hu => ?_
    simp only [Function.comp]
    have hm : Pa.iso.symm u ∈ Icc p q := by rw [← ψiso u hu]; exact (ψmem u hu).1
    rw [ψiso u hu]
    exact (flat_eq (loI _ hm)).symm
  · refine ((Pc.continuous.comp ((upperChain_continuous hU k b).comp
      Pa.iso.symm.continuous)).continuousOn).congr fun u hu => ?_
    simp only [Function.comp]
    have hm : Pa.iso.symm u ∈ Icc p q := by rw [← ψiso u hu]; exact (ψmem u hu).1
    rw [ψiso u hu]
    exact (flat_eq (upI _ hm)).symm
  · -- `lo < hi` inside.
    obtain ⟨hψI, hψe⟩ := ψmem u (Ioo_subset_Icc_self hu)
    have inner : ψ u ∈ Ioo p q := by
      refine ⟨lt_of_le_of_ne hψI.1 fun h => ?_, lt_of_le_of_ne hψI.2 fun h => ?_⟩
      · rw [← h] at hψe; linarith [hu.1]
      · rw [h] at hψe; linarith [hu.2]
    rw [← flat_eq (loI _ hψI), ← flat_eq (upI _ hψI)]
    exact Pc.strictMono (strict _ inner)
  · intro cd hcd
    obtain ⟨x, x', xI, xI', xx, e₁, e₂, gap⟩ := pair Xh cd hcd
    obtain ⟨j, hj, act⟩ := cutU x x' xI.1 xx xI'.2 fun e he => gap e (XUX he)
    have edge (y : ℝ) (hy : y ∈ Icc x x') : y ∈ Icc (0 : ℝ) 1 ∧ k j * y + b j ∈ Icc (0 : ℝ) 1 := by
      have yI : y ∈ Icc p q := ⟨xI.1.trans hy.1, hy.2.trans xI'.2⟩
      exact ⟨pqI y yI, act y hy ▸ upI y yI⟩
    obtain ⟨fp₁, -, fp₃, -⟩ := face_pieces_region ha hc pos₁ pos₂ hψ xx edge
    have eq := chain_eq (upperChain hU k b) (k j) (b j) xI xI' act
    rw [e₁, e₂]
    rcases (sign (k j) (b j) x x' fun r hr => gap r (RUX hj hr)).1 with hnn | hneg
    · obtain ⟨h₁, h₂, A, hh₂⟩ := fp₁ hnn
      exact Or.inr ⟨h₁, h₂, arc_congr isOpen_Ioo A eq, hh₂⟩
    · exact Or.inl ((fp₃ hneg).congr eq.symm)
  · intro cd hcd
    obtain ⟨x, x', xI, xI', xx, e₁, e₂, gap⟩ := pair Xl cd hcd
    obtain ⟨i, hi, act⟩ := cutL x x' xI.1 xx xI'.2 fun e he => gap e (XLX he)
    have edge (y : ℝ) (hy : y ∈ Icc x x') :
        y ∈ Icc (0 : ℝ) 1 ∧ k' i * y + b' i ∈ Icc (0 : ℝ) 1 := by
      have yI : y ∈ Icc p q := ⟨xI.1.trans hy.1, hy.2.trans xI'.2⟩
      exact ⟨pqI y yI, act y hy ▸ loI y yI⟩
    obtain ⟨-, fp₂, -, fp₄⟩ := face_pieces_region ha hc pos₁ pos₂ hψ xx edge
    have eq := chain_eq (lowerChain hL k' b') (k' i) (b' i) xI xI' act
    rw [e₁, e₂]
    rcases (sign (k' i) (b' i) x x' fun r hr => gap r (RLX hi hr)).2 with hnp | hpos
    · obtain ⟨h₁, h₂, A, hh₂⟩ := fp₂ hnp
      exact Or.inr ⟨h₁, h₂, arc_congr isOpen_Ioo A eq, hh₂⟩
    · exact Or.inl ((fp₄ hpos).congr eq.symm)
  · -- The face active on a gap of the upper cut.
    obtain ⟨x, x', xI, xI', xx, e₁, e₂, gap⟩ := pair Xh cd hcd
    obtain ⟨j, hj, act⟩ := cutU x x' xI.1 xx xI'.2 fun e he => gap e (XUX he)
    refine ⟨j, hj, fun u hu => act (ψ u) (ψrange xI xI' u ?_)⟩
    rw [← e₁, ← e₂]
    exact hu
  · obtain ⟨x, x', xI, xI', xx, e₁, e₂, gap⟩ := pair Xl cd hcd
    obtain ⟨i, hi, act⟩ := cutL x x' xI.1 xx xI'.2 fun e he => gap e (XLX he)
    refine ⟨i, hi, fun u hu => act (ψ u) (ψrange xI xI' u ?_)⟩
    rw [← e₁, ← e₂]
    exact hu

/-- Headline (pieces in a flattened separable polygon). Under the hypotheses of `polygon_region`,
a slab minimizer of `∫ |w'|²` in the flattened polygon with distinct ends is cut by at most
`4 (2 + 2|U| + |U|(2n₁ + 2n₂ - 2)) + 4 (2 + 2|L| + |L|(2n₁ + 2n₂ - 2)) + 4` interior times
(subtraction truncated at zero) into pieces of four kinds: affine and in the interior at interior
times; affine on a wall; stopped; or riding the flattened upper chain while one upper face is
active, or the lower chain while one lower face is active. -/
theorem polygon_pieces {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]} {n₁ n₂ : ℕ}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y)
    (dP₁ : P₁.natDegree ≤ n₁) (dQ₁ : Q₁.natDegree ≤ n₁) (dP₂ : P₂.natDegree ≤ n₂)
    (dQ₂ : Q₂.natDegree ≤ n₂) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    {ι κ : Type*} {U : Finset ι} {L : Finset κ} (hU : U.Nonempty) (hL : L.Nonempty)
    (k b : ι → ℝ) (k' b' : κ → ℝ)
    (inside : ∀ x ∈ Icc p q, 0 ≤ lowerChain hL k' b' x ∧ upperChain hU k b x ≤ 1)
    (strict : ∀ x ∈ Ioo p q, lowerChain hL k' b' x < upperChain hU k b x)
    {t₀ t₁ : ℝ} {w : ℝ → PotentialLower.Coord}
    (hw : Minimal (between (∫ y in (0 : ℝ)..p, Real.sqrt (a y)) (∫ y in (0 : ℝ)..q, Real.sqrt (a y))
      (fun u => ∫ y in (0 : ℝ)..lowerChain hL k' b' (ψ u), Real.sqrt (c y))
      (fun u => ∫ y in (0 : ℝ)..upperChain hU k b (ψ u), Real.sqrt (c y))) t₀ t₁ w)
    (moving : w t₀ ≠ w t₁) :
    ∃ E : Finset ℝ,
      E.card ≤ 4 * (2 + 2 * U.card + U.card * (2 * n₁ + 2 * n₂ - 2)) +
        4 * (2 + 2 * L.card + L.card * (2 * n₁ + 2 * n₂ - 2)) + 4 ∧
      (∀ e ∈ E, e ∈ Ioo t₀ t₁) ∧
      ∀ s₁ s₂, (s₁ = t₀ ∨ s₁ ∈ E) → (s₂ = t₁ ∨ s₂ ∈ E) → s₁ < s₂ →
        (∀ e ∈ E, e ∉ Ioo s₁ s₂) →
        ((∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁)) ∧
          ((∀ t ∈ Ioo s₁ s₂, ∃ ε > 0, Metric.ball (w t) ε ⊆
              between (∫ y in (0 : ℝ)..p, Real.sqrt (a y)) (∫ y in (0 : ℝ)..q, Real.sqrt (a y))
                (fun u => ∫ y in (0 : ℝ)..lowerChain hL k' b' (ψ u), Real.sqrt (c y))
                (fun u => ∫ y in (0 : ℝ)..upperChain hU k b (ψ u), Real.sqrt (c y))) ∨
            (∀ t ∈ Ioo s₁ s₂, (w t).1 = ∫ y in (0 : ℝ)..p, Real.sqrt (a y)) ∨
            (∀ t ∈ Ioo s₁ s₂, (w t).1 = ∫ y in (0 : ℝ)..q, Real.sqrt (a y)) ∨
            ∀ t ∈ Icc s₁ s₂, w t = w s₁)) ∨
        (∃ j ∈ U, (∀ t ∈ Ioo s₁ s₂, upperChain hU k b (ψ (w t).1) = k j * ψ (w t).1 + b j) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = ∫ y in (0 : ℝ)..upperChain hU k b (ψ (w t).1),
            Real.sqrt (c y)) ∨
        (∃ i ∈ L, (∀ t ∈ Ioo s₁ s₂, lowerChain hL k' b' (ψ (w t).1) = k' i * ψ (w t).1 + b' i) ∧
          ∀ t ∈ Icc s₁ s₂, (w t).2 = ∫ y in (0 : ℝ)..lowerChain hL k' b' (ψ (w t).1),
            Real.sqrt (c y)) := by
  obtain ⟨Ph, Pl, hPh, hPl, R, actU, actL⟩ := polygon_region ha hc pos₁ pos₂ dP₁ dQ₁ dP₂ dQ₂ hψ
    hp hpq hq hU hL k b k' b' inside strict
  obtain ⟨E, hE, hEI, hpieces⟩ := Minimal.pieces R hw moving
  refine ⟨E, hE.trans (by omega), hEI, fun s₁ s₂ h₁ h₂ hs hgap => ?_⟩
  rcases hpieces s₁ s₂ h₁ h₂ hs hgap with free | ⟨cd, hcd, hin, hon⟩ | ⟨cd, hcd, hin, hon⟩
  · exact Or.inl free
  · obtain ⟨j, hj, act⟩ := actU cd hcd
    exact Or.inr (Or.inl ⟨j, hj, fun t ht => act _ (hin t ht), hon⟩)
  · obtain ⟨i, hi, act⟩ := actL cd hcd
    exact Or.inr (Or.inr ⟨i, hi, fun t ht => act _ (hin t ht), hon⟩)

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.polygon_region'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polygon_region

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.polygon_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polygon_pieces

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
