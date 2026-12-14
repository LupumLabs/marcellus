import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex-Free Bivariate Grid Zero Lemma & Ramified Vandermonde Trap

Mechanizes:
1. `bivariate_grid_zero_lemma`: complete proof of BL96 Lemme 6 / Laurent 2008
   Thm. 1 over any `[Field F]` via `Polynomial (Polynomial F)` and
   `Matrix.det_vandermonde` (zero `Complex`, zero algebraically closed fields).
2. `eisensteinCoordVal` and `ramified_vandermonde_counterexample`: explicit
   ramified valuation witness `{0, 1, π}` at `p = 2, e = 4` (`1 < 4`).
-/

namespace Max.Hypotheses.Diophantine.BivariateZeroLemma

open scoped BigOperators Matrix

set_option autoImplicit false

/-- **Complex-Free Bivariate Grid Zero Lemma (BL96 Lemme 6 / Laurent 2008 Thm. 1):**
Over ANY field `F`, let `P ∈ F[X][Y]` have `deg_Y P < L` and every coefficient
`Q_ℓ ∈ F[X]` have `deg Q_ℓ < K`. If `S_1, S_2 ⊆ F × F` satisfy
`#{y : ∃ x, (x, y) ∈ S_1} ≥ L`, `#{x : ∃ y, (x, y) ∈ S_2} > (K - 1) L`,
every `y`-coordinate in `S_2` is nonzero, and `P(x + x', y * y') = 0` for all
`(x, y) ∈ S_1`, `(x', y') ∈ S_2`, then `P = 0`. -/
theorem bivariate_grid_zero_lemma
    {F : Type*} [Field F] [DecidableEq F]
    (K L : ℕ) (P : Polynomial (Polynomial F))
    (hdegY : ∀ ℓ : ℕ, L ≤ ℓ → P.coeff ℓ = 0)
    (hdegX : ∀ ℓ : ℕ, (P.coeff ℓ).natDegree < K)
    (S1 S2 : Finset (F × F))
    (hS1_y : L ≤ (S1.image Prod.snd).card)
    (hS2_x : (K - 1) * L < (S2.image Prod.fst).card)
    (hS2_y_ne : ∀ p ∈ S2, p.2 ≠ 0)
    (hvan : ∀ p1 ∈ S1, ∀ p2 ∈ S2,
      (P.map (Polynomial.evalRingHom (p1.1 + p2.1))).eval (p1.2 * p2.2) = 0) :
    P = 0 := by
  by_contra hPne
  let I : Finset ℕ := (Finset.range L).filter (fun ℓ => P.coeff ℓ ≠ 0)
  have hI_nonempty : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hPne
    apply Polynomial.ext
    intro ℓ
    rw [Polynomial.coeff_zero]
    by_cases hlt : ℓ < L
    · by_contra hne
      have : ℓ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩
      rw [hemp] at this
      simp at this
    · exact hdegY ℓ (Nat.le_of_not_lt hlt)
  let m : ℕ := I.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hI_nonempty
  have hm_leL : m ≤ L := by
    calc m = I.card := rfl
      _ ≤ (Finset.range L).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = L := Finset.card_range L
  have hpick_y : ∃ f : Fin L → F × F,
      (∀ i, f i ∈ S1) ∧ Function.Injective (fun i => (f i).2) := by
    obtain ⟨ys, hys_sub, hys_card⟩ := Finset.exists_subset_card_eq hS1_y
    let e : Fin L ≃ ys := (Fintype.equivFinOfCardEq (by simp [hys_card])).symm
    have hmem : ∀ i : Fin L, ∃ p ∈ S1, p.2 = (e i).val := fun i => by
      have hi := hys_sub (e i).property
      obtain ⟨p, hpS1, hpy⟩ := Finset.mem_image.mp hi
      exact ⟨p, hpS1, hpy⟩
    choose f hfS1 hfy using hmem
    refine ⟨f, hfS1, fun i j hij => ?_⟩
    have h : (f i).2 = (f j).2 := hij
    rw [hfy i, hfy j] at h
    exact e.injective (Subtype.ext h)
  obtain ⟨pts, hpts_mem, hpts_inj⟩ := hpick_y
  let z : Fin L → F := fun i => (pts i).2
  let V : Matrix (Fin L) (Fin L) F := Matrix.vandermonde z
  have hV_det_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun heq => hne (hpts_inj heq.symm))
  let colIdx : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let ell : Fin m → ℕ := fun j => (colIdx j).val
  have hell_lt : ∀ j : Fin m, ell j < L := fun j =>
    Finset.mem_range.mp (Finset.mem_filter.mp (colIdx j).property).1
  have hell_ne : ∀ j : Fin m, P.coeff (ell j) ≠ 0 := fun j =>
    (Finset.mem_filter.mp (colIdx j).property).2
  have hell_inj : Function.Injective ell := fun a b h =>
    colIdx.injective (Subtype.ext h)
  let M : Matrix (Fin L) (Fin m) F := Matrix.of fun i j => z i ^ ell j
  have hM_inj : Function.Injective M.mulVec := by
    intro c1 c2 hce
    have hdiff : M *ᵥ (c1 - c2) = 0 := by
      rw [Matrix.mulVec_sub, hce, sub_self]
    let cFull : Fin L → F := fun k =>
      if hk : ∃ j : Fin m, ell j = k.val then (c1 - c2) (Classical.choose hk) else 0
    have hVmul : V *ᵥ cFull = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, Pi.zero_apply]
      have hsum_eq : ∑ k : Fin L, z i ^ k.val * cFull k =
          ∑ j : Fin m, z i ^ ell j * (c1 - c2) j := by
        let S : Finset (Fin L) := Finset.univ.image (fun j : Fin m => (⟨ell j, hell_lt j⟩ : Fin L))
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [Finset.sum_image (fun a _ b _ hab => hell_inj (congrArg Fin.val hab))]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [cFull]
          have hex : ∃ j' : Fin m, ell j' = ell j := ⟨j, rfl⟩
          rw [dif_pos hex, hell_inj (Classical.choose_spec hex)]
        · intro k _ hkS
          have hnot : ¬ ∃ j : Fin m, ell j = k.val := by
            rintro ⟨j, hj⟩
            exact hkS (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext hj⟩)
          simp [cFull, dif_neg hnot]
      rw [hsum_eq]
      exact congrFun hdiff i
    have hVmul' : ∀ k : Fin L, cFull k = 0 := by
      have hmul := congrArg (V.adjugate *ᵥ ·) hVmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      intro k
      have hk := congrFun hmul k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hV_det_ne
    ext j
    have hj := hVmul' ⟨ell j, hell_lt j⟩
    simp only [cFull] at hj
    have hex : ∃ j' : Fin m, ell j' = ell j := ⟨j, rfl⟩
    rw [dif_pos hex, hell_inj (Classical.choose_spec hex)] at hj
    exact sub_eq_zero.mp hj
  have hM_rank : M.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hM_inj, Module.finrank_fin_fun]
  have hMT_range : LinearMap.range M.transpose.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank F (LinearMap.range M.transpose.mulVecLin) = M.transpose.rank := rfl
    rw [h1, Matrix.rank_transpose, hM_rank, Module.finrank_fin_fun]
  have hrows_span : Submodule.span F (Set.range (fun i : Fin L => M i)) = ⊤ := by
    rw [← hMT_range]
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    · rintro ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent F (Set.range (fun i : Fin L => M i))
  rw [hrows_span] at hs_span
  have hs_range : Submodule.span F (Set.range (Subtype.val : s → Fin m → F)) = ⊤ := by
    simpa [Subtype.range_coe] using hs_span
  let b : Module.Basis s F (Fin m → F) := Module.Basis.mk hs_ind (le_of_eq hs_range.symm)
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
  haveI : Fintype s := hs_fin.fintype
  have hs_card : Fintype.card s = m := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hcard
    exact hcard.symm
  let es : Fin m ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  have hrow_ex : ∀ a : Fin m, ∃ i : Fin L, M i = (es a).val := fun a =>
    hs_sub (es a).property
  choose rowIdx hrowIdx using hrow_ex
  let W : Matrix (Fin m) (Fin m) F := Matrix.of fun a b => z (rowIdx a) ^ ell b
  have hW_rows_ind : LinearIndependent F (fun a : Fin m => W a) := by
    have heq : (fun a : Fin m => W a) = (fun a : Fin m => (es a).val) := by
      ext a j
      simpa [W, M] using congrFun (hrowIdx a) j
    rw [heq]
    exact hs_ind.comp es es.injective
  have hW_det_ne : W.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Wᵀ)).mpr (by rwa [Matrix.det_transpose])
    have hlin := (Fintype.linearIndependent_iff.mp hW_rows_ind) c (by
      ext j
      have hj := congrFun hc_mul j
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm] using hj)
    exact hc_ne (funext hlin)
  let d : Fin m → ℕ := fun b => (P.coeff (ell b)).natDegree
  let dSum : ℕ := ∑ b : Fin m, d b
  let A : Matrix (Fin m) (Fin m) (Polynomial F) := Matrix.of fun a b =>
    (P.coeff (ell b)).comp (Polynomial.X + Polynomial.C (pts (rowIdx a)).1) *
      Polynomial.C (z (rowIdx a) ^ ell b)
  let D : Polynomial F := A.det
  have hshift_deg : ∀ (q : Polynomial F) (t : F),
      (q.comp (Polynomial.X + Polynomial.C t)).natDegree = q.natDegree ∧
      (q.comp (Polynomial.X + Polynomial.C t)).leadingCoeff = q.leadingCoeff := by
    intro q t
    have hdeg1 : (Polynomial.X + Polynomial.C t).natDegree = 1 :=
      Polynomial.natDegree_X_add_C t
    have hlc1 : (Polynomial.X + Polynomial.C t).leadingCoeff = 1 :=
      Polynomial.leadingCoeff_X_add_C t
    constructor
    · rw [Polynomial.natDegree_comp, hdeg1, mul_one]
    · by_cases hq0 : q = 0
      · subst hq0; simp
      · rw [Polynomial.leadingCoeff_comp (by rw [hdeg1]; norm_num), hlc1, one_pow, mul_one]
  have hA_deg : ∀ a b : Fin m, (A a b).natDegree ≤ d b := fun a b => by
    dsimp only [A, Matrix.of_apply, d]
    calc ((P.coeff (ell b)).comp (Polynomial.X + Polynomial.C (pts (rowIdx a)).1) *
            Polynomial.C (z (rowIdx a) ^ ell b)).natDegree
        ≤ ((P.coeff (ell b)).comp (Polynomial.X + Polynomial.C (pts (rowIdx a)).1)).natDegree +
            (Polynomial.C (z (rowIdx a) ^ ell b)).natDegree := Polynomial.natDegree_mul_le
      _ = (P.coeff (ell b)).natDegree := by
            rw [(hshift_deg _ _).1, Polynomial.natDegree_C, add_zero]
  have hA_coeff_top : ∀ a b : Fin m,
      (A a b).coeff (d b) = (P.coeff (ell b)).leadingCoeff * W a b := fun a b => by
    dsimp only [A, W, Matrix.of_apply, d]
    rw [Polynomial.coeff_mul_C]
    have h1 := (hshift_deg (P.coeff (ell b)) (pts (rowIdx a)).1).1
    have h2 := (hshift_deg (P.coeff (ell b)) (pts (rowIdx a)).1).2
    rw [← h1, Polynomial.coeff_natDegree, h2]
  have hprod_coeff : ∀ (s : Finset (Fin m)) (f : Fin m → ℕ) (g : Fin m → Polynomial F),
      (∀ a ∈ s, (g a).natDegree ≤ f a) →
      (∏ a ∈ s, g a).natDegree ≤ ∑ a ∈ s, f a ∧
      (∏ a ∈ s, g a).coeff (∑ a ∈ s, f a) = ∏ a ∈ s, (g a).coeff (f a) := by
    intro s f g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s hnot ih =>
        have ⟨ih_deg, ih_coeff⟩ := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
        have ha_deg := hg a (Finset.mem_insert_self a s)
        rw [Finset.prod_insert hnot, Finset.sum_insert hnot, Finset.prod_insert hnot]
        constructor
        · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ha_deg ih_deg)
        · rw [Polynomial.coeff_mul]
          have hmem : (f a, ∑ x ∈ s, f x) ∈ Finset.antidiagonal (f a + ∑ x ∈ s, f x) :=
            Finset.mem_antidiagonal.mpr rfl
          rw [Finset.sum_eq_single (f a, ∑ x ∈ s, f x)]
          · rw [ih_coeff]
          · intro pq hpq hne
            have hsum := Finset.mem_antidiagonal.mp hpq
            by_cases hp : f a < pq.1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha_deg hp), zero_mul]
            · have hq : ∑ x ∈ s, f x < pq.2 := by
                by_contra hqle
                exact hne (Prod.ext (by omega) (by omega))
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih_deg hq), mul_zero]
          · intro h; exact False.elim (h hmem)
  have hD_deg : D.natDegree ≤ dSum := by
    dsimp only [D]
    rw [Matrix.det_apply]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun σ _ => ?_)
    have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, A (σ i) i).natDegree ≤
        (∏ i : Fin m, A (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp
    refine le_trans hsmul ?_
    exact (hprod_coeff Finset.univ d (fun i => A (σ i) i) (fun i _ => hA_deg (σ i) i)).1
  have hD_top : D.coeff dSum = (∏ b : Fin m, (P.coeff (ell b)).leadingCoeff) * W.det := by
    dsimp only [D]
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcoeff_prod := (hprod_coeff Finset.univ d (fun i => A (σ i) i)
      (fun i _ => hA_deg (σ i) i)).2
    have hprod_split :
        ∏ i : Fin m, (A (σ i) i).coeff (d i) =
          (∏ b : Fin m, (P.coeff (ell b)).leadingCoeff) * ∏ i : Fin m, W (σ i) i := by
      simp_rw [hA_coeff_top]
      rw [Finset.prod_mul_distrib]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1, Units.smul_def, Units.smul_def, Units.val_one, one_zsmul, one_zsmul]
      exact hcoeff_prod.trans hprod_split
    · rw [hm1, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one, neg_zsmul, neg_zsmul,
        one_zsmul, one_zsmul, Polynomial.coeff_neg, mul_neg]
      rw [hcoeff_prod, hprod_split]
  have hD_ne : D ≠ 0 := by
    intro h0
    have htop := hD_top
    rw [h0, Polynomial.coeff_zero] at htop
    have hlc_ne : ∏ b : Fin m, (P.coeff (ell b)).leadingCoeff ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ => Polynomial.leadingCoeff_ne_zero.mpr (hell_ne b)
    exact mul_ne_zero hlc_ne hW_det_ne htop.symm
  have hD_deg_bound : D.natDegree ≤ (K - 1) * L := by
    have h1 : dSum ≤ m * (K - 1) := by
      dsimp only [dSum]
      calc ∑ b : Fin m, d b ≤ ∑ _b : Fin m, (K - 1) :=
            Finset.sum_le_sum fun b _ => Nat.le_sub_one_of_lt (hdegX (ell b))
        _ = m * (K - 1) := by simp
    have h2 : m * (K - 1) ≤ (K - 1) * L := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (K - 1) hm_leL
    exact le_trans hD_deg (le_trans h1 h2)
  have hroots : S2.image Prod.fst ⊆ D.roots.toFinset := by
    intro u hu
    obtain ⟨p2, hp2S2, rfl⟩ := Finset.mem_image.mp hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
    have hev_det : D.eval p2.1 = (A.map (Polynomial.evalRingHom p2.1)).det := by
      dsimp only [D]
      exact RingHom.map_det (Polynomial.evalRingHom p2.1) A
    rw [hev_det]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun b : Fin m => p2.2 ^ ell b, ?_, ?_⟩
    · intro hv0
      have h0 : p2.2 ^ ell ⟨0, hm_pos⟩ = 0 := congrFun hv0 ⟨0, hm_pos⟩
      exact pow_ne_zero _ (hS2_y_ne p2 hp2S2) h0
    · ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Polynomial.coe_evalRingHom,
        A, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Pi.zero_apply]
      have hvan_a := hvan (pts (rowIdx a)) (hpts_mem (rowIdx a)) p2 hp2S2
      rw [Polynomial.eval_eq_sum_range' (n := L) (by
        by_cases hm0 : P.map (Polynomial.evalRingHom ((pts (rowIdx a)).1 + p2.1)) = 0
        · simp [hm0]
          exact lt_of_lt_of_le hm_pos hm_leL
        · rw [Polynomial.natDegree_lt_iff_degree_lt hm0]
          by_contra hge
          have hle : (L : WithBot ℕ) ≤ (P.map (Polynomial.evalRingHom ((pts (rowIdx a)).1 + p2.1))).degree :=
            le_of_not_gt hge
          have hnd : L ≤ (P.map (Polynomial.evalRingHom ((pts (rowIdx a)).1 + p2.1))).natDegree := by
            rw [Polynomial.degree_eq_natDegree hm0] at hle
            exact WithBot.coe_le_coe.mp hle
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr hm0
          rw [Polynomial.leadingCoeff, Polynomial.coeff_map, hdegY _ hnd, map_zero] at hlc
          exact hlc rfl)] at hvan_a
      rw [← hvan_a]
      symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun ℓ => P.coeff ℓ ≠ 0) (Finset.range L))]
      · change ∑ ℓ ∈ I,
          (P.map (Polynomial.evalRingHom ((pts (rowIdx a)).1 + p2.1))).coeff ℓ *
            ((pts (rowIdx a)).2 * p2.2) ^ ℓ = _
        rw [← Finset.sum_coe_sort I (fun ℓ =>
          (P.map (Polynomial.evalRingHom ((pts (rowIdx a)).1 + p2.1))).coeff ℓ *
            ((pts (rowIdx a)).2 * p2.2) ^ ℓ)]
        rw [← Equiv.sum_comp colIdx (fun ℓ : I =>
          (P.map (Polynomial.evalRingHom ((pts (rowIdx a)).1 + p2.1))).coeff ℓ.val *
            ((pts (rowIdx a)).2 * p2.2) ^ ℓ.val)]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ell, z, mul_pow]
        rw [add_comm (pts (rowIdx a)).1 p2.1]
        ring
      · intro ℓ hℓ hnot
        have hc0 : P.coeff ℓ = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hℓ, hne⟩)
        simp [Polynomial.coeff_map, hc0]
  have hcard_le : (S2.image Prod.fst).card ≤ (K - 1) * L := by
    calc (S2.image Prod.fst).card
        ≤ D.roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' D
      _ ≤ (K - 1) * L := hD_deg_bound
  omega

/-- Coordinate `π`-adic valuation `v_π(∑_{j < e} z_j π^j) = min_{j : z_j ≠ 0} (e * v_p(z_j) + j)`
for nonzero elements of a degree-`e` totally ramified Eisenstein ring over `ℤ_p`,
evaluated via `v_p(z) = Nat.factorization z.natAbs p`. -/
def eisensteinCoordVal (p e : ℕ) (z : Fin e → ℤ) : ℕ :=
  ((Finset.univ.filter (fun j : Fin e => z j ≠ 0)).image
    (fun j => e * (z j).natAbs.factorization p + j.val)).min.getD 0

/-- **Ramified Vandermonde Valuation Counterexample:**
At `p = 2, e = 4`, the three nodes `z_0 = 0`, `z_1 = 1`, `z_2 = π` in `ℤ_2[π]`
have pairwise differences `1 - 0 = (1, 0, 0, 0)`, `π - 0 = (0, 1, 0, 0)`, and
`π - 1 = (-1, 1, 0, 0)`, giving total Vandermonde valuation `0 + 1 + 0 = 1 < 4 = 4 * v_2(0! 1! 2!)`,
refuting naive multiplication of the rational factorial Vandermonde bound by `e`. -/
theorem ramified_vandermonde_counterexample :
    eisensteinCoordVal 2 4 ![1, 0, 0, 0] +
      eisensteinCoordVal 2 4 ![0, 1, 0, 0] +
      eisensteinCoordVal 2 4 ![-1, 1, 0, 0] = 1 ∧
    1 < 4 * ((Nat.factorial 0).factorization 2 +
      (Nat.factorial 1).factorization 2 +
      (Nat.factorial 2).factorization 2) := by
  have hf1 : (1 : ℕ).factorization 2 = 0 := by simp
  have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have hv1 : eisensteinCoordVal 2 4 ![1, 0, 0, 0] = 0 := by
    unfold eisensteinCoordVal
    have hfilt : Finset.univ.filter (fun j : Fin 4 => (![1, 0, 0, 0] : Fin 4 → ℤ) j ≠ 0) = {0} := by
      decide
    rw [hfilt, Finset.image_singleton]
    simp; rfl
  have hv2 : eisensteinCoordVal 2 4 ![0, 1, 0, 0] = 1 := by
    unfold eisensteinCoordVal
    have hfilt : Finset.univ.filter (fun j : Fin 4 => (![0, 1, 0, 0] : Fin 4 → ℤ) j ≠ 0) = {1} := by
      decide
    rw [hfilt, Finset.image_singleton]
    simp; rfl
  have hv3 : eisensteinCoordVal 2 4 ![-1, 1, 0, 0] = 0 := by
    unfold eisensteinCoordVal
    have hfilt : Finset.univ.filter (fun j : Fin 4 => (![-1, 1, 0, 0] : Fin 4 → ℤ) j ≠ 0) = {0, 1} := by
      decide
    rw [hfilt, Finset.image_insert, Finset.image_singleton]
    simp; rfl
  rw [hv1, hv2, hv3]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, hf1, hf2]
  norm_num

end Max.Hypotheses.Diophantine.BivariateZeroLemma
