/-
  Navier.HomPolyCapture.ElevateRefinement

  End-to-end refinement of the Charon/Aeneas-extracted homogeneous Bernstein
  one-step degree elevation kernel `hom_poly.kernel.hom_elevate_one`, bridging
  directly to `Soundness.homEval_elevate_one_eq` to prove exact polynomial
  evaluation preservation over `ℝ` for every `u : ℝ`.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.ArithRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement

namespace Navier.HomPolyCapture.ElevateRefinement

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem usize_sub_one_spec (i : Usize) (h : 1 ≤ i.val) :
    i - 1#usize ⦃ i1 => i1.val = i.val - 1 ⦄ := by
  have h1 := Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

/-- Coefficient slot `k` of a 33-element `I256` array (or `I256_ZERO` out of range). -/
def coeffAt (a : Array hom_poly.kernel.I256 33#usize) (k : ℕ) : hom_poly.kernel.I256 :=
  (a.val[k]?).getD hom_poly.kernel.I256_ZERO

theorem coeffAt_eq_getElem (a : Array hom_poly.kernel.I256 33#usize) {k : ℕ}
    (hk : k < a.val.length) :
    coeffAt a k = a.val[k]'hk := by
  unfold coeffAt
  simp [List.getElem?_eq_getElem hk]

theorem coeffAt_set_same (a a' : Array hom_poly.kernel.I256 33#usize) {k : ℕ}
    {v : hom_poly.kernel.I256} (hk : k < a.val.length) (hset : a'.val = a.val.set k v) :
    coeffAt a' k = v := by
  have hk' : k < a'.val.length := by rw [hset, List.length_set]; exact hk
  rw [coeffAt_eq_getElem a' hk']
  simp [hset]

theorem coeffAt_set_ne (a a' : Array hom_poly.kernel.I256 33#usize) {k j : ℕ}
    {v : hom_poly.kernel.I256} (hne : j ≠ k) (hset : a'.val = a.val.set k v) :
    coeffAt a' j = coeffAt a j := by
  by_cases hj : j < a.val.length
  · have hj' : j < a'.val.length := by rw [hset, List.length_set]; exact hj
    rw [coeffAt_eq_getElem a' hj', coeffAt_eq_getElem a hj]
    simp [hset, hne.symm]
  · have hj' : ¬ j < a'.val.length := by rw [hset, List.length_set]; exact hj
    unfold coeffAt
    simp [List.getElem?_eq_none (Nat.not_lt.mp hj), List.getElem?_eq_none (Nat.not_lt.mp hj')]

/-- Exact total refinement of `hom_poly.kernel.hom_elevate_one_loop`. -/
theorem hom_elevate_one_loop_spec
    (m : Usize) (hm : m.val < 32)
    (src init : Array hom_poly.kernel.I256 33#usize)
    (hsrc_can : ∀ j < 33, i256Canonical (coeffAt src j))
    (hinit0 : coeffAt init 0 = coeffAt src 0)
    (hinit_rest : ∀ j, 1 ≤ j → j < 33 → coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_elevate_one_loop m src init hom_poly.kernel.HomStatus.Ok 1#usize
      ⦃ out =>
        out.2 = hom_poly.kernel.HomStatus.Ok →
          coeffAt out.1 0 = coeffAt src 0 ∧
          (∀ j, 1 ≤ j → j ≤ m.val →
            i256Canonical (coeffAt out.1 j) ∧
            i256Val (coeffAt out.1 j) = i256Val (coeffAt src j) + i256Val (coeffAt src (j - 1))) ∧
          (∀ j, m.val + 1 ≤ j → j < 33 → coeffAt out.1 j = hom_poly.kernel.I256_ZERO) ⦄ := by
  unfold hom_poly.kernel.hom_elevate_one_loop
  have hlens : src.val.length = 33 := by have := src.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, k) : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize) =>
      m.val + 1 - k.val)
    (inv := fun ((cur, st, k) : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus × Usize) =>
      1 ≤ k.val ∧ k.val ≤ m.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        coeffAt cur 0 = coeffAt src 0 ∧
        (∀ j, 1 ≤ j → j < k.val →
          i256Canonical (coeffAt cur j) ∧
          i256Val (coeffAt cur j) = i256Val (coeffAt src j) + i256Val (coeffAt src (j - 1))) ∧
        (∀ j, k.val ≤ j → j < 33 → coeffAt cur j = hom_poly.kernel.I256_ZERO)))
    (post := fun (out : Array hom_poly.kernel.I256 33#usize × hom_poly.kernel.HomStatus) =>
      out.2 = hom_poly.kernel.HomStatus.Ok →
        coeffAt out.1 0 = coeffAt src 0 ∧
        (∀ j, 1 ≤ j → j ≤ m.val →
          i256Canonical (coeffAt out.1 j) ∧
          i256Val (coeffAt out.1 j) = i256Val (coeffAt src j) + i256Val (coeffAt src (j - 1))) ∧
        (∀ j, m.val + 1 ≤ j → j < 33 → coeffAt out.1 j = hom_poly.kernel.I256_ZERO))
    _ (init, hom_poly.kernel.HomStatus.Ok, 1#usize) ?_ ?_
  · rintro ⟨cur, st, k⟩ ⟨hk_ge, hk_le, hinv⟩
    unfold hom_poly.kernel.hom_elevate_one_loop.body
    dsimp only
    have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
    by_cases hle : k ≤ m
    · rw [if_pos hle]
      have hk_lem : k.val ≤ m.val := (UScalar.le_equiv _ _).mp hle
      rw [homStatus_eq_ok_spec st, bind_tc_ok]
      have hnext := usize_add_one_spec k (by scalar_tac)
      obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists hnext
      cases hb_val : isHomOk st with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        change (do let k1 ← k + 1#usize; ok (cont (cur, st, k1))) ⦃ _ ⦄
        rw [hk1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hst_ne : st ≠ hom_poly.kernel.HomStatus.Ok := by
          intro heq
          have : isHomOk st = true := (isHomOk_eq_true_iff st).mpr heq
          rw [hb_val] at this
          cases this
        exact ⟨⟨by omega, by omega, fun h => False.elim (hst_ne h)⟩, by omega⟩
      | true =>
        simp only [↓reduceIte]
        have hst_ok : st = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff st).mp hb_val
        obtain ⟨hcur0, hcur_done, hcur_tail⟩ := hinv hst_ok
        rw [array_index_usize_eq src k (by omega), bind_tc_ok]
        set ck := src.val[k.val]'(by omega)
        have hck_eq : coeffAt src k.val = ck := coeffAt_eq_getElem src (by omega)
        obtain ⟨km1, hkm1_call, hkm1_val⟩ := spec_imp_exists (usize_sub_one_spec k hk_ge)
        rw [hkm1_call, bind_tc_ok]
        rw [array_index_usize_eq src km1 (by omega), bind_tc_ok]
        set ckm1 := src.val[km1.val]'(by omega)
        have hckm1_eq : coeffAt src (k.val - 1) = ckm1 := by
          rw [← hkm1_val]; exact coeffAt_eq_getElem src (by omega)
        have hck_can : i256Canonical ck := by rw [← hck_eq]; exact hsrc_can k.val (by omega)
        have hckm1_can : i256Canonical ckm1 := by
          rw [← hckm1_eq]; exact hsrc_can (k.val - 1) (by omega)
        obtain ⟨oadd, hadd_call, hadd_spec⟩ :=
          spec_imp_exists (i256_add_spec ck ckm1)
        rw [hadd_call, bind_tc_ok]
        cases oadd with
        | none =>
          dsimp only
          rw [bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          exact ⟨⟨by omega, by omega, fun h => by cases h⟩, by omega⟩
        | some v =>
          dsimp only
          obtain ⟨_, _, hv_can, hv_val⟩ := hadd_spec
          obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur k v (by omega)
          rw [hupd_call, bind_tc_ok, bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (cur1, st, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, by omega, fun _ => ⟨?_, ?_, ?_⟩⟩, by omega⟩
          · rw [coeffAt_set_ne cur cur1 (by omega) hupd_set]; exact hcur0
          · intro j hj1 hjk1
            by_cases hjeq : j = k.val
            · subst hjeq
              rw [coeffAt_set_same cur cur1 (by omega) hupd_set, hck_eq, hckm1_eq]
              exact ⟨hv_can, hv_val⟩
            · rw [coeffAt_set_ne cur cur1 hjeq hupd_set]
              exact hcur_done j hj1 (by omega)
          · intro j hjk1 hj33
            rw [coeffAt_set_ne cur cur1 (by omega) hupd_set]
            exact hcur_tail j (by omega) hj33
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_eq : k.val = m.val + 1 := by
        have : ¬ k.val ≤ m.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨h0, hdone, htail⟩ := hinv hok
      refine ⟨h0, ?_, ?_⟩
      · intro j hj1 hjm
        exact hdone j hj1 (by omega)
      · intro j hjm1 hj33
        exact htail j (by omega) hj33
  · refine ⟨by scalar_tac, by scalar_tac, fun _ => ⟨hinit0, ?_, ?_⟩⟩
    · intro j hj1 hjlt
      have h1 : (1#usize).val = 1 := by scalar_tac
      omega
    · intro j hj1 hj33
      have h1 : (1#usize).val = 1 := by scalar_tac
      exact hinit_rest j (by omega) hj33

/-- Exact coefficient-level refinement of `hom_poly.kernel.hom_elevate_one`. -/
theorem hom_elevate_one_spec
    (p : hom_poly.kernel.HomPoly) (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_elevate_one p = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    p.degree.val < 32 ∧
    res.poly.degree.val = p.degree.val + 1 ∧
    (∀ k < 33, i256Canonical (polyCoeff res.poly k)) ∧
    (∀ k, k ≤ p.degree.val + 1 →
      (i256Val (polyCoeff res.poly k) : ℝ) =
        elevateOne p.degree.val (fun j => (i256Val (polyCoeff p j) : ℝ)) k) := by
  unfold hom_poly.kernel.hom_elevate_one at hcall
  obtain ⟨v_st, hv_call, hv_spec⟩ := spec_imp_exists (validate_hom_poly_spec p)
  rw [hv_call, bind_tc_ok, homStatus_ne_ok_spec v_st, bind_tc_ok] at hcall
  cases hbne_val : isHomOk v_st with
  | false =>
    rw [hbne_val] at hcall
    simp only [Bool.not_false, ↓reduceIte] at hcall
    cases hcall
    have hv_ne : v_st ≠ hom_poly.kernel.HomStatus.Ok := by
      intro heq
      have hok_true : isHomOk v_st = true := (isHomOk_eq_true_iff v_st).mpr heq
      rw [hbne_val] at hok_true
      cases hok_true
    exact False.elim (hv_ne hok)
  | true =>
    rw [hbne_val] at hcall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    have hv_ok : v_st = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff v_st).mp hbne_val
    obtain ⟨hdeg_le, hcan_all, _⟩ := hv_spec hv_ok
    by_cases hge : p.degree ≥ hom_poly.kernel.HOM_MAX_DEGREE
    · rw [if_pos hge] at hcall
      cases hcall
      cases hok
    rw [if_neg hge] at hcall
    have hdeg_lt : p.degree.val < 32 := by
      have : ¬ 32 ≤ p.degree.val := fun h => hge ((UScalar.le_equiv _ _).mpr (by
        have h32 : hom_poly.kernel.HOM_MAX_DEGREE.val = 32 := by
          unfold hom_poly.kernel.HOM_MAX_DEGREE; scalar_tac
        omega))
      omega
    obtain ⟨deg1, hdeg1_call, hdeg1_val⟩ := spec_imp_exists (usize_add_one_spec p.degree (by scalar_tac))
    rw [hdeg1_call, bind_tc_ok] at hcall
    have hlenp : p.coeffs.val.length = 33 := by have := p.coeffs.property; scalar_tac
    have hlenz : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
      have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
    rw [array_index_usize_eq p.coeffs 0#usize (by scalar_tac), bind_tc_ok] at hcall
    set c0 := p.coeffs.val[(0#usize).val]'(by scalar_tac)
    have hc0_eq : coeffAt p.coeffs 0 = c0 := by
      rw [coeffAt_eq_getElem p.coeffs (by omega)]
      rfl
    obtain ⟨a0, ha0_call, ha0_set⟩ :=
      array_update_eq hom_poly.kernel.HOM_POLY_ZERO.coeffs 0#usize c0 (by scalar_tac)
    rw [ha0_call, bind_tc_ok] at hcall
    have hsrc_can : ∀ j < 33, i256Canonical (coeffAt p.coeffs j) := by
      intro j hj
      have h := hcan_all j hj
      simpa [polyCoeff, coeffAt] using h
    have ha0_0 : coeffAt a0 0 = coeffAt p.coeffs 0 := by
      have h0 : (0#usize).val = 0 := by scalar_tac
      have hset0 : a0.val = hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.set 0 c0 := by
        simpa [h0] using ha0_set
      rw [coeffAt_set_same _ _ (by omega) hset0, hc0_eq]
    have ha0_rest : ∀ j, 1 ≤ j → j < 33 → coeffAt a0 j = hom_poly.kernel.I256_ZERO := by
      intro j hj1 hj33
      have h0 : (0#usize).val = 0 := by scalar_tac
      have hset0 : a0.val = hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.set 0 c0 := by
        simpa [h0] using ha0_set
      rw [coeffAt_set_ne _ _ (by omega) hset0]
      rw [coeffAt_eq_getElem _ (by omega)]
      have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
          List.replicate 33 hom_poly.kernel.I256_ZERO := by
        unfold hom_poly.kernel.HOM_POLY_ZERO
        rfl
      simp only [hrep, List.getElem_replicate]
    obtain ⟨loop_res, hloop_call, hloop_post⟩ :=
      spec_imp_exists (hom_elevate_one_loop_spec p.degree hdeg_lt p.coeffs a0 hsrc_can ha0_0 ha0_rest)
    rw [hloop_call, bind_tc_ok] at hcall
    obtain ⟨a1, st1⟩ := loop_res
    dsimp only at hcall hloop_post
    change (do
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus st1
          hom_poly.kernel.HomStatus.Ok
      if b1
      then ok { status := st1, poly := hom_poly.kernel.HOM_POLY_ZERO }
      else
        let i2 ← Array.index_usize p.coeffs p.degree
        let i3 ← ok deg1
        let a2 ← Array.update a1 i3 i2
        ok { status := hom_poly.kernel.HomStatus.Ok, poly := { degree := deg1, coeffs := a2 } })
      = ok res at hcall
    rw [homStatus_ne_ok_spec st1, bind_tc_ok] at hcall
    cases hb1_val : isHomOk st1 with
    | false =>
      rw [hb1_val] at hcall
      simp only [Bool.not_false, ↓reduceIte] at hcall
      cases hcall
      have hst_ne : st1 ≠ hom_poly.kernel.HomStatus.Ok := by
        intro heq
        have hok_true : isHomOk st1 = true := (isHomOk_eq_true_iff st1).mpr heq
        rw [hb1_val] at hok_true
        cases hok_true
      exact False.elim (hst_ne hok)
    | true =>
      rw [hb1_val] at hcall
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      have hst_ok : st1 = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff st1).mp hb1_val
      obtain ⟨ha1_0, ha1_mid, ha1_tail⟩ := hloop_post hst_ok
      rw [array_index_usize_eq p.coeffs p.degree (by omega), bind_tc_ok] at hcall
      set cm := p.coeffs.val[p.degree.val]'(by omega)
      have hcm_eq : coeffAt p.coeffs p.degree.val = cm := coeffAt_eq_getElem p.coeffs (by omega)
      rw [bind_tc_ok] at hcall
      have hlena1 : a1.val.length = 33 := by have := a1.property; scalar_tac
      obtain ⟨a2, ha2_call, ha2_set⟩ := array_update_eq a1 deg1 cm (by omega)
      rw [ha2_call, bind_tc_ok] at hcall
      cases hcall
      dsimp only
      have ha2_set' : a2.val = a1.val.set (p.degree.val + 1) cm := by
        simpa [hdeg1_val] using ha2_set
      refine ⟨hdeg_lt, hdeg1_val, ?_, ?_⟩
      · intro k hk
        change i256Canonical (coeffAt a2 k)
        by_cases hk0 : k = 0
        · subst hk0
          rw [coeffAt_set_ne a1 a2 (by omega) ha2_set', ha1_0]
          exact hsrc_can 0 (by omega)
        · by_cases hkm : k ≤ p.degree.val
          · rw [coeffAt_set_ne a1 a2 (by omega) ha2_set']
            exact (ha1_mid k (by omega) hkm).1
          · by_cases hkm1 : k = p.degree.val + 1
            · subst hkm1
              rw [coeffAt_set_same a1 a2 (by omega) ha2_set', ← hcm_eq]
              exact hsrc_can p.degree.val (by omega)
            · rw [coeffAt_set_ne a1 a2 hkm1 ha2_set', ha1_tail k (by omega) hk]
              exact i256_zero_canonical
      · intro k hk
        change (i256Val (coeffAt a2 k) : ℝ) =
          elevateOne p.degree.val (fun j => (i256Val (coeffAt p.coeffs j) : ℝ)) k
        unfold elevateOne
        by_cases hk0 : k = 0
        · subst hk0
          rw [if_pos rfl, coeffAt_set_ne a1 a2 (by omega) ha2_set', ha1_0]
        · rw [if_neg hk0]
          by_cases hkm : k ≤ p.degree.val
          · rw [if_pos hkm, coeffAt_set_ne a1 a2 (by omega) ha2_set']
            have hval := (ha1_mid k (by omega) hkm).2
            rw [hval]
            push_cast
            rfl
          · rw [if_neg hkm]
            have hkm1 : k = p.degree.val + 1 := by omega
            rw [if_pos hkm1, hkm1, coeffAt_set_same a1 a2 (by omega) ha2_set', ← hcm_eq]

/-- End-to-end Rust-to-`ℝ` polynomial preservation theorem for
    `hom_poly.kernel.hom_elevate_one`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    the elevated polynomial has degree `p.degree + 1` and evaluates identically to `p`
    at EVERY real point `u : ℝ` (degree cap `≤ 32` and coefficient canonicality are
    provided by `hom_elevate_one_spec` under the same hypotheses). -/
theorem hom_elevate_one_sound_end_to_end
    (p : hom_poly.kernel.HomPoly) (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_elevate_one p = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok)
    (u : ℝ) :
    res.poly.degree.val = p.degree.val + 1 ∧
    homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u =
      homEval p.degree.val (fun k => (i256Val (polyCoeff p k) : ℝ)) u := by
  obtain ⟨_, hdeg, _, hcoeff⟩ := hom_elevate_one_spec p res hcall hok
  refine ⟨hdeg, ?_⟩
  rw [hdeg]
  have hcongr :
      homEval (p.degree.val + 1) (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u =
        homEval (p.degree.val + 1)
          (elevateOne p.degree.val (fun j => (i256Val (polyCoeff p j) : ℝ))) u := by
    unfold homEval
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ p.degree.val + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only
    rw [hcoeff k hk_le]
  rw [hcongr]
  exact homEval_elevate_one_eq p.degree.val (fun j => (i256Val (polyCoeff p j) : ℝ)) u

end Navier.HomPolyCapture.ElevateRefinement
