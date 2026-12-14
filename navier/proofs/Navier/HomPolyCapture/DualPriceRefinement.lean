/-
  Navier.HomPolyCapture.DualPriceRefinement

  End-to-end refinement of the Charon/Aeneas-extracted dual-price linear functional
  certificate verifier `hom_poly.kernel.check_dual_price_bound`, plus the exact
  LP weak-duality corollary over `ℕ` and `ℚ` bounding any box-constrained,
  L^1-radius-constrained nonnegative primal vector (including an arbitrary tail).

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.ArithRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement

namespace Navier.HomPolyCapture.DualPriceRefinement

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem slice_index_usize_eq {α : Type} (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  have hspec := Slice.index_usize_spec s i (by simpa [Slice.length] using hi)
  obtain ⟨x, hcall, hval⟩ := spec_imp_exists hspec
  rw [hcall]
  exact congrArg ok (by simpa using hval)

/-- Positional 256-bit value of slice element `k` (0 when out of range). -/
def sliceMag4Val (s : Slice (Array U64 4#usize)) (k : ℕ) : ℕ :=
  match s.val[k]? with
  | some a => mag4Val a
  | none => 0

theorem sliceMag4Val_eq_getElem (s : Slice (Array U64 4#usize)) {k : ℕ}
    (hk : k < s.val.length) :
    sliceMag4Val s k = mag4Val (s.val[k]'hk) := by
  unfold sliceMag4Val
  rw [List.getElem?_eq_getElem hk]

/-- Prefix dual excess sum `∑_{k < m} (f_k - y)_+ * cap_k` in `ℕ`. -/
def dualExcessPrefix (y : Array U64 4#usize)
    (f_weights caps : Slice (Array U64 4#usize)) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, (sliceMag4Val f_weights k - mag4Val y) * sliceMag4Val caps k

theorem dualExcessPrefix_succ (y : Array U64 4#usize)
    (f_weights caps : Slice (Array U64 4#usize)) (m : ℕ) :
    dualExcessPrefix y f_weights caps (m + 1) =
      dualExcessPrefix y f_weights caps m +
        (sliceMag4Val f_weights m - mag4Val y) * sliceMag4Val caps m := by
  unfold dualExcessPrefix
  rw [Finset.sum_range_succ]

/-- Exact total refinement of `hom_poly.kernel.check_dual_price_bound_loop`. -/
theorem check_dual_price_bound_loop_spec
    (y : Array U64 4#usize)
    (f_weights caps : Slice (Array U64 4#usize))
    (tol_scaled init_total : hom_poly.kernel.U512)
    (hlen : f_weights.val.length = caps.val.length)
    (hinit : u512Val init_total.limbs ≤ u512Val tol_scaled.limbs) :
    hom_poly.kernel.check_dual_price_bound_loop y f_weights caps tol_scaled init_total true 0#usize
      ⦃ ok_out =>
        ok_out = true →
          u512Val init_total.limbs + dualExcessPrefix y f_weights caps f_weights.val.length ≤
            u512Val tol_scaled.limbs ⦄ := by
  unfold hom_poly.kernel.check_dual_price_bound_loop
  have hflen_le : f_weights.val.length ≤ Usize.max := by
    have := f_weights.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, idx) : hom_poly.kernel.U512 × Bool × Usize) =>
      f_weights.val.length - idx.val)
    (inv := fun ((total, ok_cur, idx) : hom_poly.kernel.U512 × Bool × Usize) =>
      idx.val ≤ f_weights.val.length ∧
      (ok_cur = true →
        u512Val total.limbs =
          u512Val init_total.limbs + dualExcessPrefix y f_weights caps idx.val ∧
        u512Val total.limbs ≤ u512Val tol_scaled.limbs))
    (post := fun ok_out =>
      ok_out = true →
        u512Val init_total.limbs + dualExcessPrefix y f_weights caps f_weights.val.length ≤
          u512Val tol_scaled.limbs)
    _ (init_total, true, 0#usize) ?_ ?_
  · rintro ⟨total, ok_cur, idx⟩ ⟨hidx_le, hinv⟩
    unfold hom_poly.kernel.check_dual_price_bound_loop.body
    dsimp only
    have hlen_val : (Slice.len f_weights).val = f_weights.val.length := by
      simp [Slice.len]
    by_cases hlt : idx < Slice.len f_weights
    · rw [if_pos hlt]
      have hidx_lt : idx.val < f_weights.val.length := by
        have := (UScalar.lt_equiv _ _).mp hlt
        omega
      cases ok_cur with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        obtain ⟨htot_eq, htot_le⟩ := hinv rfl
        rw [slice_index_usize_eq f_weights idx hidx_lt, bind_tc_ok]
        set fk := f_weights.val[idx.val]'hidx_lt
        have hfk_eq : sliceMag4Val f_weights idx.val = mag4Val fk :=
          sliceMag4Val_eq_getElem f_weights hidx_lt
        obtain ⟨cmp1, hcmp1_call, hcmp1_spec⟩ := spec_imp_exists (cmp_mag4_spec fk y)
        rw [hcmp1_call, bind_tc_ok]
        have hnext := usize_add_one_spec idx (by omega)
        obtain ⟨idx1, hidx1_call, hidx1_val⟩ := spec_imp_exists hnext
        by_cases hgt1 : cmp1 > 0#i8
        · rw [if_pos hgt1]
          have hfk_gt : mag4Val y < mag4Val fk := by
            have hc1 : cmp1.val = 1 := by
              have hlt1 : (0#i8).val < cmp1.val := by scalar_tac
              have h0 : (0#i8).val = 0 := rfl
              have hle1 : cmp1.val = -1 ∨ cmp1.val = 0 ∨ cmp1.val = 1 := by
                rcases lt_trichotomy (mag4Val fk) (mag4Val y) with h | h | h
                · exact Or.inl (hcmp1_spec.1.mpr h)
                · exact Or.inr (Or.inl (hcmp1_spec.2.1.mpr h))
                · exact Or.inr (Or.inr (hcmp1_spec.2.2.mpr h))
              omega
            exact hcmp1_spec.2.2.mp hc1
          obtain ⟨excess, hex_call, hex_eq⟩ :=
            spec_imp_exists (sub_mag4_ge_spec fk y (le_of_lt hfk_gt))
          rw [hex_call, bind_tc_ok]
          rw [slice_index_usize_eq caps idx (by omega), bind_tc_ok]
          set capk := caps.val[idx.val]'(by omega)
          have hcap_eq : sliceMag4Val caps idx.val = mag4Val capk :=
            sliceMag4Val_eq_getElem caps (by omega)
          obtain ⟨prod, hprod_call, hprod_eq⟩ := spec_imp_exists (mul_mag4_full_spec excess capk)
          rw [hprod_call, bind_tc_ok]
          obtain ⟨oadd, hadd_call, hadd_spec⟩ :=
            spec_imp_exists (u512_add_spec total { limbs := prod })
          rw [hadd_call, bind_tc_ok]
          cases oadd with
          | none =>
            dsimp only
            rw [bind_tc_ok]
            change (do let idx1 ← idx + 1#usize; ok (cont (total, false, idx1))) ⦃ _ ⦄
            rw [hidx1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | some sum =>
            dsimp only
            have hsum_eq : u512Val sum.limbs = u512Val total.limbs + u512Val prod :=
              hadd_spec
            obtain ⟨cmp2, hcmp2_call, hcmp2_spec⟩ :=
              spec_imp_exists (u512_cmp_spec sum tol_scaled)
            rw [hcmp2_call, bind_tc_ok]
            by_cases hgt2 : cmp2 > 0#i8
            · rw [if_pos hgt2, bind_tc_ok]
              change (do let idx1 ← idx + 1#usize; ok (cont (total, false, idx1))) ⦃ _ ⦄
              rw [hidx1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
            · rw [if_neg hgt2, bind_tc_ok]
              change (do let idx1 ← idx + 1#usize; ok (cont (sum, true, idx1))) ⦃ _ ⦄
              rw [hidx1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              have hsum_le : u512Val sum.limbs ≤ u512Val tol_scaled.limbs := by
                by_contra hnot
                push Not at hnot
                have hc2 : cmp2.val = 1 := hcmp2_spec.2.2.mpr hnot
                apply hgt2; scalar_tac
              have hex_sub : mag4Val excess = mag4Val fk - mag4Val y := by omega
              refine ⟨⟨by omega, fun _ => ⟨?_, hsum_le⟩⟩, by omega⟩
              rw [hidx1_val, dualExcessPrefix_succ, hfk_eq, hcap_eq, hsum_eq, htot_eq, hprod_eq,
                hex_sub]
              ring
        · rw [if_neg hgt1, bind_tc_ok]
          change (do let idx1 ← idx + 1#usize; ok (cont (total, true, idx1))) ⦃ _ ⦄
          rw [hidx1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          have hfk_le : mag4Val fk ≤ mag4Val y := by
            by_contra hnot
            push Not at hnot
            have hc1 : cmp1.val = 1 := hcmp1_spec.2.2.mpr hnot
            apply hgt1; scalar_tac
          have hsub0 : mag4Val fk - mag4Val y = 0 := Nat.sub_eq_zero_of_le hfk_le
          refine ⟨⟨by omega, fun _ => ⟨?_, htot_le⟩⟩, by omega⟩
          rw [hidx1_val, dualExcessPrefix_succ, hfk_eq, hsub0, zero_mul, add_zero, htot_eq]
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hidx_eq : idx.val = f_weights.val.length := by
        have hnot : ¬ idx.val < (Slice.len f_weights).val :=
          fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok_cur
      obtain ⟨htot_eq, htot_le⟩ := hinv hok_cur
      rw [hidx_eq] at htot_eq
      rw [← htot_eq]
      exact htot_le
  · refine ⟨by scalar_tac, fun _ => ⟨?_, hinit⟩⟩
    have h0 : (0#usize).val = 0 := by scalar_tac
    simp [h0, dualExcessPrefix]

/-- End-to-end Rust-to-`ℕ` soundness theorem for `hom_poly.kernel.check_dual_price_bound`:
    whenever the extracted Rust verifier returns `HomStatus.Ok`, the slice lengths match,
    `tail_sup ≤ y`, and `y * radius + ∑ (f_k - y)_+ * cap_k ≤ tol_scaled`. -/
theorem check_dual_price_bound_sound_end_to_end
    (y tail_sup radius : Array U64 4#usize)
    (f_weights caps : Slice (Array U64 4#usize))
    (tol_scaled : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.check_dual_price_bound y tail_sup radius f_weights caps tol_scaled =
      ok hom_poly.kernel.HomStatus.Ok) :
    f_weights.val.length = caps.val.length ∧
    mag4Val tail_sup ≤ mag4Val y ∧
    mag4Val y * mag4Val radius + dualExcessPrefix y f_weights caps f_weights.val.length ≤
      u512Val tol_scaled.limbs := by
  unfold hom_poly.kernel.check_dual_price_bound at hok
  dsimp only at hok
  by_cases hne : Slice.len f_weights != Slice.len caps
  · rw [if_pos hne] at hok; cases hok
  rw [if_neg hne] at hok
  have hlen : f_weights.val.length = caps.val.length := by
    simpa using hne
  obtain ⟨c2, hc2_call, hc2_spec⟩ := spec_imp_exists (cmp_mag4_spec y tail_sup)
  rw [hc2_call, bind_tc_ok] at hok
  by_cases hlt2 : c2 < 0#i8
  · rw [if_pos hlt2] at hok; cases hok
  rw [if_neg hlt2] at hok
  have htail : mag4Val tail_sup ≤ mag4Val y := by
    by_contra hnot
    push Not at hnot
    have hn : c2.val = -1 := hc2_spec.1.mpr hnot
    apply hlt2; scalar_tac
  obtain ⟨a, ha_call, ha_val⟩ := spec_imp_exists (mul_mag4_full_spec y radius)
  rw [ha_call, bind_tc_ok] at hok
  obtain ⟨c3, hc3_call, hc3_spec⟩ := spec_imp_exists (u512_cmp_spec { limbs := a } tol_scaled)
  rw [hc3_call, bind_tc_ok] at hok
  by_cases hgt3 : c3 > 0#i8
  · rw [if_pos hgt3] at hok; cases hok
  rw [if_neg hgt3] at hok
  have hinit_le : u512Val a ≤ u512Val tol_scaled.limbs := by
    by_contra hnot
    push Not at hnot
    have hp : c3.val = 1 := hc3_spec.2.2.mpr hnot
    apply hgt3; scalar_tac
  obtain ⟨ok1, hloop_call, hloop_post⟩ :=
    spec_imp_exists (check_dual_price_bound_loop_spec y f_weights caps tol_scaled { limbs := a } hlen hinit_le)
  rw [hloop_call, bind_tc_ok] at hok
  cases ok1 with
  | false => cases hok
  | true =>
    have hbound := hloop_post rfl
    rw [ha_val] at hbound
    exact ⟨hlen, htail, hbound⟩

/-- Exact LP weak-duality corollary over `ℕ` for `hom_poly.kernel.check_dual_price_bound`:
    for ANY nonnegative finite-mode vector `x : ℕ → ℕ` and tail mass `x_tail : ℕ`
    satisfying per-mode box bounds `x k ≤ cap_k` and total `L^1` budget
    `(∑_{k < n} x k) + x_tail ≤ radius`, the weighted linear functional is bounded by
    `tol_scaled`. -/
theorem check_dual_price_bound_weak_duality_nat
    (y tail_sup radius : Array U64 4#usize)
    (f_weights caps : Slice (Array U64 4#usize))
    (tol_scaled : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.check_dual_price_bound y tail_sup radius f_weights caps tol_scaled =
      ok hom_poly.kernel.HomStatus.Ok)
    (x : ℕ → ℕ) (x_tail : ℕ)
    (hbox : ∀ k < f_weights.val.length, x k ≤ sliceMag4Val caps k)
    (hl1 : (∑ k ∈ Finset.range f_weights.val.length, x k) + x_tail ≤ mag4Val radius) :
    (∑ k ∈ Finset.range f_weights.val.length, sliceMag4Val f_weights k * x k) +
      mag4Val tail_sup * x_tail ≤ u512Val tol_scaled.limbs := by
  obtain ⟨_, htail, hdual⟩ :=
    check_dual_price_bound_sound_end_to_end y tail_sup radius f_weights caps tol_scaled hok
  have hterm : ∀ k ∈ Finset.range f_weights.val.length,
      sliceMag4Val f_weights k * x k ≤
        mag4Val y * x k + (sliceMag4Val f_weights k - mag4Val y) * sliceMag4Val caps k := by
    intro k hk
    have hk_lt : k < f_weights.val.length := Finset.mem_range.mp hk
    have hfk_le : sliceMag4Val f_weights k ≤ mag4Val y + (sliceMag4Val f_weights k - mag4Val y) := by
      omega
    have hmul1 : sliceMag4Val f_weights k * x k ≤
        (mag4Val y + (sliceMag4Val f_weights k - mag4Val y)) * x k :=
      Nat.mul_le_mul_right _ hfk_le
    have hmul2 : (sliceMag4Val f_weights k - mag4Val y) * x k ≤
        (sliceMag4Val f_weights k - mag4Val y) * sliceMag4Val caps k :=
      Nat.mul_le_mul_left _ (hbox k hk_lt)
    rw [add_mul] at hmul1
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htail_mul : mag4Val tail_sup * x_tail ≤ mag4Val y * x_tail :=
    Nat.mul_le_mul_right _ htail
  have hl1_mul :
      mag4Val y * (∑ k ∈ Finset.range f_weights.val.length, x k) + mag4Val y * x_tail ≤
        mag4Val y * mag4Val radius := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ hl1
  unfold dualExcessPrefix at hdual
  omega

/-- Exact LP weak-duality corollary over `ℚ` for `hom_poly.kernel.check_dual_price_bound`:
    for ANY nonnegative rational finite-mode vector `x : ℕ → ℚ` and tail mass `x_tail : ℚ`
    satisfying per-mode box bounds `x k ≤ cap_k` and total `L^1` budget
    `(∑_{k < n} x k) + x_tail ≤ radius`, the weighted linear functional is bounded by
    `tol_scaled` over `ℚ`. -/
theorem check_dual_price_bound_weak_duality_rat
    (y tail_sup radius : Array U64 4#usize)
    (f_weights caps : Slice (Array U64 4#usize))
    (tol_scaled : hom_poly.kernel.U512)
    (hok : hom_poly.kernel.check_dual_price_bound y tail_sup radius f_weights caps tol_scaled =
      ok hom_poly.kernel.HomStatus.Ok)
    (x : ℕ → ℚ) (x_tail : ℚ)
    (hx_nn : ∀ k < f_weights.val.length, 0 ≤ x k)
    (hxt_nn : 0 ≤ x_tail)
    (hbox : ∀ k < f_weights.val.length, x k ≤ (sliceMag4Val caps k : ℚ))
    (hl1 : (∑ k ∈ Finset.range f_weights.val.length, x k) + x_tail ≤ (mag4Val radius : ℚ)) :
    (∑ k ∈ Finset.range f_weights.val.length, (sliceMag4Val f_weights k : ℚ) * x k) +
      (mag4Val tail_sup : ℚ) * x_tail ≤ (u512Val tol_scaled.limbs : ℚ) := by
  obtain ⟨_, htail, hdual⟩ :=
    check_dual_price_bound_sound_end_to_end y tail_sup radius f_weights caps tol_scaled hok
  have hterm : ∀ k ∈ Finset.range f_weights.val.length,
      (sliceMag4Val f_weights k : ℚ) * x k ≤
        (mag4Val y : ℚ) * x k +
          ((sliceMag4Val f_weights k - mag4Val y : ℕ) : ℚ) * (sliceMag4Val caps k : ℚ) := by
    intro k hk
    have hk_lt : k < f_weights.val.length := Finset.mem_range.mp hk
    have hfk_nat : sliceMag4Val f_weights k ≤ mag4Val y + (sliceMag4Val f_weights k - mag4Val y) := by
      omega
    have hfk_q :
        (sliceMag4Val f_weights k : ℚ) ≤
          (mag4Val y : ℚ) + ((sliceMag4Val f_weights k - mag4Val y : ℕ) : ℚ) := by
      exact_mod_cast hfk_nat
    have hmul1 :
        (sliceMag4Val f_weights k : ℚ) * x k ≤
          ((mag4Val y : ℚ) + ((sliceMag4Val f_weights k - mag4Val y : ℕ) : ℚ)) * x k :=
      mul_le_mul_of_nonneg_right hfk_q (hx_nn k hk_lt)
    have hmul2 :
        ((sliceMag4Val f_weights k - mag4Val y : ℕ) : ℚ) * x k ≤
          ((sliceMag4Val f_weights k - mag4Val y : ℕ) : ℚ) * (sliceMag4Val caps k : ℚ) :=
      mul_le_mul_of_nonneg_left (hbox k hk_lt) (Nat.cast_nonneg _)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htail_q : (mag4Val tail_sup : ℚ) ≤ (mag4Val y : ℚ) := by exact_mod_cast htail
  have htail_mul : (mag4Val tail_sup : ℚ) * x_tail ≤ (mag4Val y : ℚ) * x_tail :=
    mul_le_mul_of_nonneg_right htail_q hxt_nn
  have hl1_mul :
      (mag4Val y : ℚ) * (∑ k ∈ Finset.range f_weights.val.length, x k) +
          (mag4Val y : ℚ) * x_tail ≤
        (mag4Val y : ℚ) * (mag4Val radius : ℚ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg _)
  unfold dualExcessPrefix at hdual
  have hdual_q :
      (mag4Val y : ℚ) * (mag4Val radius : ℚ) +
          ∑ k ∈ Finset.range f_weights.val.length,
            ((sliceMag4Val f_weights k - mag4Val y : ℕ) : ℚ) * (sliceMag4Val caps k : ℚ) ≤
        (u512Val tol_scaled.limbs : ℚ) := by
    exact_mod_cast hdual
  linarith

end Navier.HomPolyCapture.DualPriceRefinement
