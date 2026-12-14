import Mhd.Replay.NativeCtReplayRows

/-! The extracted loops visit each admitted anchor once. -/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.NativeCt.native_ct_replay.kernel
open Mhd.HallReplayRows (Row)
open scoped BigOperators

theorem fill_spec {layout : Layout} (admitted : Admitted layout) (stage : NativeCtStage)
    (weights : Weights) (velocity flux : Slice (Row I16)) (source out : Slice (Row I64))
    (length : out.length = layout.sites.val) {field : NativeCt.Field (Site layout)} {b : ℤ}
    (row : ∀ (q : Site layout) (i : Usize), i.val = (index layout q).val →
      ∃ r, compute_row layout stage weights velocity flux source i = ok r ∧
        decode64 r = field q ∧ WordBound b r) :
    ∃ result, fill layout stage weights velocity flux source out = ok result ∧
      RowsAt result decode64 (WordBound b) field := by
  let idx := denseIndex admitted
  let body (s : Slice (Row I64) × Usize) :=
    fill_loop.body layout stage weights velocity flux source s.1 s.2
  let inv (s : Slice (Row I64) × Usize) :=
    s.1.length = layout.sites.val ∧
      ∀ j : Fin layout.sites.val, j.val < s.2.val →
        ∃ r, s.1.val[j.val]? = some r ∧ decode64 r = field (idx.symm j) ∧ WordBound b r
  have run : loop body (out, 0#usize) ⦃ result => RowsAt result decode64 (WordBound b) field ⦄ := by
    apply loop.spec_decr_nat (fun s => layout.sites.val - s.2.val) inv
    · rintro ⟨buffer, i⟩ ⟨size, prior⟩
      change buffer.length = layout.sites.val at size
      change ∀ j : Fin layout.sites.val, j.val < i.val → ∃ r,
        buffer.val[j.val]? = some r ∧ decode64 r = field (idx.symm j) ∧ WordBound b r at prior
      by_cases inside : i.val < layout.sites.val
      · let j : Fin layout.sites.val := ⟨i.val, inside⟩
        have address : i.val = (index layout (idx.symm j)).val :=
          (congrArg Fin.val (idx.apply_symm_apply j)).symm
        obtain ⟨r, computed, exactValue, bound⟩ := row (idx.symm j) i address
        obtain ⟨next, increment, value⟩ := successor i layout.sites inside
        have inBuffer : i.val < buffer.length := by rwa [size]
        obtain ⟨_, wrote, rfl⟩ := spec_imp_exists (Slice.update_spec buffer i r inBuffer)
        simp only [body, fill_loop.body, UScalar.lt_equiv, inside, if_true, computed, wrote,
          increment, bind_tc_ok, spec_ok]
        change inv (buffer.set i r, next) ∧ layout.sites.val - next.val < layout.sites.val - i.val
        refine ⟨⟨by simpa [Slice.set, Slice.setAtNat] using size, ?_⟩, by rw [value]; omega⟩
        intro k hk
        change k.val < next.val at hk
        by_cases same : k = j
        · subst k
          exact ⟨r, by simp [Slice.set, Slice.setAtNat, inBuffer, j], exactValue, bound⟩
        · have other : k.val ≠ i.val := fun e ↦ same (Fin.ext e)
          obtain ⟨s, got, decoded, bounded⟩ := prior k (by omega)
          refine ⟨s, ?_, decoded, bounded⟩
          simpa [Slice.set, Slice.setAtNat, Ne.symm other] using got
      · simp only [body, fill_loop.body, UScalar.lt_equiv, inside, if_false, spec_ok]
        refine ⟨size.trans admitted.sites, fun q => ?_⟩
        obtain ⟨r, got, value, bound⟩ := prior (idx q) (by have := (idx q).isLt; omega)
        rw [idx.symm_apply_apply] at value
        exact ⟨r, got, value, bound⟩
    · exact ⟨length, fun j no => (Nat.not_lt_zero j.val no).elim⟩
  exact spec_imp_exists run

/-- The ledger fields in the order of the work pairings. -/
def ledgerWord (w : WorkLedger) : Fin 9 → I128 :=
  ![w.ideal_edge_work_numerator, w.ideal_magnetic_work_numerator, w.lorentz_work_numerator,
    w.joule_loss_numerator, w.resistive_magnetic_work_numerator, w.pressure_divergence_work_numerator,
    w.pressure_force_work_numerator, w.viscous_loss_numerator, w.viscous_force_work_numerator]

abbrev WorkVector := Fin 9 → ℤ

def ledgerValues (w : WorkLedger) : WorkVector := fun j ↦ (ledgerWord w j).val

private def ofWords (u : Fin 9 → I128) : WorkLedger :=
  ⟨u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8⟩

private theorem ledgerWord_ofWords (u : Fin 9 → I128) (i : Fin 9) :
    ledgerWord (ofWords u) i = u i := by fin_cases i <;> rfl

private theorem add_work_spec (l r : WorkLedger) {a b : ℤ}
    (lB : ∀ j, |ledgerValues l j| ≤ a) (rB : ∀ j, |ledgerValues r j| ≤ b)
    (fits : a + b ≤ 2 ^ 126) :
    ∃ out, add_work l r = ok out ∧ ∀ j, ledgerValues out j = ledgerValues l j + ledgerValues r j := by
  have each (j : Fin 9) := add_wide (ledgerWord l j) (ledgerWord r j) (lB j) (rB j) fits
  choose row run value bound using each
  refine ⟨ofWords row, ?_, fun j ↦ ?_⟩
  · have step (j : Fin 9) := run j
    simp only [add_work, ← show ledgerWord l 0 = l.ideal_edge_work_numerator from rfl,
      ← show ledgerWord r 0 = r.ideal_edge_work_numerator from rfl,
      ← show ledgerWord l 1 = l.ideal_magnetic_work_numerator from rfl,
      ← show ledgerWord r 1 = r.ideal_magnetic_work_numerator from rfl,
      ← show ledgerWord l 2 = l.lorentz_work_numerator from rfl,
      ← show ledgerWord r 2 = r.lorentz_work_numerator from rfl,
      ← show ledgerWord l 3 = l.joule_loss_numerator from rfl,
      ← show ledgerWord r 3 = r.joule_loss_numerator from rfl,
      ← show ledgerWord l 4 = l.resistive_magnetic_work_numerator from rfl,
      ← show ledgerWord r 4 = r.resistive_magnetic_work_numerator from rfl,
      ← show ledgerWord l 5 = l.pressure_divergence_work_numerator from rfl,
      ← show ledgerWord r 5 = r.pressure_divergence_work_numerator from rfl,
      ← show ledgerWord l 6 = l.pressure_force_work_numerator from rfl,
      ← show ledgerWord r 6 = r.pressure_force_work_numerator from rfl,
      ← show ledgerWord l 7 = l.viscous_loss_numerator from rfl,
      ← show ledgerWord r 7 = r.viscous_loss_numerator from rfl,
      ← show ledgerWord l 8 = l.viscous_force_work_numerator from rfl,
      ← show ledgerWord r 8 = r.viscous_force_work_numerator from rfl,
      step 0, step 1, step 2, step 3, step 4, step 5, step 6, step 7, step 8, bind_tc_ok, ofWords]
  · simpa only [ledgerValues, ledgerWord_ofWords] using value j

private def visited {n : ℕ} (k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < k)

private theorem prefix_next {n : ℕ} (i : Fin n) :
    visited (i.val + 1) = insert i (visited i.val) := by
  ext j
  simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases same : j.val = i.val
    · exact Or.inl (Fin.ext same)
    · exact Or.inr (by omega)
  · rintro (rfl | h) <;> omega

private theorem prefix_bound {n k : ℕ} (terms : Fin n → ℤ) (each : ∀ i, |terms i| ≤ 2 ^ 85) :
    |∑ i ∈ visited k, terms i| ≤ (n : ℤ) * 2 ^ 85 := by
  have card : ((visited (n := n) k).card : ℤ) ≤ n := by
    exact_mod_cast card_finset_fin_le (visited (n := n) k)
  calc
    _ ≤ ∑ i ∈ visited k, |terms i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ (visited (n := n) k).card • (2 ^ 85 : ℤ) :=
      Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ each i)
    _ = _ * _ := nsmul_eq_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_right card (by norm_num)

theorem diagnostics_spec {layout : Layout} (admitted : Admitted layout) (weights : Weights)
    (velocity flux : Slice (Row I16)) (pressure : Slice I16)
    (current motion ideal resistive lorentz : Slice (Row I64)) (terms : Site layout → WorkVector)
    (row : ∀ (q : Site layout) (i : Usize), i.val = (index layout q).val →
      ∃ out, work_row layout weights velocity flux pressure current motion ideal resistive lorentz i =
        ok out ∧ ledgerValues out = terms q ∧ ∀ j, |ledgerValues out j| ≤ 2 ^ 85) :
    ∃ out, diagnostics layout weights velocity flux pressure current motion ideal resistive lorentz =
      ok out ∧ ∀ j, ledgerValues out j = ∑ q, terms q j := by
  let idx := denseIndex admitted
  let sum (k : ℕ) (j : Fin 9) := ∑ i ∈ visited k, terms (idx.symm i) j
  let inv (s : WorkLedger × Usize) := ∀ j, ledgerValues s.1 j = sum s.2.val j
  let body (s : WorkLedger × Usize) := diagnostics_loop.body layout weights velocity flux pressure
    current motion ideal resistive lorentz s.1 s.2
  let zero : WorkLedger := ofWords fun _ ↦ 0#i128
  have each (i : Fin layout.sites.val) (j : Fin 9) : |terms (idx.symm i) j| ≤ 2 ^ 85 := by
    let ui := Usize.ofNatCore i.val (i.isLt.trans layout.sites.hmax)
    have addr : ui.val = (index layout (idx.symm i)).val :=
      (congrArg Fin.val (idx.apply_symm_apply i)).symm
    obtain ⟨_, _, value, b⟩ := row (idx.symm i) ui addr
    simpa only [value] using b j
  have fit : (layout.sites.val : ℤ) * 2 ^ 85 + 2 ^ 85 ≤ 2 ^ 126 := by
    have count : (layout.sites.val : ℤ) < 2 ^ 32 := by exact_mod_cast admitted.siteBound
    omega
  have works : loop body (zero, 0#usize) ⦃ out => ∀ j, ledgerValues out j = ∑ q, terms q j ⦄ := by
    apply loop.spec_decr_nat (fun s ↦ layout.sites.val - s.2.val) inv
    · rintro ⟨w, i⟩ prior
      change ∀ j, ledgerValues w j = sum i.val j at prior
      by_cases inside : i.val < layout.sites.val
      · let k : Fin layout.sites.val := ⟨i.val, inside⟩
        have addr : i.val = (index layout (idx.symm k)).val :=
          (congrArg Fin.val (idx.apply_symm_apply k)).symm
        obtain ⟨contribution, localRun, localVal, localBound⟩ := row (idx.symm k) i addr
        have priorBound (j) : |ledgerValues w j| ≤ (layout.sites.val : ℤ) * 2 ^ 85 := by
          rw [prior]
          exact prefix_bound _ (fun j' ↦ each j' j)
        obtain ⟨out, addRun, addVal⟩ := add_work_spec w contribution priorBound localBound fit
        obtain ⟨next, inc, nextVal⟩ := successor i layout.sites inside
        simp only [body, diagnostics_loop.body, UScalar.lt_equiv, inside, if_true, localRun, addRun,
          inc, bind_tc_ok, spec_ok]
        change inv (out, next) ∧ layout.sites.val - next.val < layout.sites.val - i.val
        refine ⟨fun j ↦ ?_, by rw [nextVal]; omega⟩
        change ledgerValues out j = sum next.val j
        rw [addVal, localVal, prior, nextVal]
        change sum k.val j + terms (idx.symm k) j = ∑ x ∈ visited (k.val + 1), terms (idx.symm x) j
        rw [prefix_next, Finset.sum_insert (by simp [visited])]
        exact add_comm _ _
      · simp only [body, diagnostics_loop.body, UScalar.lt_equiv, inside, if_false, spec_ok]
        intro j
        have full : visited (n := layout.sites.val) i.val = Finset.univ := by
          ext k
          simp only [visited, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact k.isLt.trans_le (Nat.le_of_not_lt inside)
        rw [prior]
        change (∑ k ∈ visited i.val, terms (idx.symm k) j) = _
        rw [full]
        exact Equiv.sum_comp idx.symm (fun q ↦ terms q j)
    · intro j
      change ledgerValues zero j = sum 0 j
      have value : ledgerValues zero j = 0 := by
        change ledgerValues (ofWords fun _ ↦ 0#i128) j = 0
        rw [ledgerValues, ledgerWord_ofWords]
        rfl
      simp [value, sum, visited]
  exact spec_imp_exists works

end Mhd.NativeCtReplay
