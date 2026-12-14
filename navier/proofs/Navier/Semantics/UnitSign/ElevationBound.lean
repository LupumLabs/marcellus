import Navier.Semantics.UnitSign.ElevationBound.Descent
import Navier.Semantics.UnitSign.ElevationBound.Instance

/-! What formal degree buys (report section 3). For `p > 0` on `[0, 1]` with
`natDegree p ≤ d ≤ R` write `L_N = #Rejected N p + 1`, the least leaf count at formal degree `N`
(`greedy_length_isLeast`), and `h = ⌈log₂ (2 R)⌉ = Nat.clog 2 (2 R)`.

* L5 (`elevation_descent`, `elevation_descent_interval`): a cell accepted at degree `R` has every
  descendant at relative depth `≥ h` accepted at degree `d`.
* L6 (`elevation_saving`): `L_R ≤ L_d ≤ L_R + |S| h`, `S = Charge.roots p` the distinct roots
  with `Im z > 0` in the open disc on `[0, 1]`; the least count when each leaf picks its own
  degree in `[d, R]` is `L_R`.
* L8 (`elevation_ratio_refuted`, `elevation_ratio_hypothesis_refuted`): `|S| ⌈log₂ (R / d)⌉`
  is not a bound on the saving, nor `⌈log₂ (R / d)⌉` a relative depth for L5.

Counting. Cells rejected at `d` and accepted at `R` (`Rejected d \ Rejected R`) blame an upper
root `z ∈ S` in their disc (one-circle criterion at degree `d`). Two of them blaming `z` are
nested (`below_of_disc`), and the upper one is accepted at `R`, so by L5 their depths differ by
less than `h`. Hence `c ↦ (blame c, depth c mod h)` is injective into `S × range h`. Repeated
roots, and the single-cell tree, need no separate treatment. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Greedy Charge ElevationBound

set_option autoImplicit false

noncomputable section

namespace ElevationBound

/-- Counting from any descent depth: if every descendant at relative depth `≥ h` of a cell
accepted at degree `R` is accepted at degree `d`, the extra rejected cells number at most
`|S| h`. -/
theorem rejected_card_le_of_descent {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) (h : ℕ)
    (hdesc : ∀ a c : Leaf, LeafPositive R p a → Below a c → h ≤ c.depth - a.depth →
      LeafPositive d p c) :
    Rejected R p ⊆ Rejected d p ∧
      (Rejected d p).ncard ≤ (Rejected R p).ncard + (Charge.roots p).card * h := by
  have hsub : Rejected R p ⊆ Rejected d p :=
    fun c hc => ⟨hc.1, fun hd => hc.2 (passes_raise hp hdR hd)⟩
  have hfin := rejected_finite hp hpos
  set E := Rejected d p \ Rejected R p with hE
  have hEfin : E.Finite := hfin.subset Set.sdiff_subset
  have hsplit : E.ncard + (Rejected R p).ncard = (Rejected d p).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  have hEacc : ∀ c ∈ E, LeafPositive R p c := fun c hc => by
    by_contra hn
    exact hc.2 ⟨hc.1.1, hn⟩
  have hwin : ∀ c ∈ E, ∀ c' ∈ E, ∀ z : ℂ,
      ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2 →
      ‖z - ((c'.low + c'.width / 2 : ℝ) : ℂ)‖ < c'.width / 2 →
      c.depth ≤ c'.depth → c'.depth - c.depth < h := by
    intro c hc c' hc' z hz hz' hle
    by_contra hge
    exact hc'.1.2 (hdesc c c' (hEacc c hc) (below_of_disc hle hz hz') (not_lt.mp hge))
  have hex : ∀ c ∈ hEfin.toFinset, ∃ z, z ∈ Charge.roots p ∧
      ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2 := fun c hc =>
    exists_blame hpos (LeafCount.hcircle hp hpos) ((Set.Finite.mem_toFinset hEfin).mp hc).1
  choose! blame hmem hdisc using hex
  have hEcard : E.ncard ≤ (Charge.roots p).card * h := by
    rw [Set.ncard_eq_toFinset_card _ hEfin]
    rcases Nat.eq_zero_or_pos h with h0 | hpos'
    · have hempty : hEfin.toFinset = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
        have hc' := (Set.Finite.mem_toFinset hEfin).mp hc
        have := hwin c hc' c hc' (blame c) (hdisc c hc) (hdisc c hc) le_rfl
        omega
      simp [hempty]
    · have hinj := Finset.card_le_card_of_injOn (fun c => (blame c, c.depth % h))
        (t := Charge.roots p ×ˢ range h)
        (fun c hc => Finset.mem_product.mpr ⟨hmem c hc, mem_range.mpr (Nat.mod_lt _ hpos')⟩)
        (fun c hc c' hc' heq => by
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hb, hm⟩ := heq
          have hcE := (Set.Finite.mem_toFinset hEfin).mp hc
          have hcE' := (Set.Finite.mem_toFinset hEfin).mp hc'
          have hd := hdisc c hc
          have hd' : ‖blame c - ((c'.low + c'.width / 2 : ℝ) : ℂ)‖ < c'.width / 2 :=
            hb ▸ hdisc c' hc'
          have hdep : c.depth = c'.depth := by
            rcases le_total c.depth c'.depth with hle | hle
            · have hw := hwin c hcE c' hcE' _ hd hd' hle
              have hmod := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
              rw [Nat.mod_eq_of_lt hw] at hmod
              omega
            · have hw := hwin c' hcE' c hcE _ hd' hd hle
              have hmod := Nat.sub_mod_eq_zero_of_mod_eq hm
              rw [Nat.mod_eq_of_lt hw] at hmod
              omega
          exact eq_of_disc hdep hd hd')
      rwa [card_product, card_range] at hinj
  exact ⟨hsub, by omega⟩

/-- The extra rejected cells number at most `|S| ⌈log₂ (2 R)⌉`. -/
theorem rejected_card_le {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    Rejected R p ⊆ Rejected d p ∧
      (Rejected d p).ncard ≤ (Rejected R p).ncard + (Charge.roots p).card * Nat.clog 2 (2 * R) :=
  rejected_card_le_of_descent hp hdR hpos _ fun _ _ ha hb hrel => leaf_descend hp hdR ha hb hrel

end ElevationBound

/-- L5 on dyadic cells: if `natDegree p ≤ d ≤ R` and the cell `a` passes at formal degree `R`,
every descendant `c` of `a` at relative depth at least `⌈log₂ (2 R)⌉` passes at degree `d`. -/
theorem elevation_descent {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    {a c : Leaf} (ha : LeafPositive R p a)
    (hb : a.depth ≤ c.depth ∧ c.index / 2 ^ (c.depth - a.depth) = a.index)
    (hrel : Nat.clog 2 (2 * R) ≤ c.depth - a.depth) : LeafPositive d p c :=
  leaf_descend hp hdR ha hb hrel

/-- L5 on any interval: if `natDegree p ≤ d ≤ R` and `[l, l + w]` passes at formal degree `R`,
each dyadic piece `[l + w i / 2^k, l + w (i + 1) / 2^k]`, `i < 2^k`, `k ≥ ⌈log₂ (2 R)⌉`, passes at
degree `d`. -/
theorem elevation_descent_interval {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    {l w : ℝ} (h : Passes R p l w) {k i : ℕ} (hi : i < 2 ^ k) (hk : Nat.clog 2 (2 * R) ≤ k) :
    Passes d p (l + w * (i / 2 ^ k)) (w * (1 / 2 ^ k)) := by
  have h2 : 2 * R ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by norm_num)).mp hk
  have h2' : (2 * R : ℝ) ≤ 2 ^ k := by exact_mod_cast h2
  have hi' : (i : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hi
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  refine passes_descend_small hp hdR h (by positivity) (by positivity) ?_ ?_
  · rw [← add_div, div_le_one hpk]
    exact hi'
  · rw [mul_one_div, div_le_one hpk]
    linarith

/-- L6, the additive bound: for `p > 0` on `[0, 1]` and `natDegree p ≤ d ≤ R`, the least leaf
counts are `L_d = #Rejected d p + 1` and `L_R = #Rejected R p + 1`; letting each leaf choose its
degree in `[d, R]` also gives least count `L_R`; and `L_R ≤ L_d ≤ L_R + |S| ⌈log₂ (2 R)⌉`, `S` the
distinct roots with `Im z > 0` in the open disc on `[0, 1]`. -/
theorem elevation_saving {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    IsLeast {n | ∃ leaves : List Leaf, DyadicTiling leaves ∧
        (∀ l ∈ leaves, LeafPositive d p l) ∧ leaves.length = n} ((Rejected d p).ncard + 1) ∧
      IsLeast {n | ∃ leaves : List Leaf, DyadicTiling leaves ∧
        (∀ l ∈ leaves, LeafPositive R p l) ∧ leaves.length = n} ((Rejected R p).ncard + 1) ∧
      IsLeast {n | ∃ (leaves : List Leaf) (deg : Leaf → ℕ), DyadicTiling leaves ∧
        (∀ l ∈ leaves, d ≤ deg l ∧ deg l ≤ R ∧ LeafPositive (deg l) p l) ∧ leaves.length = n}
        ((Rejected R p).ncard + 1) ∧
      (Rejected R p).ncard + 1 ≤ (Rejected d p).ncard + 1 ∧
      (Rejected d p).ncard + 1 ≤
        (Rejected R p).ncard + 1 + (Charge.roots p).card * Nat.clog 2 (2 * R) := by
  have hR := hp.trans hdR
  obtain ⟨hleast_d, -⟩ := leafCount_charges hp hpos
  obtain ⟨hleast_R, -, ht, hacc, hlen, -⟩ := leafCount_charges hR hpos
  obtain ⟨hsub, hcard⟩ := rejected_card_le hp hdR hpos
  have hfin := rejected_finite hp hpos
  refine ⟨hleast_d, hleast_R, ⟨⟨_, fun _ => R, ht, fun l hl => ⟨hdR, le_rfl, hacc l hl⟩, hlen⟩,
    ?_⟩, ?_, by omega⟩
  · rintro n ⟨leaves, deg, hT, hTacc, rfl⟩
    exact (accepting_length hR hT fun l hl =>
      passes_raise (hp.trans (hTacc l hl).1) (hTacc l hl).2.1 (hTacc l hl).2.2).2.1
  · have := Set.ncard_le_ncard hsub hfin
    omega

/-- L8, the instance: `p = 7 + 750000 X - 3750000 X^2 + 7500000 X^3` is positive on `[0, 1]`, of
degree `3`, with one upper root in the disc on `[0, 1]`; `L_3 = 3`, `L_6 = 1` and
`⌈log₂ (6 / 3)⌉ = 1`, so the saving `2` exceeds `|S| ⌈log₂ (R / d)⌉ = 1`; the root cell passes at
degree `6` while its child `[0, 1/2]` fails at degree `3`. -/
theorem elevation_ratio_refuted :
    let p : ℝ[X] := C 7 + C 750000 * X - C 3750000 * X ^ 2 + C 7500000 * X ^ 3
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) ∧ p.natDegree = 3 ∧ (Charge.roots p).card = 1 ∧
      (Rejected 3 p).ncard + 1 = 3 ∧ (Rejected 6 p).ncard + 1 = 1 ∧
      ⌈Real.logb 2 ((6 : ℕ) / (3 : ℕ))⌉₊ = 1 ∧
      ¬ (Rejected 3 p).ncard + 1 ≤
        (Rejected 6 p).ncard + 1 + (Charge.roots p).card * ⌈Real.logb 2 ((6 : ℕ) / (3 : ℕ))⌉₊ ∧
      LeafPositive 6 p ⟨0, 0⟩ ∧ ¬ LeafPositive 3 p ⟨1, 0⟩ := by
  intro p
  have h6 : (Rejected 6 p).ncard = 0 := by
    rw [show p = ratioPoly from rfl, rejected_six_empty, Set.ncard_empty]
  have hroot : LeafPositive 6 p ⟨0, 0⟩ := by
    have e1 : (⟨0, 0⟩ : Leaf).low = 0 := by simp [Leaf.low]
    have e2 : (⟨0, 0⟩ : Leaf).width = 1 := by simp [Leaf.width]
    unfold LeafPositive
    rw [e1, e2]
    exact passes_six
  refine ⟨ratioPoly_pos, ratioPoly_natDegree, roots_card, by rw [show p = ratioPoly from rfl,
    rejected_three_card], by omega, logb_ratio, ?_, hroot, half_fails_three⟩
  rw [show p = ratioPoly from rfl, rejected_three_card, rejected_six_empty, Set.ncard_empty,
    roots_card, logb_ratio]
  norm_num

/-- L8, both hypotheses refuted: neither the count bound with `⌈log₂ (R / d)⌉` nor the cell
lemma at relative depth `⌈log₂ (R / d)⌉` holds for all positive inputs. -/
theorem elevation_ratio_hypothesis_refuted :
    (¬ ∀ (d R : ℕ) (p : ℝ[X]), p.natDegree ≤ d → d ≤ R →
        (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) →
        (Rejected d p).ncard ≤ (Rejected R p).ncard + (Charge.roots p).card *
          ⌈Real.logb 2 ((R : ℝ) / d)⌉₊) ∧
      ¬ ∀ (d R : ℕ) (p : ℝ[X]) (a c : Leaf), p.natDegree ≤ d → d ≤ R →
        LeafPositive R p a → a.depth ≤ c.depth →
        c.index / 2 ^ (c.depth - a.depth) = a.index →
        ⌈Real.logb 2 ((R : ℝ) / d)⌉₊ ≤ c.depth - a.depth → LeafPositive d p c := by
  obtain ⟨hpos, hdeg, hS, h3, h6, hlog, hnot, hroot, hhalf⟩ := elevation_ratio_refuted
  refine ⟨fun H => hnot ?_, fun H => hhalf ?_⟩
  · have := H 3 6 _ hdeg.le (by norm_num) hpos
    push_cast at this hlog ⊢
    omega
  · refine H 3 6 _ ⟨0, 0⟩ ⟨1, 0⟩ hdeg.le (by norm_num) hroot (by norm_num) (by norm_num) ?_
    push_cast at hlog ⊢
    omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.elevation_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_descent

/-- info: 'Navier.Semantics.UnitSign.elevation_descent_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_descent_interval

/-- info: 'Navier.Semantics.UnitSign.elevation_saving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_saving

/-- info: 'Navier.Semantics.UnitSign.elevation_ratio_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_ratio_refuted

/-- info: 'Navier.Semantics.UnitSign.elevation_ratio_hypothesis_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_ratio_hypothesis_refuted
