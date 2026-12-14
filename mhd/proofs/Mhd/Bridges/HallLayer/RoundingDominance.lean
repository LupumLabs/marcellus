import Mhd.Bridges.HallLayer.Drift
import Mhd.Bridges.HallLayer.Rounding

/-! Compare the two extracted prefix algorithms when the fine ranges refine
the per-link whole-unit bands. -/

namespace Mhd.LayerCertificate.Rounding

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallRounding.rounding
open Mhd.Generated.HallPrimitive
open Mhd.Generated.HallPrimitive.enclosure (Band Drift)

structure Refines (a : Range) (c : Band) : Prop where
  lower : c.lower.val * 2^32 ≤ a.lower.val
  ordered : a.lower.val ≤ a.upper.val
  upper : a.upper.val ≤ c.upper.val * 2^32

/-- The fine scan gives a subinterval and a prefix bound no larger than the coarse one. -/
structure Dominated (s : State) (d : Drift) : Prop extends Rounded s where
  ordered : low s ≤ high s
  lower : d.lower.val ≤ s.bounds.lower.val
  upper : s.bounds.upper.val ≤ d.upper.val
  peak : s.bounds.peak.val ≤ d.peak.val
  floor_peak : |s.bounds.lower.val| ≤ (s.bounds.peak.val : ℤ)
  ceil_peak : |s.bounds.upper.val| ≤ (s.bounds.peak.val : ℤ)

theorem dominated_initial : Dominated initial ⟨0#i128, 0#i128, 0#u128⟩ := by
  refine ⟨covers_initial.toRounded, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [initial, low, high]

private theorem compare_endpoint {s : State} {d d' : Drift} {c e : Band}
    (run : enclosure.push d c e = ok d') (hs : Dominated s d) {v x y : ℤ}
    (hv : s.bounds.lower.val ≤ v ∧ v ≤ s.bounds.upper.val)
    (hx : c.lower.val ≤ x ∧ x ≤ c.upper.val)
    (hy : e.lower.val ≤ y ∧ y ≤ e.upper.val) :
    d'.lower.val ≤ v + (x - y) ∧ v + (x - y) ≤ d'.upper.val ∧
      |v + (x - y)| ≤ (d'.peak.val : ℤ) ∧ d.peak.val ≤ d'.peak.val := by
  have pv : |v| ≤ (d.peak.val : ℤ) := by
    have p := Int.ofNat_le.mpr hs.peak
    exact abs_le.mpr ⟨(neg_le_neg p).trans ((abs_le.mp hs.floor_peak).1.trans hv.1),
      hv.2.trans ((abs_le.mp hs.ceil_peak).2.trans p)⟩
  have old : Primitive.Covers d (v : ℝ) :=
    ⟨by exact_mod_cast hs.lower.trans hv.1, by exact_mod_cast hv.2.trans hs.upper,
      by exact_mod_cast pv⟩
  have live : Primitive.Contains c (x : ℝ) := by unfold Primitive.Contains; exact_mod_cast hx
  have ref : Primitive.Contains e (y : ℝ) := by unfold Primitive.Contains; exact_mod_cast hy
  obtain ⟨⟨hl, hu, hp⟩, hm⟩ := Primitive.push_spec run old live ref
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu, by exact_mod_cast hp, hm⟩

/-- Refinement is preserved by a pair of successful extracted transitions.
The comparison uses the fine interval's two endpoints, which may witness
different realizations of the data. -/
theorem push_dominated {s s' : State} {d d' : Drift} {a b : Range} {c e : Band}
    (fine : push s a b = ok s') (coarse : enclosure.push d c e = ok d')
    (hs : Dominated s d) (ha : Refines a c) (hb : Refines b e) :
    Dominated s' d' := by
  obtain ⟨el, eu, rd, pk⟩ := step_of_push fine
  obtain ⟨_, pl, pu⟩ := pk.bounds
  have h := hs.ordered
  have ⟨fl, _, ce, _⟩ := hs.toRounded
  have ⟨fl', lt', ce', gt'⟩ := rd
  obtain ⟨al, ao, au⟩ := ha
  obtain ⟨bl, bo, bu⟩ := hb
  have ord : s.bounds.lower.val ≤ s.bounds.upper.val := by omega
  have co : c.lower.val ≤ c.upper.val := by omega
  have eo : e.lower.val ≤ e.upper.val := by omega
  obtain ⟨cl, _, clp, cp⟩ := compare_endpoint coarse hs
    ⟨le_rfl, ord⟩ ⟨le_rfl, Int.ofNat_le.mpr co⟩ ⟨Int.ofNat_le.mpr eo, le_rfl⟩
  obtain ⟨_, cu, cup, _⟩ := compare_endpoint coarse hs
    ⟨ord, le_rfl⟩ ⟨Int.ofNat_le.mpr co, le_rfl⟩ ⟨le_rfl, Int.ofNat_le.mpr eo⟩
  have ol := abs_le.mp clp
  have ou := abs_le.mp cup
  refine ⟨rd, by omega, by omega, by omega, ?_, pl, pu⟩
  have pl' : |s'.bounds.lower.val| ≤ (d'.peak.val : ℤ) := abs_le.mpr (by omega)
  have pu' : |s'.bounds.upper.val| ≤ (d'.peak.val : ℤ) := abs_le.mpr (by omega)
  apply Int.ofNat_le.mp
  rw [show (s'.bounds.peak.val : ℤ) = _ from pk]
  exact max_le (max_le (Int.ofNat_le.mpr (hs.peak.trans cp)) pl') pu'

/-- Every prefix of a fine trace is dominated by running the independent
whole-unit scan on the corresponding bands. Its arithmetic succeeds for
the entire chain under the same link count limit. -/
theorem trace_dominated {n : ℕ} (hn : n ≤ 2^32) {s : ℕ → State} (start : s 0 = initial)
    (c e : ℕ → Band) (steps : ∀ i < n, ∃ a b, push (s i) a b = ok (s (i+1)) ∧
      Refines a (c i) ∧ Refines b (e i)) :
    ∃ d : ℕ → Drift, d 0 = ⟨0#i128, 0#i128, 0#u128⟩ ∧
      (∀ i < n, enclosure.push (d i) (c i) (e i) = ok (d (i+1))) ∧
      (∀ i ≤ n, Dominated (s i) (d i)) ∧
      |(d n).lower.val| ≤ (n : ℤ) * 2^64 ∧ |(d n).upper.val| ≤ (n : ℤ) * 2^64 := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ⟨0#i128, 0#i128, 0#u128⟩, rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      ?_, by norm_num, by norm_num⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi, start]
    exact dominated_initial
  | succ n ih =>
    obtain ⟨d, hd, run, dom, lo, hi⟩ := ih (by omega) (fun i h ↦ steps i (by omega))
    obtain ⟨d', next, lo', hi'⟩ := Primitive.push_total (k := n) (by omega) lo hi (c n) (e n)
    obtain ⟨a, b, fine, ha, hb⟩ := steps n (Nat.lt_succ_self _)
    have last := push_dominated fine next (dom n le_rfl) ha hb
    refine ⟨fun i ↦ if i ≤ n then d i else d', by simpa using hd, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [if_pos (Nat.le_of_lt_succ hi)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · rw [if_pos (show i + 1 ≤ n from h)]
        exact run i h
      · rw [if_neg (Nat.not_succ_le_self _)]
        exact next
    · intro i hi
      dsimp only
      split
      · exact dom _ ‹_›
      · rw [show i = n+1 by omega]
        exact last
    · simpa using lo'
    · simpa using hi'

end Mhd.LayerCertificate.Rounding
