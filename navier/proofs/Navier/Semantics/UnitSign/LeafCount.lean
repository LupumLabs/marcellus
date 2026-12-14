import Navier.Semantics.UnitSign.Charge
import Navier.Semantics.UnitSign.OneCircle
import Navier.Semantics.UnitSign.Certificate

/-! Unconditional leaf count of greedy bisection.

The one-circle criterion `leafPositive_of_disc_free` discharges the hypothesis `hcircle` of
`greedy_charge` for `p > 0` on `[0, 1]`: a cell of `[0, 1]` has its ends in `[0, 1]`, where
`p > 0`. So for every such `p` and admissible degree the least leaf count of an accepting dyadic
tiling is `1 + #Rejected`, attained by greedy bisection, and at most `1 + ∑ level z` over the
upper roots of `p` in the open disc on `[0, 1]`; greedy depth is at most `max level`. The upper
roots number at most `deg p / 2`, since their conjugates are distinct roots. A positive
polynomial with no nonreal root in that disc passes on `[0, 1]` itself. -/

namespace Navier.Semantics.UnitSign

open Polynomial Greedy Charge ComplexConjugate

set_option autoImplicit false

noncomputable section

namespace LeafCount

/-- The hypothesis `hcircle` of `greedy_charge`, from the one-circle criterion. -/
theorem hcircle {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    ∀ c : Leaf, c.index < 2 ^ c.depth →
      (∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
        c.width / 2 ≤ ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖) → LeafPositive N p c := by
  intro c hc hfree
  obtain ⟨h0, h1⟩ := Charge.cell_bounds hc
  have hw := c.width_pos
  have hh : c.high = c.low + c.width := rfl
  exact leafPositive_of_disc_free hN c (hpos _ ⟨h0, by linarith⟩) (hpos _ ⟨by linarith, h1⟩)
    hfree

end LeafCount

/-- Unconditional leaf count, for `p > 0` on `[0, 1]` at an admissible degree `N`: the least
leaf count of an accepting dyadic tiling is `1 + #Rejected` and at most `1 + ∑ level z` over
`Charge.roots p`; greedy bisection attains it with every leaf of depth at most `max level`. -/
theorem leafCount_charges {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    IsLeast {n | ∃ leaves : List Leaf, DyadicTiling leaves ∧
        (∀ l ∈ leaves, LeafPositive N p l) ∧ leaves.length = n} ((Rejected N p).ncard + 1) ∧
      (Rejected N p).ncard + 1 ≤ 1 + ∑ z ∈ Charge.roots p, Charge.level z ∧
      DyadicTiling (Greedy.tiling N p) ∧ (∀ l ∈ Greedy.tiling N p, LeafPositive N p l) ∧
      (Greedy.tiling N p).length = (Rejected N p).ncard + 1 ∧
      ∀ l ∈ Greedy.tiling N p, l.depth ≤ (Charge.roots p).sup Charge.level := by
  have hfin := rejected_finite hN hpos
  obtain ⟨hleast, hlen⟩ := greedy_length_isLeast hN hpos
  obtain ⟨ht, hacc, -, -⟩ := greedy_tiling hN hfin
  obtain ⟨hcard, -, hdepth⟩ := greedy_charge hN hpos (LeafCount.hcircle hN hpos)
  exact ⟨hlen ▸ hleast, by omega, ht, hacc, hlen, hdepth⟩

/-- Existence form: an accepting dyadic tiling with at most `1 + ∑ level z` leaves, each of
depth at most `max level`. -/
theorem exists_tiling_charges {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    ∃ leaves : List Leaf, DyadicTiling leaves ∧ (∀ l ∈ leaves, LeafPositive N p l) ∧
      leaves.length ≤ 1 + ∑ z ∈ Charge.roots p, Charge.level z ∧
      ∀ l ∈ leaves, l.depth ≤ (Charge.roots p).sup Charge.level := by
  obtain ⟨-, hle, ht, hacc, hlen, hdepth⟩ := leafCount_charges hN hpos
  exact ⟨_, ht, hacc, hlen ▸ hle, hdepth⟩

/-- Certificate form: every `p : ℚ[X]` positive on `[0, 1]` has a valid `Positive`-shape
certificate at its native degree whose leaves number at most `1 + ∑ level z` and have depth at
most `max level`, over the upper roots of `p` in the open disc on `[0, 1]`. The certificate is
built directly: `Certificate.ofFactor` fixes a uniform tiling, `Certificate.Valid` does not. -/
theorem certificate_charges (p : ℚ[X]) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : Certificate, c.Valid p ∧ c.PositiveShape ∧ c.degree = c.cofactor.natDegree ∧
      c.leaves.length ≤ 1 + ∑ z ∈ Charge.roots (p.map (algebraMap ℚ ℝ)), Charge.level z ∧
      ∀ l ∈ c.leaves, l.depth ≤ (Charge.roots (p.map (algebraMap ℚ ℝ))).sup Charge.level := by
  have hq : (p.map (algebraMap ℚ ℝ)).natDegree ≤ p.natDegree := natDegree_map_le
  have hqpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (p.map (algebraMap ℚ ℝ)).eval u := fun u hu => by
    rw [← aeval_eq_eval_map]
    exact hpos u hu
  obtain ⟨-, hle, ht, hacc, hlen, hdepth⟩ := leafCount_charges hq hqpos
  exact ⟨⟨1, 0, 0, 1, p, p.natDegree, Greedy.tiling p.natDegree (p.map (algebraMap ℚ ℝ))⟩,
    ⟨one_pos, by simp, le_rfl, ht, hacc⟩, ⟨rfl, rfl, natDegree_one, one_ne_zero⟩, rfl,
    hlen ▸ hle, hdepth⟩

/-- A positive polynomial with no nonreal root in the open disc on `[0, 1]` passes on `[0, 1]`
at every admissible degree. -/
theorem passes_unit_of_upper_free {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u)
    (hfree : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.im ≠ 0 → 1 / 2 ≤ ‖z - 1 / 2‖) :
    Passes N p 0 1 := by
  refine passes_of_disc_free hN one_pos (hpos 0 ⟨le_rfl, zero_le_one⟩)
    (by simpa using hpos 1 ⟨zero_le_one, le_rfl⟩) fun z hz => ?_
  rw [show (((0 : ℝ) + 1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring]
  by_cases him : z.im = 0
  · have hx := Charge.eval_of_isRoot_real hz him
    have hout : z.re < 0 ∨ 1 < z.re := by
      by_contra hin
      push Not at hin
      exact (hpos z.re ⟨hin.1, hin.2⟩).ne' hx
    have hre := Complex.abs_re_le_norm (z - 1 / 2)
    have hsub : (z - 1 / 2).re = z.re - 1 / 2 := by simp
    rw [hsub] at hre
    rcases hout with h | h
    · rw [abs_of_neg (by linarith)] at hre
      linarith
    · rw [abs_of_pos (by linarith)] at hre
      linarith
  · exact hfree z hz him

/-- Under the same hypotheses no cell is rejected and greedy bisection keeps `[0, 1]`. -/
theorem greedy_single_of_upper_free {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u)
    (hfree : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.im ≠ 0 → 1 / 2 ≤ ‖z - 1 / 2‖) :
    Rejected N p = ∅ ∧ Greedy.tiling N p = [Greedy.root] := by
  have hroot : LeafPositive N p Greedy.root := by
    have h := passes_unit_of_upper_free hN hpos hfree
    unfold LeafPositive
    convert h using 1 <;> simp [Greedy.root, Leaf.low, Leaf.width]
  have hR : Rejected N p = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun c hc => hc.2 ?_
    have hb := below_root_iff.mpr hc.1
    exact leafPositive_sub hN hroot hb.within.1 hb.within.2
  refine ⟨hR, ?_⟩
  simp [Greedy.tiling, hR, Greedy.build]

/-- Upper roots come with distinct conjugate roots: at most `deg p / 2` of them. -/
theorem charge_roots_card (p : ℝ[X]) : (Charge.roots p).card ≤ p.natDegree / 2 := by
  classical
  set R := (p.map (algebraMap ℝ ℂ)).roots.toFinset
  have hZR : Charge.roots p ⊆ R := Finset.filter_subset _ _
  have hconj : (Charge.roots p).image (starRingEnd ℂ) ⊆ R := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hzR := hZR hz
    rw [Multiset.mem_toFinset, mem_roots'] at hzR ⊢
    exact ⟨hzR.1, Charge.isRoot_conj hzR.2⟩
  have hdisj : Disjoint (Charge.roots p) ((Charge.roots p).image (starRingEnd ℂ)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz'
    have h1 := (Finset.mem_filter.mp hz).2.1
    have h2 := (Finset.mem_filter.mp hw).2.1
    rw [← hwz, Complex.conj_im] at h1
    linarith
  have hcard : (Charge.roots p).card + (Charge.roots p).card ≤ R.card := by
    have h := Finset.card_le_card (Finset.union_subset hZR hconj)
    rwa [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (starRingEnd ℂ).injective] at h
  have hR : R.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  exact (Nat.le_div_iff_mul_le two_pos).mpr (by omega)

/-- Closed form: greedy leaves `≤ 1 + (deg p / 2) * max level`. -/
theorem leafCount_degree {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    (Greedy.tiling N p).length ≤ 1 + p.natDegree / 2 * (Charge.roots p).sup Charge.level := by
  obtain ⟨-, hle, -, -, hlen, -⟩ := leafCount_charges hN hpos
  have hsum : ∑ z ∈ Charge.roots p, Charge.level z ≤
      (Charge.roots p).card * (Charge.roots p).sup Charge.level := by
    have := Finset.sum_le_card_nsmul (Charge.roots p) Charge.level
      ((Charge.roots p).sup Charge.level) fun z hz => Finset.le_sup hz
    rwa [smul_eq_mul] at this
  have hmul := Nat.mul_le_mul_right ((Charge.roots p).sup Charge.level) (charge_roots_card p)
  omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.leafCount_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafCount_charges

/-- info: 'Navier.Semantics.UnitSign.exists_tiling_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.exists_tiling_charges

/-- info: 'Navier.Semantics.UnitSign.certificate_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.certificate_charges

/-- info: 'Navier.Semantics.UnitSign.passes_unit_of_upper_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_unit_of_upper_free

/-- info: 'Navier.Semantics.UnitSign.greedy_single_of_upper_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.greedy_single_of_upper_free

/-- info: 'Navier.Semantics.UnitSign.charge_roots_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_roots_card

/-- info: 'Navier.Semantics.UnitSign.leafCount_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafCount_degree
