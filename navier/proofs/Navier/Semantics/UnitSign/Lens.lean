import Navier.Semantics.UnitSign.Lens.Reject
import Navier.Semantics.UnitSign.LeafCount

/-! Root sandwich for the least leaf count (report section 2.2). For `p > 0` on `[0, 1]` at an
admissible formal degree `N`:

* `V`: cells of `[0, 1]` with a root `z` of `p` in their lens, `|arg ((z - low) / (high - z))| <
  π / N`; `F`: cells with a descendant-or-self in `V`. Lens rejection and closure of rejection
  under parents give `V ⊆ F ⊆ Rejected`.
* `U`: cells whose open diameter disc holds a root with `Im z > 0`. The one-circle criterion gives
  `Rejected ⊆ U`; a cell of `U` at depth `j` has `2 Im z < 2^(-j)`, so `U` is finite and
  `#U ≤ ∑ level z` by the landed counting lemma.

Hence `1 + #V ≤ 1 + #F ≤ L ≤ 1 + #U ≤ 1 + ∑ level z`, `L = #Rejected + 1` the least count.
Every set counts cells, each once, whatever the number or multiplicity of the roots in it, so
both bounds depend on the root set of `p` only. -/

namespace Navier.Semantics.UnitSign

open Polynomial Greedy Charge

set_option autoImplicit false

noncomputable section

namespace Lens

theorem mem_roots_of_disc {p : ℝ[X]} (hp : p ≠ 0) {c : Leaf} (hc : c.index < 2 ^ c.depth)
    {z : ℂ} (hz : aeval z p = 0) (him : 0 < z.im)
    (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2) : z ∈ Charge.roots p :=
  Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (Polynomial.map_ne_zero hp)).mpr (OneCircle.isRoot_map_iff.mpr hz)), him,
    disc_mono hc hd⟩

theorem depth_lt_level {c : Leaf} {z : ℂ} (him : 0 < z.im)
    (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2) : c.depth < Charge.level z := by
  rw [level_spec him]
  have := im_lt hd
  unfold Leaf.width at this
  exact this

/-- Disc-occupied cells are finite and number at most `∑ level z`. -/
theorem occupied_card {p : ℝ[X]} (hp : p ≠ 0) :
    {c : Leaf | c.index < 2 ^ c.depth ∧ ∃ z : ℂ, aeval z p = 0 ∧ 0 < z.im ∧
        ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2}.Finite ∧
      {c : Leaf | c.index < 2 ^ c.depth ∧ ∃ z : ℂ, aeval z p = 0 ∧ 0 < z.im ∧
        ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2}.ncard ≤
        ∑ z ∈ Charge.roots p, Charge.level z := by
  set U := {c : Leaf | c.index < 2 ^ c.depth ∧ ∃ z : ℂ, aeval z p = 0 ∧ 0 < z.im ∧
    ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2}
  set M := (Charge.roots p).sup Charge.level
  have hsub : U ⊆ ((Finset.range M ×ˢ Finset.range (2 ^ M)).image
      fun ij : ℕ × ℕ => (⟨ij.1, ij.2⟩ : Leaf) : Set Leaf) := by
    rintro c ⟨hc, z, hz, him, hd⟩
    have hmem := mem_roots_of_disc hp hc hz him hd
    have hlt : c.depth < M :=
      lt_of_lt_of_le (depth_lt_level him hd) (Finset.le_sup (f := Charge.level) hmem)
    have hidx : c.index < 2 ^ M :=
      lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hlt.le)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(c.depth, c.index), ⟨hlt, hidx⟩, rfl⟩
  have hfin : U.Finite := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_⟩
  have hex : ∀ c ∈ hfin.toFinset, ∃ z, z ∈ Charge.roots p ∧
      ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2 := fun c hc => by
    obtain ⟨hc, z, hz, him, hd⟩ := (Set.Finite.mem_toFinset hfin).mp hc
    exact ⟨z, mem_roots_of_disc hp hc hz him hd, hd⟩
  choose! blame hmem hdisc using hex
  obtain ⟨hcard, -⟩ := charge_card hfin.toFinset (Charge.roots p) blame Charge.level hmem
    (fun c hc => depth_lt_level (Finset.mem_filter.mp (hmem c hc)).2.1 (hdisc c hc))
    (fun c hc c' hc' hdep hb => eq_of_disc hdep (hdisc c hc) (hb ▸ hdisc c' hc'))
  rwa [← Set.ncard_eq_toFinset_card _ hfin] at hcard

end Lens

open Lens

/-- L3, the root sandwich at formal degree `N` for `p > 0` on `[0, 1]`: with `V` the cells holding
a root in their lens of angle `π / N`, `F` the cells with a descendant-or-self in `V`, and `U` the
cells whose open diameter disc holds a root with `Im z > 0`, `V ⊆ F ⊆ Rejected ⊆ U` and
`1 + #V ≤ 1 + #F ≤ L ≤ 1 + #U ≤ 1 + ∑ level z`, where `L = #Rejected + 1` is the least leaf count
of an accepting dyadic tiling. -/
theorem leafCount_lens {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u) :
    let V : Set Leaf := {c | c.index < 2 ^ c.depth ∧
      ∃ z : ℂ, aeval z p = 0 ∧ |((z - c.low) / (c.high - z)).arg| < Real.pi / N}
    let F : Set Leaf := {c | c.index < 2 ^ c.depth ∧ ∃ c' ∈ V, Below c c'}
    let U : Set Leaf := {c | c.index < 2 ^ c.depth ∧
      ∃ z : ℂ, aeval z p = 0 ∧ 0 < z.im ∧ ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2}
    IsLeast {n | ∃ leaves : List Leaf, DyadicTiling leaves ∧
        (∀ l ∈ leaves, LeafPositive N p l) ∧ leaves.length = n} ((Rejected N p).ncard + 1) ∧
      V ⊆ F ∧ F ⊆ Rejected N p ∧ Rejected N p ⊆ U ∧
      1 + V.ncard ≤ 1 + F.ncard ∧ 1 + F.ncard ≤ (Rejected N p).ncard + 1 ∧
      (Rejected N p).ncard + 1 ≤ 1 + U.ncard ∧
      1 + U.ncard ≤ 1 + ∑ z ∈ Charge.roots p, Charge.level z := by
  intro V F U
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using hpos 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hleast, -⟩ := leafCount_charges hN hpos
  have hfin := rejected_finite hN hpos
  obtain ⟨hUfin, hUcard⟩ := occupied_card hp0
  have hVF : V ⊆ F := fun c hc => ⟨hc.1, c, hc, Below.refl c⟩
  have hFR : F ⊆ Rejected N p := by
    rintro c ⟨-, c', ⟨hc', z, hz, hlens⟩, hb⟩
    exact rejected_of_below hN (lens_rejected hN hc' hz hlens) hb
  have hRU : Rejected N p ⊆ U := by
    intro c hc
    obtain ⟨z, hz, hd⟩ := exists_blame hpos (LeafCount.hcircle hN hpos) hc
    obtain ⟨hroot, him, -⟩ := Finset.mem_filter.mp hz
    exact ⟨hc.1, z, OneCircle.isRoot_map_iff.mp ((mem_roots (Polynomial.map_ne_zero hp0)).mp
      (Multiset.mem_toFinset.mp hroot)), him, hd⟩
  have hFfin : F.Finite := hfin.subset hFR
  refine ⟨hleast, hVF, hFR, hRU, ?_, ?_, ?_, ?_⟩
  · have := Set.ncard_le_ncard hVF hFfin
    omega
  · have := Set.ncard_le_ncard hFR hfin
    omega
  · have := Set.ncard_le_ncard hRU hUfin
    omega
  · exact Nat.add_le_add_left hUcard 1

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Lens.occupied_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Lens.occupied_card

/-- info: 'Navier.Semantics.UnitSign.leafCount_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafCount_lens
