import Navier.Semantics.UnitSign.Greedy
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The charge bound for greedy bisection (report 3.2).

`charge_card` is pure counting: if every cell of `R` blames an element `z` of a finite set at a
level `level z` above its depth, and blame is injective among cells of one depth, then
`#R ≤ ∑ level z`.

`greedy_charge` instantiates it for `p > 0` on `[0, 1]` at an admissible degree, with the
root geometry as one further hypothesis, `hcircle`: a cell whose open diameter disc holds no
complex root of `p` passes. Positivity makes `Rejected` finite, so `#Rejected` is the true
count and `Greedy.tiling` accepts. Without it, `(3X - 1)^2` at degree `2` satisfies `hcircle`
(by hand) but has infinitely many rejected cells and no accepting dyadic tiling
(`third_refuted`); the three inequalities would then hold only through `ncard = 0`. A
rejected cell blames a root `z` with `Im z > 0` in its disc: a real root there would be a
zero of `p` in the open cell, and the conjugate of a root is a root. The blamed root lies in
the disc on `[0, 1]` (`Charge.roots p`) and satisfies `2 Im z < width = 2^(-depth)`, so the
depth is below `Charge.level z`, the number of `j` with `2 Im z < 2^(-j)`. Two cells of one
depth are disjoint and the disc projects into the open cell, so they blame different roots.
Roots are counted by location; multiplicity never enters. -/

namespace Navier.Semantics.UnitSign

open Polynomial Greedy ComplexConjugate

set_option autoImplicit false

noncomputable section

/-- One charge per level and blamed element: at most `∑ level z` cells, each of depth below
the greatest level. -/
theorem charge_card {α : Type*} (R : Finset Leaf) (Z : Finset α) (blame : Leaf → α)
    (level : α → ℕ) (hmem : ∀ c ∈ R, blame c ∈ Z)
    (hlevel : ∀ c ∈ R, c.depth < level (blame c))
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.depth = c'.depth → blame c = blame c' → c = c') :
    R.card ≤ ∑ z ∈ Z, level z ∧ ∀ c ∈ R, c.depth < Z.sup level := by
  constructor
  · have h := Finset.card_le_card_of_injOn (fun c => (⟨blame c, c.depth⟩ : Σ _ : α, ℕ))
      (t := Z.sigma fun z => Finset.range (level z))
      (fun c hc => Finset.mem_sigma.mpr ⟨hmem c hc, Finset.mem_range.mpr (hlevel c hc)⟩)
      (fun c hc c' hc' h => by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact hinj c hc c' hc' h.2 h.1)
    simpa [Finset.card_sigma] using h
  · intro c hc
    exact lt_of_lt_of_le (hlevel c hc) (Finset.le_sup (f := level) (hmem c hc))

namespace Charge

/-- Roots of `p` with positive imaginary part in the open disc on the diameter `[0, 1]`, each
location once. -/
def roots (p : ℝ[X]) : Finset ℂ :=
  (p.map (algebraMap ℝ ℂ)).roots.toFinset.filter fun z => 0 < z.im ∧ ‖z - (1 / 2 : ℂ)‖ < 1 / 2

/-- The number of levels `j : ℕ` with `2 Im z < 2^(-j)`; `0` when `Im z ≤ 0`, where that set
is infinite. -/
def level (z : ℂ) : ℕ := {j : ℕ | 2 * z.im < 1 / 2 ^ j}.ncard

theorem level_spec {z : ℂ} (hz : 0 < z.im) (j : ℕ) : j < level z ↔ 2 * z.im < 1 / 2 ^ j := by
  classical
  have hex : ∃ n : ℕ, 1 / 2 ^ n ≤ 2 * z.im := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 2 * z.im)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by rw [one_div_pow] at hn; exact hn.le⟩
  have hset : {j : ℕ | 2 * z.im < 1 / 2 ^ j} = Set.Iio (Nat.find hex) := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_Iio]
    constructor
    · intro h
      by_contra hj
      have h1 := Nat.find_spec hex
      have h2 : (1 : ℝ) / 2 ^ j ≤ 1 / 2 ^ Nat.find hex :=
        one_div_pow_le_one_div_pow_of_le (by norm_num) (not_lt.mp hj)
      linarith
    · intro hj
      exact not_le.mp (Nat.find_min hex hj)
  have hlevel : level z = Nat.find hex := by
    rw [level, hset, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  rw [hlevel, ← Set.mem_Iio, ← hset, Set.mem_setOf_eq]

/-- Logarithm form: `level z = ⌈log₂ (1 / (2 Im z))⌉₊`. -/
theorem level_eq_ceil_logb {z : ℂ} (hz : 0 < z.im) :
    level z = ⌈Real.logb 2 (1 / (2 * z.im))⌉₊ := by
  have key (j : ℕ) : j < level z ↔ j < ⌈Real.logb 2 (1 / (2 * z.im))⌉₊ := by
    rw [level_spec hz, Nat.lt_ceil, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity),
      Real.rpow_natCast, lt_one_div (by positivity) (by positivity)]
  exact le_antisymm (not_lt.mp fun h => lt_irrefl _ ((key _).mp h))
    (not_lt.mp fun h => lt_irrefl _ ((key _).mpr h))

theorem eval_map_eq_aeval (p : ℝ[X]) (w : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval w = aeval w p := by
  rw [eval_map, aeval_def]

theorem isRoot_conj {p : ℝ[X]} {z : ℂ} (hz : (p.map (algebraMap ℝ ℂ)).IsRoot z) :
    (p.map (algebraMap ℝ ℂ)).IsRoot (conj z) := by
  have h : aeval z p = 0 := by rw [← eval_map_eq_aeval]; exact hz
  rw [IsRoot, eval_map_eq_aeval, ← Complex.conjAe_coe, aeval_algHom_apply, h, map_zero]

theorem eval_of_isRoot_real {p : ℝ[X]} {z : ℂ} (hz : (p.map (algebraMap ℝ ℂ)).IsRoot z)
    (him : z.im = 0) : p.eval z.re = 0 := by
  have hzr : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [him])
  have h := hz.eq_zero
  rw [hzr, eval_map, eval₂_hom] at h
  exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp h

theorem cell_bounds {c : Leaf} (hc : c.index < 2 ^ c.depth) : 0 ≤ c.low ∧ c.high ≤ 1 :=
  ⟨by unfold Leaf.low; positivity, by
    rw [grid_le (high_self c) (by simp : (1 : ℝ) * 2 ^ c.depth = ((2 ^ c.depth : ℕ) : ℝ))]
    omega⟩

/-- A point of the open diameter disc of a cell projects into the open cell. -/
theorem re_mem {c : Leaf} {z : ℂ}
    (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2) :
    c.low < z.re ∧ z.re < c.high := by
  have h := lt_of_le_of_lt (Complex.abs_re_le_norm _) hd
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  unfold Leaf.high
  constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]

theorem im_lt {c : Leaf} {z : ℂ} (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2) :
    2 * z.im < c.width := by
  have h := lt_of_le_of_lt (Complex.abs_im_le_norm _) hd
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
  linarith [(abs_lt.mp h).2]

/-- The diameter disc of a cell of `[0, 1]` lies in the disc on `[0, 1]`. -/
theorem disc_mono {c : Leaf} (hc : c.index < 2 ^ c.depth) {z : ℂ}
    (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2) : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 := by
  obtain ⟨h0, h1⟩ := cell_bounds hc
  unfold Leaf.high at h1
  have hcen : ‖((c.low + c.width / 2 : ℝ) : ℂ) - (1 / 2 : ℂ)‖ ≤ 1 / 2 - c.width / 2 := by
    rw [show ((c.low + c.width / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) =
      ((c.low + c.width / 2 - 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖z - (1 / 2 : ℂ)‖ ≤ ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ +
        ‖((c.low + c.width / 2 : ℝ) : ℂ) - (1 / 2 : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < c.width / 2 + (1 / 2 - c.width / 2) := add_lt_add_of_lt_of_le hd hcen
    _ = 1 / 2 := by ring

/-- A rejected cell, under the one-circle hypothesis, blames an upper root in its disc. -/
theorem exists_blame {N : ℕ} {p : ℝ[X]} (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u)
    (hcircle : ∀ c : Leaf, c.index < 2 ^ c.depth →
      (∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
        c.width / 2 ≤ ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖) → LeafPositive N p c)
    {c : Leaf} (hc : c ∈ Rejected N p) :
    ∃ z ∈ roots p, ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simpa using hpos 0 ⟨le_rfl, zero_le_one⟩
  have hmap0 : p.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hp0
  obtain ⟨z, hz, hd⟩ : ∃ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z ∧
      ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2 := by
    by_contra hno
    push Not at hno
    exact hc.2 (hcircle c hc.1 hno)
  have hmem (w : ℂ) (hw : (p.map (algebraMap ℝ ℂ)).IsRoot w) (him : 0 < w.im)
      (hwd : ‖w - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2) : w ∈ roots p :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hmap0).mpr hw), him,
      disc_mono hc.1 hwd⟩
  rcases lt_trichotomy z.im 0 with hneg | hzero | hup
  · have hcd : ‖conj z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2 := by
      rwa [show conj z - ((c.low + c.width / 2 : ℝ) : ℂ) =
        conj (z - ((c.low + c.width / 2 : ℝ) : ℂ)) by rw [map_sub, Complex.conj_ofReal],
        Complex.norm_conj]
    exact ⟨conj z, hmem _ (isRoot_conj hz) (by simpa using hneg) hcd, hcd⟩
  · exfalso
    obtain ⟨hl, hh⟩ := re_mem hd
    obtain ⟨h0, h1⟩ := cell_bounds hc.1
    have := hpos z.re ⟨by linarith, by linarith⟩
    rw [eval_of_isRoot_real hz hzero] at this
    exact lt_irrefl _ this
  · exact ⟨z, hmem z hz hup hd, hd⟩

/-- Cells of one depth whose discs share a point are equal. -/
theorem eq_of_disc {c c' : Leaf} (hdep : c.depth = c'.depth) {z : ℂ}
    (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2)
    (hd' : ‖z - ((c'.low + c'.width / 2 : ℝ) : ℂ)‖ < c'.width / 2) : c = c' := by
  obtain ⟨h1, h2⟩ := re_mem hd
  obtain ⟨h3, h4⟩ := re_mem hd'
  have hp : (0 : ℝ) < 2 ^ c.depth := by positivity
  have e1 := low_self c
  have e2 := high_self c
  have e3 := low_self c'
  have e4 := high_self c'
  rw [← hdep] at e3 e4
  have a1 := mul_lt_mul_of_pos_right h1 hp
  have a2 := mul_lt_mul_of_pos_right h2 hp
  have a3 := mul_lt_mul_of_pos_right h3 hp
  have a4 := mul_lt_mul_of_pos_right h4 hp
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  rw [e4] at a4
  have b1 : (c.index : ℝ) < c'.index + 1 := by push_cast at a1 a4; linarith
  have b2 : (c'.index : ℝ) < c.index + 1 := by push_cast at a2 a3; linarith
  have : c.index = c'.index := by
    have := (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact b1 : ((c.index : ℕ) : ℝ) <
      ((c'.index + 1 : ℕ) : ℝ))
    have := (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact b2 : ((c'.index : ℕ) : ℝ) <
      ((c.index + 1 : ℕ) : ℝ))
    omega
  exact leaf_eq hdep this

end Charge

open Charge

/-- The charge bound, for `p > 0` on `[0, 1]` at an admissible degree `N`, with the
one-circle geometry as the hypothesis `hcircle`: at most `∑ level z` rejected cells over upper
roots `z` in the disc on `[0, 1]`, so the greedy tiling has at most `1 + ∑ level z` leaves and
depth at most `max level`. -/
theorem greedy_charge {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval u)
    (hcircle : ∀ c : Leaf, c.index < 2 ^ c.depth →
      (∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
        c.width / 2 ≤ ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖) → LeafPositive N p c) :
    (Rejected N p).ncard ≤ ∑ z ∈ Charge.roots p, Charge.level z ∧
      (Greedy.tiling N p).length ≤ 1 + ∑ z ∈ Charge.roots p, Charge.level z ∧
      ∀ l ∈ Greedy.tiling N p, l.depth ≤ (Charge.roots p).sup Charge.level := by
  have hfin := rejected_finite hN hpos
  have hex : ∀ c, c ∈ hfin.toFinset →
      ∃ z, z ∈ Charge.roots p ∧ ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2 := fun c hc =>
    exists_blame hpos hcircle ((Set.Finite.mem_toFinset hfin).mp hc)
  choose! blame hmem hdisc using hex
  obtain ⟨hcard, hdepth⟩ := charge_card hfin.toFinset (Charge.roots p) blame Charge.level hmem
    (fun c hc => by
      have hz := (Finset.mem_filter.mp (hmem c hc)).2.1
      rw [level_spec hz]
      have := im_lt (hdisc c hc)
      unfold Leaf.width at this
      exact this)
    (fun c hc c' hc' hdep hb => eq_of_disc hdep (hdisc c hc) (hb ▸ hdisc c' hc'))
  rw [← Set.ncard_eq_toFinset_card _ hfin] at hcard
  obtain ⟨-, -, hlen, -⟩ := greedy_tiling hN hfin
  refine ⟨hcard, by omega, fun l hl => ?_⟩
  rcases tiling_depth N p l hl with rfl | ⟨a, ha, hd⟩
  · simp [root]
  · have := hdepth a ((Set.Finite.mem_toFinset hfin).mpr ha)
    omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.charge_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_card

/-- info: 'Navier.Semantics.UnitSign.Charge.level_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Charge.level_spec

/-- info: 'Navier.Semantics.UnitSign.Charge.level_eq_ceil_logb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Charge.level_eq_ceil_logb

/-- info: 'Navier.Semantics.UnitSign.greedy_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.greedy_charge
