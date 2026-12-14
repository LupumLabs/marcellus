import Max.Hypotheses.Electrostatics.KelvinSymmetrySeven
import Max.Hypotheses.Electrostatics.OrdinaryConsequences
import Max.Hypotheses.Electrostatics.SixClassification

/-! # At most one location for a seventh site

Extend an active six-site relation by zero. Its vanishing second
moment identifies the added site as the inversion center. The original
pair laws then determine the center even under arbitrary retuning.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ}

theorem seven_equal_magnitudes_equilibria_finite (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (same : ∀ i j, |q i| = |q j|) :
    {x | Equilibrium p q x}.Finite := by
  by_contra inf
  exact (Ordinary.infinite_all_iff hp hq).mp inf
    (Kelvin.seven_equal_magnitudes_finite size dim hp hq span same)

/-- Allow an independent choice of all seven nonzero strengths at each location. -/
def extensionSites (p : ι → V) : Set V :=
  {z | z ∉ Set.range p ∧ ∃ r : Option ι → ℝ, (∀ i, r i ≠ 0) ∧
    {x | Equilibrium (fun i => i.elim z p) r x}.Infinite}

theorem SixPairing.extension_chord {σ : ι → ι} (H : SixPairing p q σ)
    (size : Fintype.card ι = 6) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    {w : ι → ℝ} (hw : w ∈ zeroRelations p) (active : ∀ i, w i ≠ 0)
    {z : V} (hz : z ∈ extensionSites p) (i : ι) :
    p (σ i) - z = (q (σ i) ^ 2 / q i ^ 2) • (p i - z) := by
  obtain ⟨fresh, r, hr, many⟩ := hz
  let P (i : Option ι) := i.elim z p
  have inj : Function.Injective P := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (fresh ⟨j, h.symm⟩).elim
    · exact (fresh ⟨i, h⟩).elim
    · exact congrArg some (hp h)
  have full : affineSpan ℝ (Set.range P) = ⊤ := by
    apply top_unique
    rw [← span]
    apply affineSpan_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  have card : Fintype.card (Option ι) = 7 := by rw [Fintype.card_option, size]
  obtain ⟨C, k, τ, _, pairs, _⟩ :=
    Kelvin.seven_symmetry card dim inj hr full ((Ordinary.infinite_all_iff inj hr).mp many)
  have lift (v) (hv : v ∈ zeroRelations p) : Relation P (fun l => l.elim 0 v) := by
    obtain ⟨m, b⟩ := mem_moments.mp hv.1
    simp [Relation, Fintype.sum_option, P, m, b]
  have center : k = none := by
    by_contra bad
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp bad
    have test := pairs.center _ (lift w hw) z
    have nz := pairs.positive.ne'
    rw [hj] at test nz
    simp [Fintype.sum_option, P, hw.2 z, nz, active] at test
  subst k
  have away : some i ≠ (none : Option ι) := by simp
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (pairs.away away)
  have law (v) (hv : v ∈ zeroRelations p) :
      r (some i) ^ 2 * v i + r (some j) ^ 2 * v j = 0 := by
    have test := pairs.pair _ (lift v hv) _ away
    rw [hj] at test
    exact test
  have partner : j = σ i := by
    by_contra bad
    have ne : j ≠ i := fun e => pairs.moved away (by rw [hj, e])
    obtain ⟨v, hv, vi, vj⟩ := H.separate i j ne bad
    simpa [vi, vj, hr] using law v hv
  subst j
  have ratio : (-r (some (σ i)) / r (some i)) ^ 2 = q (σ i) ^ 2 / q i ^ 2 := by
    rw [div_pow, neg_sq]
    field_simp [hr, hq]
    apply mul_right_cancel₀ (active (σ i))
    linear_combination q i ^ 2 * law w hw - r (some i) ^ 2 * H.law w hw i
  have eq := (pairs.chord card dim full hr _ away _ rfl).1
  rw [hj, ratio] at eq
  exact eq

private theorem extension_data (size : Fintype.card ι = 6) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | Exceptional p q x}.Infinite) :
    ∃ i j, j ≠ i ∧ ∀ z ∈ extensionSites p,
      p j - z = (q j ^ 2 / q i ^ 2) • (p i - z) := by
  obtain ⟨⟨c, hc⟩, σ, ⟨H, _⟩, _⟩ := six_classification size dim hp hq span inf
  obtain ⟨x, hx⟩ := inf.nonempty
  change Exceptional p q x at hx
  have hw : weight p q x ∈ zeroRelations p := by
    rw [sphere_relations hc, mem_moments]
    exact ((exceptional_iff ..).mp hx).2
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  exact ⟨i, σ i, H.ne i, fun _ hz => H.extension_chord size dim hp hq span hw
    (fun l => div_ne_zero (hq _) (pow_ne_zero _ (dist_ne_zero.mpr (hx.1.1 l)))) hz i⟩

theorem extensionSites_subsingleton (size : Fintype.card ι = 6) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | Exceptional p q x}.Infinite) : (extensionSites p).Subsingleton := by
  obtain ⟨i, j, ne, law⟩ := extension_data size dim hp hq span inf
  intro z hz y hy
  have diff : 1 - q j ^ 2 / q i ^ 2 ≠ 0 := by
    intro e
    have h := law z hz
    rw [← sub_eq_zero.mp e, one_smul] at h
    exact ne (hp (sub_left_injective h))
  apply smul_right_injective V diff
  linear_combination (norm := module) law y hy - law z hz

theorem finite_seventh_extension (size : Fintype.card ι = 6) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (same : ∀ i j, |q i| = |q j|) (inf : {x | Exceptional p q x}.Infinite)
    {z : V} (fresh : z ∉ Set.range p) {r : Option ι → ℝ} (hr : ∀ i, r i ≠ 0) :
    {x | Equilibrium (fun i => i.elim z p) r x}.Finite := by
  by_contra many
  obtain ⟨i, j, ne, law⟩ := extension_data size dim hp hq span inf
  have h := law z ⟨fresh, r, hr, many⟩
  have sq : q j ^ 2 = q i ^ 2 := by rw [← sq_abs, ← sq_abs (q i), same j i]
  rw [sq, div_self (pow_ne_zero 2 (hq i)), one_smul] at h
  exact ne (hp (sub_left_injective h))

end Max.Hypotheses.Electrostatics
