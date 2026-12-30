import Max.Hypotheses.PolyMax.Lone.Dual.Rigid
import Mathlib.Topology.Order.Compact

/-! # Chords of a chart: the two-point inequality without derivatives

Rigidity (`Dual.Rigid`) is a strict comparison: the potential of the
charges of one equilibrium is smaller there than at another. Scale the
charges of a point so that their potential at the point is 1. This file
proves the weak form of the comparison, that the potential of the
scaled charges of one point is at least 1 at another point, when the
two points are the ends of a chord of a chart. No derivative is used.
The weak form alone does not give rigidity.

Write u for the vector of the inverse distances of a point from the
sites, so the potential of charges at the point is their pairing with
u. A path of points y t, 0 ≤ t ≤ 1, is a chord of the chart with centre
O when u (y t) = O + σ t • (A + t • B) with σ positive, and a chord of
the parallel chart along D when u (y t) = A + t • B + φ t • D. Let q t
be charges with potential 1 at y t, for 0 < t < 1, such that the
potential of q t at y r is at least 1 for r near t: the point y t is a
local minimum of its own potential along the path. Let q be continuous
on [0, 1], and σ or φ as well. If the charges q t, 0 < t < 1, pair with
O to less than 1 (`Chord.central`), or with D to a positive number
(`Chord.parallel`), then the potential of q 0 at y 1 is at least 1.
Nothing else is asked at the ends of the path.

Both are cases of statements on vectors: u t may be any vectors, with
the pairing of q t and u r in place of the potential
(`Chord.central_pairing`, `Chord.parallel_pairing`); the potential is
the pairing with the inverse distances (`Chord.pairing`). Charges that
are a combination of fixed patterns pair in the same way with the
potentials of the patterns (`Chord.pattern`).

The proof is in one variable. Fix charges c and write U t for their
potential at y t. For the centre O, U t = k + σ t (a + t b) with k the
pairing of c with O, so (U t − 1) / σ t is affine in t plus
(1 − k) θ t, with θ = −1/σ. For the direction D, U t − 1 is affine in t
plus w θ t, with θ = φ and w the pairing of c with D. For the charges
q s, 0 < s < 1, the coefficient of θ is positive, and the minimum at
y s gives θ a supporting line from below near s. A continuous function
g on [a, b] with a supporting line from below near each point of
(a, b), and with g a ≤ g r for r just to the right of a, has g a ≤ g b
(`Chord.rise`: at a point before b where g is largest on [a, b], g
takes that largest value again further to the right, so the last such
point is b). Applied to θ minus the line of the point y s, this bounds
θ 1 by that line for each s in (0, 1), and the charges q 0 inherit the
bound by continuity (`Chord.lift`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Dual.Chord

open Electrostatics Set Filter Topology

set_option autoImplicit false
noncomputable section

/-- Let g be continuous on [a, b], with a supporting line from below near each point of
(a, b), and with g a ≤ g r for r to the right of a near a. Then g a ≤ g b. -/
theorem rise {g : ℝ → ℝ} {a b : ℝ} (ab : a < b) (cont : ContinuousOn g (Icc a b))
    (inner : ∀ t ∈ Ioo a b, ∃ μ : ℝ, ∀ᶠ r in 𝓝 t, g t + μ * (r - t) ≤ g r)
    (left : ∀ᶠ r in 𝓝[>] a, g a ≤ g r) : g a ≤ g b := by
  by_contra h
  rw [not_le] at h
  obtain ⟨m,hm,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) cont
  have le_top (r : ℝ) (hr : r ∈ Icc a b) : g r ≤ g m := isMaxOn_iff.mp top r hr
  have cpt : IsCompact (Icc a b ∩ g ⁻¹' {g m}) :=
    isCompact_Icc.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s,hs⟩ : ∃ s : ℝ, s = sSup (Icc a b ∩ g ⁻¹' {g m}) := ⟨_,rfl⟩
  obtain ⟨⟨sa,sb⟩,gs⟩ : s ∈ Icc a b ∩ g ⁻¹' {g m} := hs ▸ cpt.sSup_mem ⟨m,hm,rfl⟩
  have gs' : g s = g m := gs
  have sb' : s < b := by
    refine lt_of_le_of_ne sb fun e => ?_
    rw [e] at gs'
    linarith [le_top a (left_mem_Icc.mpr ab.le)]
  obtain ⟨r,sr,rb,hr⟩ : ∃ r : ℝ, s < r ∧ r < b ∧ g m ≤ g r := by
    rcases eq_or_lt_of_le sa with e | as
    · obtain ⟨r,h1,h2⟩ := (left.and (Ioo_mem_nhdsGT ab)).exists
      refine ⟨r,?_,h2.2,?_⟩
      · rw [← e]
        exact h2.1
      · rw [← gs',← e]
        exact h1
    · obtain ⟨μ,hμ⟩ := inner s ⟨as,sb'⟩
      have nb : ∀ᶠ r in 𝓝 s, g s + μ * (r - s) ≤ g r ∧ r ∈ Ioo a b :=
        hμ.and (Ioo_mem_nhds as sb')
      rcases le_or_gt 0 μ with μ0 | μ0
      · obtain ⟨r,⟨h1,h2⟩,h3⟩ :=
          ((nb.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi s))).exists
        refine ⟨r,h3,h2.2,?_⟩
        have := mul_nonneg μ0 (sub_nonneg.mpr (le_of_lt h3))
        linarith
      · obtain ⟨r,⟨h1,h2⟩,h3⟩ :=
          ((nb.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio s))).exists
        have := mul_pos_of_neg_of_neg μ0 (sub_neg.mpr h3)
        linarith [le_top r (Ioo_subset_Icc_self h2)]
  have mem : r ∈ Icc a b ∩ g ⁻¹' {g m} :=
    ⟨⟨sa.trans sr.le,rb.le⟩,le_antisymm (le_top r ⟨sa.trans sr.le,rb.le⟩) hr⟩
  exact absurd (le_csSup cpt.bddAbove mem) (not_le.mpr (hs ▸ sr))

/-- Let α, β, w and θ be continuous on [0, 1] with w positive on (0, 1), and write
G s t = α s + t β s + w s θ t. If G s s = 0 and G s t ≥ 0 for t near s, for each s in (0, 1),
then G 0 1 ≥ 0. -/
theorem lift {α β w θ : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1)) (hθ : ContinuousOn θ (Icc 0 1))
    (pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < w s)
    (zero : ∀ s ∈ Ioo (0 : ℝ) 1, α s + s * β s + w s * θ s = 0)
    (near : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ t in 𝓝 s, 0 ≤ α s + t * β s + w s * θ t) :
    0 ≤ α 0 + β 0 + w 0 * θ 1 := by
  have each (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ α s + β s + w s * θ 1 := by
    have ws := pos s hs
    have e0 : (α s + s * β s) / w s + θ s = 0 := by
      have z := zero s hs
      field_simp
      linarith
    have key : (α s + s * β s) / w s + θ s ≤ (α s + 1 * β s) / w s + θ 1 := by
      refine rise (g := fun t => (α s + t * β s) / w s + θ t) hs.2 ?_ ?_ ?_
      · exact ((continuous_const.add (continuous_id.mul continuous_const)).div_const
          _).continuousOn.add (hθ.mono (Icc_subset_Icc_left hs.1.le))
      · intro t ht
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans ht.1,ht.2⟩
        have wt := pos t ht'
        have h1 : θ t = -(α t + t * β t) * (w t)⁻¹ := by
          have z := zero t ht'
          field_simp
          linarith
        refine ⟨β s / w s - β t / w t,?_⟩
        filter_upwards [near t ht'] with r hr
        have h2 : -(α t + r * β t) * (w t)⁻¹ ≤ θ r := by
          rw [← div_eq_mul_inv,div_le_iff₀ wt]
          linarith
        simp only [div_eq_mul_inv]
        rw [h1]
        linarith
      · filter_upwards [(near s hs).filter_mono nhdsWithin_le_nhds] with r hr
        have e : (α s + r * β s + w s * θ r) / w s = (α s + r * β s) / w s + θ r := by
          field_simp
        rw [e0,← e]
        exact div_nonneg hr ws.le
    rw [e0] at key
    have e1 : w s * ((α s + 1 * β s) / w s + θ 1) = α s + β s + w s * θ 1 := by
      field_simp
    rw [← e1]
    exact mul_nonneg ws.le key
  have hc : ContinuousOn (fun s => α s + β s + w s * θ 1) (Icc 0 1) :=
    (hα.add hβ).add (hw.mul continuousOn_const)
  have sub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono 0 Ioo_subset_Icc_self
  refine ge_of_tendsto ((hc 0 (left_mem_Icc.mpr zero_le_one)).mono_left sub) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs using each s hs

variable {κ : Type*} [Fintype κ] {q u : ℝ → κ → ℝ} {A B : κ → ℝ}

/-- Let u t and q t be vectors, q continuous in t on [0, 1], such that for 0 < t < 1 the
pairing of q t with u t is 1 and that with u r is at least 1 for r near t. Let u t be of the
form O + σ t (A + t B), with σ positive and continuous. If the vectors q t, 0 < t < 1, pair
with O to less than 1, then q 0 pairs with u 1 to at least 1. -/
theorem central_pairing {σ : ℝ → ℝ} {O : κ → ℝ}
    (unit : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ i, q t i * u t i = 1)
    (own : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝 t, 1 ≤ ∑ i, q t i * u r i)
    (charge : ∀ i, ContinuousOn (fun t => q t i) (Icc 0 1))
    (scale : ContinuousOn σ (Icc 0 1)) (pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (below : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ i, q t i * O i < 1)
    (chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, u t i = O i + σ t * (A i + t * B i)) :
    1 ≤ ∑ i, q 0 i * u 1 i := by
  have value (c : κ → ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∑ i, c i * u t i =
      ∑ i, c i * O i + σ t * (∑ i, c i * A i + t * ∑ i, c i * B i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [chart t ht i]
      ring
  have one := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h := lift (α := fun r => ∑ i, q r i * A i) (β := fun r => ∑ i, q r i * B i)
    (w := fun r => 1 - ∑ i, q r i * O i) (θ := fun t => -(σ t)⁻¹)
    (continuousOn_finsetSum _ fun i _ => (charge i).mul continuousOn_const)
    (continuousOn_finsetSum _ fun i _ => (charge i).mul continuousOn_const)
    (continuousOn_const.sub (continuousOn_finsetSum _ fun i _ =>
      (charge i).mul continuousOn_const))
    (scale.inv₀ fun t ht => (pos t ht).ne').neg (fun r hr => sub_pos.mpr (below r hr))
    (fun r hr => ?_) fun r hr => ?_
  · have σ1 := pos 1 one
    have e1 : (1 - ∑ i, q 0 i * O i) * -(σ 1)⁻¹ = -((1 - ∑ i, q 0 i * O i) / σ 1) := by
      ring
    rw [e1] at h
    have le : (1 - ∑ i, q 0 i * O i) / σ 1 ≤ ∑ i, q 0 i * A i + ∑ i, q 0 i * B i := by
      linarith
    rw [div_le_iff₀ σ1] at le
    rw [value _ 1 one]
    linarith
  · have hr' := Ioo_subset_Icc_self hr
    have σr := pos r hr'
    have u := unit r hr
    rw [value _ r hr'] at u
    field_simp
    linarith
  · filter_upwards [own r hr,Icc_mem_nhds hr.1 hr.2] with t ht tI
    have σt := pos t tI
    rw [value _ t tI] at ht
    have le : (1 - ∑ i, q r i * O i) / σ t ≤ ∑ i, q r i * A i + t * ∑ i, q r i * B i := by
      rw [div_le_iff₀ σt]
      linarith
    have e1 : (1 - ∑ i, q r i * O i) * -(σ t)⁻¹ = -((1 - ∑ i, q r i * O i) / σ t) := by
      ring
    rw [e1]
    linarith

/-- Let u t and q t be vectors, q continuous in t on [0, 1], such that for 0 < t < 1 the
pairing of q t with u t is 1 and that with u r is at least 1 for r near t. Let u t be of the
form A + t B + φ t D, with φ continuous. If the vectors q t, 0 < t < 1, pair with D to a
positive number, then q 0 pairs with u 1 to at least 1. -/
theorem parallel_pairing {φ : ℝ → ℝ} {D : κ → ℝ}
    (unit : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ i, q t i * u t i = 1)
    (own : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝 t, 1 ≤ ∑ i, q t i * u r i)
    (charge : ∀ i, ContinuousOn (fun t => q t i) (Icc 0 1))
    (height : ContinuousOn φ (Icc 0 1))
    (above : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ∑ i, q t i * D i)
    (chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, u t i = A i + t * B i + φ t * D i) :
    1 ≤ ∑ i, q 0 i * u 1 i := by
  have value (c : κ → ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∑ i, c i * u t i =
      ∑ i, c i * A i + t * ∑ i, c i * B i + φ t * ∑ i, c i * D i := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [chart t ht i]
      ring
  have one := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h := lift (α := fun r => ∑ i, q r i * A i - 1)
    (β := fun r => ∑ i, q r i * B i) (w := fun r => ∑ i, q r i * D i) (θ := φ)
    ((continuousOn_finsetSum _ fun i _ => (charge i).mul continuousOn_const).sub
      continuousOn_const)
    (continuousOn_finsetSum _ fun i _ => (charge i).mul continuousOn_const)
    (continuousOn_finsetSum _ fun i _ => (charge i).mul continuousOn_const) height above
    (fun r hr => ?_) fun r hr => ?_
  · rw [value _ 1 one]
    linarith
  · have u := unit r hr
    rw [value _ r (Ioo_subset_Icc_self hr)] at u
    linarith
  · filter_upwards [own r hr,Icc_mem_nhds hr.1 hr.2] with t ht tI
    rw [value _ t tI] at ht
    linarith

variable {s : κ → Space} {y : ℝ → Space}

/-- The potential of charges at a point is their pairing with the inverse distances of the
point from the sites. -/
theorem pairing (s : κ → Space) (c : κ → ℝ) (x : Space) :
    Kelvin.potential s c x = ∑ i, c i * (dist x (s i))⁻¹ :=
  Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _

/-- Let y t be points and q t charges, continuous in t on [0, 1], such that for 0 < t < 1 the
potential of q t is 1 at y t and at least 1 at y r for r near t. Let the inverse distances of
y t from the sites be of the form O + σ t (A + t B), with σ positive and continuous. If the
charges q t, 0 < t < 1, pair with O to less than 1, then the potential of q 0 at y 1 is at
least 1. -/
theorem central {σ : ℝ → ℝ} {O : κ → ℝ}
    (unit : ∀ t ∈ Ioo (0 : ℝ) 1, Kelvin.potential s (q t) (y t) = 1)
    (own : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝 t, 1 ≤ Kelvin.potential s (q t) (y r))
    (charge : ∀ i, ContinuousOn (fun t => q t i) (Icc 0 1))
    (scale : ContinuousOn σ (Icc 0 1)) (pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (below : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ i, q t i * O i < 1)
    (chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      (dist (y t) (s i))⁻¹ = O i + σ t * (A i + t * B i)) :
    1 ≤ Kelvin.potential s (q 0) (y 1) := by
  simp only [pairing] at unit own ⊢
  exact central_pairing unit own charge scale pos below chart

/-- Let y t be points and q t charges, continuous in t on [0, 1], such that for 0 < t < 1 the
potential of q t is 1 at y t and at least 1 at y r for r near t. Let the inverse distances of
y t from the sites be of the form A + t B + φ t D, with φ continuous. If the charges q t,
0 < t < 1, pair with D to a positive number, then the potential of q 0 at y 1 is at least
1. -/
theorem parallel {φ : ℝ → ℝ} {D : κ → ℝ}
    (unit : ∀ t ∈ Ioo (0 : ℝ) 1, Kelvin.potential s (q t) (y t) = 1)
    (own : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ r in 𝓝 t, 1 ≤ Kelvin.potential s (q t) (y r))
    (charge : ∀ i, ContinuousOn (fun t => q t i) (Icc 0 1))
    (height : ContinuousOn φ (Icc 0 1))
    (above : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ∑ i, q t i * D i)
    (chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      (dist (y t) (s i))⁻¹ = A i + t * B i + φ t * D i) :
    1 ≤ Kelvin.potential s (q 0) (y 1) := by
  simp only [pairing] at unit own ⊢
  exact parallel_pairing unit own charge height above chart

/-- Charges that are a combination of the patterns b j with coefficients c have as potential
the combination of the potentials of the patterns. -/
theorem pattern {ι : Type*} [Fintype ι] (s : κ → Space) (b : ι → κ → ℝ) (c : ι → ℝ)
    (x : Space) : Kelvin.potential s (fun i => ∑ j, c j * b j i) x =
      ∑ j, c j * Kelvin.potential s (b j) x := by
  simp only [Kelvin.potential,Finset.sum_div,Finset.mul_sum,mul_div_assoc]
  exact Finset.sum_comm

end

end Max.Hypotheses.PolyMax.Lone.Dual.Chord
