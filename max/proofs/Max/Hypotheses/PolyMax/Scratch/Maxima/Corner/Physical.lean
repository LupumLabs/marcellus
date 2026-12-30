import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Moments

/-! # Exact physical realizability of the cubic corner coefficients

The observation point is the origin, where the vanishing negative pole will be
placed. In the background there is one negative charge on the horizontal axis.
All positions are distinct and avoid the origin. The first three derivatives
of the library potential match a given corner cubic exactly if and only if the
weighted trace is nonnegative and its vanishing forces both odd entries to vanish.
The value at the origin is free. This theorem makes no assertion of stationarity
of the full physical potential at the model's critical point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Physical

open Cubic Taylor Moments Family Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A nonsingular, distinct-site background with the sole negative charge on the axis. -/
structure Background {m : ℕ} (x : Fin (m + 1) → Plane) (q : Fin (m + 1) → ℝ) : Prop where
  inj : Function.Injective x
  away : ∀ i, x i ≠ 0
  mark : x 0 1 = 0
  neg : q 0 < 0
  pos : ∀ i ≠ 0, 0 < q i

/-- Exact agreement of the first three derivatives with a physical background
using m positive sites and a fixed negative at (-2,0). -/
def Fixed (p : Data) (m : ℕ) : Prop :=
  ∃ (x : Fin (m + 1) → Plane) (q : Fin (m + 1) → ℝ), Background x q ∧
    x 0 = !₂[-2, 0] ∧ jet (Kelvin.potential x q) = jet (poly p)

/-- Exact agreement with some physical background, allowing any number of sites
and any nonzero position for the negative charge on the axis. -/
def Realizable (p : Data) : Prop :=
  ∃ (m : ℕ) (x : Fin (m + 1) → Plane) (q : Fin (m + 1) → ℝ),
    Background x q ∧ jet (Kelvin.potential x q) = jet (poly p)

/-- The admissible coefficient condition for exact Taylor jets. -/
def Admissible (p : Data) : Prop :=
  0 ≤ p.a + 2 * p.d ∧ (p.a + 2 * p.d = 0 → p.b = 0 ∧ p.m = 0)

/-- The weighted trace in the bilinear slot. -/
def trace (J : Jet) : ℝ := J.2.1 ex ex + 2 * J.2.1 ey ey

private theorem trace_atom {z : Plane} (hz : z ≠ 0) (q : ℝ) :
    trace (atom z (q / ‖z‖ ^ 3)) = 3 * q * z 1 ^ 2 / ‖z‖ ^ 5 := by
  simp only [trace, atom, Cubic.dot]
  norm_num [ex, ey]
  have ne := norm_ne_zero_iff.mpr hz
  field_simp
  linear_combination -3 * q * Ellipse.norm_sq z

/-- Weighted trace of the actual physical background at the origin. This identity
allows any signs and arbitrary numbers of sites. -/
theorem physical_trace {ι : Type*} [Fintype ι] {x : ι → Plane} (hx : ∀ i, x i ≠ 0)
    (q : ι → ℝ) :
    trace (jet (Kelvin.potential x q)) = ∑ i, 3 * q i * (x i 1) ^ 2 / ‖x i‖ ^ 5 := by
  rw [jet_potential hx]
  simp only [trace, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => trace_atom (hx i) (q i)

variable {m : ℕ} {x : Fin (m + 1) → Plane} {q : Fin (m + 1) → ℝ} {p : Data}

private theorem axis_odd (hx : ∀ i, x i ≠ 0) (eq : jet (Kelvin.potential x q) = jet (poly p))
    (axis : ∀ i, x i 1 = 0) : p.b = 0 ∧ p.m = 0 := by
  rw [jet_potential hx, jet_poly] at eq
  have b := congrArg (fun J : Jet => J.2.1 ex ey) eq
  have m' := congrArg (fun J : Jet => J.1 ey) eq
  simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, target, form, atom,
    Cubic.dot] at b m'
  norm_num [ex, ey, axis] at b m'
  exact ⟨b.symm, m'.symm⟩

/-- Every exact background satisfies the trace test. Equality also forces every
positive site onto the axis, which kills the mixed Hessian and vertical gradient. -/
theorem necessary (bg : Background x q) (eq : jet (Kelvin.potential x q) = jet (poly p)) :
    Admissible p ∧ (p.a + 2 * p.d = 0 → ∀ i, x i 1 = 0) := by
  let t (i : Fin (m + 1)) := 3 * q i * (x i 1) ^ 2 / ‖x i‖ ^ 5
  have ht : p.a + 2 * p.d = ∑ i, t i := by
    rw [← show trace (jet (Kelvin.potential x q)) = ∑ i, t i from physical_trace bg.away q, eq,
      jet_poly]
    simp [trace, target, form, ex, ey]
  have pos (i : Fin (m + 1)) (hy : x i 1 ≠ 0) : 0 < t i := by
    have hi : i ≠ 0 := by rintro rfl; exact hy bg.mark
    have qi := bg.pos i hi
    have off := bg.away i
    unfold t
    positivity
  have nn (i : Fin (m + 1)) (_ : i ∈ Finset.univ) : 0 ≤ t i := by
    by_cases hy : x i 1 = 0
    · simp [t, hy]
    exact (pos i hy).le
  have line (zero : p.a + 2 * p.d = 0) (i : Fin (m + 1)) : x i 1 = 0 := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg nn).mp (ht.symm.trans zero) i
      (Finset.mem_univ i)
    exact by_contra fun ne => (pos i ne).ne' z
  exact ⟨⟨(Finset.sum_nonneg nn).trans_eq ht.symm,
    fun h => axis_odd bg.away eq (line h)⟩, line⟩

private theorem weighted (hx : Function.Injective x) (away : ∀ i, x i ≠ 0)
    (mark : x 0 1 = 0) {w : Fin (m + 1) → ℝ} (neg : w 0 < 0)
    (pos : ∀ i ≠ 0, 0 < w i) : Background x (charges x w) := by
  have norm (i) := pow_pos (norm_pos_iff.mpr (away i)) 3
  exact ⟨hx, away, mark, mul_neg_of_neg_of_pos neg (norm 0),
    fun i hi => mul_pos (pos i hi) (norm i)⟩

/-- Exact realization with three positives in the equality case. -/
theorem on_axis (tr : p.a + 2 * p.d = 0) (hb : p.b = 0) (hm : p.m = 0) : Fixed p 3 := by
  obtain ⟨t, neg, pos⟩ := axis_signs (-p.d) p.l p.c
  refine ⟨axis, charges axis (weights (-p.d) p.l p.c t), ?_, axis_mark, ?_⟩
  · exact weighted axis_inj axis_ne (axis_height 0) neg pos
  rw [jet_weights axis_ne, axis_sum, jet_poly, hb, hm, neg_neg]
  congr 1
  linarith

/-- All eight positions of the positive-trace construction. -/
def sites (r h k : ℝ) := Fin.append axis (flank r h k)

/-- Weights at zero for the eight positions. -/
def masses (W l c t S r h k : ℝ) := Fin.append (weights W l c t) (shares S r h k)

/-- Physical signs and separation of the combined configuration. -/
theorem valid {S r h k W l c t : ℝ} (hS : 0 < S) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (neg : weights W l c t 0 < 0) (pos : ∀ i ≠ 0, 0 < weights W l c t i) :
    Background (m := 7) (sites r h k) (charges (sites r h k) (masses W l c t S r h k)) := by
  apply weighted (append_inj hh hk r) (append_ne hh hk r) (by rfl)
  · exact neg
  intro i hi
  change 0 < Fin.append _ _ (show Fin (4 + 4) from i)
  induction i using Fin.addCases (m := 4) (n := 4) with
  | left i =>
    rw [Fin.append_left]
    exact pos i (fun e => hi (e ▸ rfl))
  | right i =>
    rw [Fin.append_right]
    exact shares_pos hS (by linarith) (by linarith) r i

/-- Exact derivative calculation for all parameters of the eight-site construction. -/
theorem realize {S r h k W t : ℝ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (tr : 6 * S = p.a + 2 * p.d) (mix : 3 * S * r = p.b) (vert : S * (h - k) = p.m)
    (mass : W = p.a + p.d - S * (2 + r ^ 2)) :
    jet (Kelvin.potential (sites r h k)
      (charges (sites r h k) (masses W p.l p.c t S r h k))) = jet (poly p) := by
  unfold sites masses
  rw [jet_weights (append_ne hh hk r), jet_poly]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [axis_sum, flank_sum _ _ (by linarith : 0 < h) (by linarith : 0 < k),
    target_add, mix, vert]
  congr 1 <;> linarith only [tr, mass]

/-- Exact realization with seven positives for arbitrary coefficients of positive
weighted trace. No restriction on the signs of the other five coefficients is needed. -/
theorem off_axis (tr : 0 < p.a + 2 * p.d) : Fixed p 7 := by
  let S := (p.a + 2 * p.d) / 6
  let r := p.b / (3 * S)
  let h := 1 + |p.m / S| + p.m / S
  let k := 1 + |p.m / S|
  let W := p.a + p.d - S * (2 + r ^ 2)
  have hS : 0 < S := by unfold S; positivity
  have hh : 1 ≤ h := by unfold h; linarith only [neg_le_abs (p.m / S)]
  have hk : 1 ≤ k := by unfold k; linarith only [abs_nonneg (p.m / S)]
  obtain ⟨t, neg, pos⟩ := axis_signs W p.l p.c
  refine ⟨sites r h k, charges (sites r h k) (masses W p.l p.c t S r h k),
    valid hS hh hk neg pos, rfl, realize hh hk ?_ ?_ ?_ rfl⟩
  · unfold S
    ring
  · exact mul_div_cancel₀ p.b (by positivity)
  · unfold h k
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hS.ne']

/-- The exact classification, with a bound of seven positive sites in the converse. -/
theorem classification (p : Data) :
    Realizable p ↔ Admissible p := by
  constructor
  · rintro ⟨m, x, q, bg, eq⟩
    exact (necessary bg eq).1
  rintro ⟨tr, van⟩
  rcases tr.eq_or_lt with h | h
  · obtain ⟨hb, hm⟩ := van h.symm
    obtain ⟨x, q, bg, _, eq⟩ := on_axis h.symm hb hm
    exact ⟨3, x, q, bg, eq⟩
  obtain ⟨x, q, bg, _, eq⟩ := off_axis h
  exact ⟨7, x, q, bg, eq⟩

/-- Exact Taylor jets of the counterexample family start strictly above t = 1. -/
theorem family_iff (t : ℝ) : Realizable (family t) ↔ 1 < t := by
  rw [classification]
  norm_num [Admissible, family]
  constructor
  · rintro ⟨h, ne⟩
    by_contra! h'
    exact ne (by linarith)
  intro h
  constructor <;> linarith

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Physical
