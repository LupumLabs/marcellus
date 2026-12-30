import Max.Field.Inductor

/-! The integrated voltage law evaluated at a proposed field and circuit state. -/

namespace Max.Field.Inductor

open Energy Port

set_option autoImplicit false
noncomputable section

variable {E : Type}

/-- Error in Ampere's law at a proposed endpoint, before projecting
along the winding. Keep the current term even when the pickup is zero. -/
def defect (t : Tap) (i x : ℝ) :=
  (t.free.load * (t.free.old + x) - t.free.store * t.free.old -
    t.free.curl + i * t.weight) / t.free.load

theorem defect_exact (t : Tap) (i x : ℝ) : defect t i x = x - (t.driven i).new := by
  obtain ⟨sum, eq⟩ := Step.equation (t.driven_realized i)
  rw [sum] at eq
  rw [defect, div_eq_iff (t.free.load_pos t.realized.1).ne']
  simp only [Tap.driven] at eq ⊢
  unfold Edge.load at eq ⊢
  linarith

def projected (t : Tap) (s i x : ℝ) := 2 * s * t.weight * defect t i x

/-- Signed numerator before dividing by the common transverse area and
load. The insulator update absorbs the factor dt/ε into its coefficients. -/
def numerator (t : Tap) (area length turns push i x : ℝ) :=
  turns * length * ((push * t.free.load * (t.free.old + x) -
    push * t.free.store * t.free.old - push * t.free.curl) * area + push * turns * i)

theorem common_divisor (w : E → Tap) (members : Finset E) (turns length push x : E → ℝ)
    {area load volume : ℝ} (ha : 0 < area)
    (fit : ∀ k ∈ members, volume = area * length k ∧ (w k).weight = turns k / area ∧
      load = push k * (w k).free.load ∧ 0 < push k) (dt i : ℝ) :
    ∑ k ∈ members, projected (w k) (dt * volume / 4) i (x k) =
      dt / 2 * ((∑ k ∈ members, numerator (w k) area (length k) (turns k) (push k) i (x k)) /
        area / load) := by
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨cell, density, common, hp⟩ := fit k hk
  have hl := (w k).free.load_pos (w k).realized.1
  rw [projected, defect, numerator, cell, density, common]
  field_simp
  ring

/-- With no injected current the transverse area drops out. Edges of
different lengths and areas can cancel at the same load. -/
theorem silent_divisor (w : E → Tap) (members : Finset E) (turns length area push x : E → ℝ)
    {load volume : ℝ} (fit : ∀ k ∈ members, volume = area k * length k ∧
      (w k).weight = turns k / area k ∧ load = push k * (w k).free.load ∧
      0 < push k ∧ 0 < area k) (dt : ℝ) :
    ∑ k ∈ members, projected (w k) (dt * volume / 4) 0 (x k) =
      dt / 2 * ((∑ k ∈ members, numerator (w k) 1 (length k) (turns k) (push k) 0 (x k)) /
        load) := by
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨cell, density, common, hp, ha⟩ := fit k hk
  have hl := (w k).free.load_pos (w k).realized.1
  rw [projected, defect, numerator, cell, density, common]
  field_simp
  ring

variable {G : Type} [Fintype E] [Fintype G] [DecidableEq G]

def measured (w : E → Tap) (s : ℝ) (x : E → ℝ) :=
  ∑ k, 2 * s * (w k).weight * ((w k).free.old + x k)

theorem projected_sum (w : E → Tap) (s i : ℝ) (x : E → ℝ) :
    measured w s x - terminal w s i = ∑ k, projected (w k) s i (x k) := by
  unfold measured terminal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(Step.equation ((w k).driven_realized i)).1, projected, defect_exact, ← mul_sub]
  change _ * ((_ + _) - ((w k).free.old + _)) = _
  ring

def uncertainty (w : E → Tap) (s i : ℝ) (x : E → ℝ) :=
  ∑ k, |projected (w k) s i (x k)|

/-- The first pass can use the absolute error of each edge. -/
theorem pickup_bound (w : E → Tap) (s i : ℝ) (x : E → ℝ) :
    |measured w s x - terminal w s i| ≤ uncertainty w s i x := by
  rw [projected_sum]
  exact Finset.abs_sum_le_sum_abs ..

def grouped (w : E → Tap) (s i : ℝ) (x : E → ℝ) (group : E → G) :=
  ∑ g, |∑ k ∈ Finset.univ.filter (fun k => group k = g), projected (w k) s i (x k)|

theorem grouped_bound (w : E → Tap) (s i : ℝ) (x : E → ℝ) (group : E → G) :
    |measured w s x - terminal w s i| ≤ grouped w s i x group := by
  rw [projected_sum, ← Finset.sum_fiberwise Finset.univ group]
  exact Finset.abs_sum_le_sum_abs ..

/-- A successful first pass needs no sorting. Every regrouping can only
decrease the bound that enters the relative checks. -/
theorem regrouping (w : E → Tap) (s i : ℝ) (x : E → ℝ) (group : E → G) :
    grouped w s i x group ≤ uncertainty w s i x := by
  rw [uncertainty, ← Finset.sum_fiberwise Finset.univ group]
  exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..

/-- A measured zero pickup establishes zero induction if the signed
errors also cancel at each common divisor. -/
theorem from_rest (w : E → Tap) (s loss l : ℝ) (x : E → ℝ) (group : E → G)
    (hz : measured w s x = 0) (he : grouped w s 0 x group = 0) :
    source w s = 0 ∧ Port.current w s loss = 0 ∧ midpoint w s loss l 0 = 0 := by
  have h := grouped_bound w s 0 x group
  rw [terminal_law, hz, he, zero_mul, sub_zero, zero_sub, abs_neg, abs_nonpos_iff] at h
  simp [h, Port.current, midpoint]

/-- A live midpoint can discharge a coil completely. Use a single
bound of zero if the signed errors cancel across divisor groups. -/
theorem signed_sum (w : E → Tap) (group : E → G) (turns length push x : E → ℝ)
    (area load : G → ℝ) {volume : ℝ} (dt i : ℝ) (ha : ∀ g, 0 < area g)
    (fit : ∀ k, volume = area (group k) * length k ∧
      (w k).weight = turns k / area (group k) ∧
      load (group k) = push k * (w k).free.load ∧ 0 < push k)
    (cancel : ∑ g, (∑ k ∈ Finset.univ.filter (fun k => group k = g),
      numerator (w k) (area g) (length k) (turns k) (push k) i (x k)) / area g / load g = 0) :
    grouped w (dt * volume / 4) i x (fun _ => ()) = 0 := by
  have errors : ∑ k, projected (w k) (dt * volume / 4) i (x k) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ group]
    refine Eq.trans ?_ ((congrArg (fun z => dt / 2 * z) cancel).trans (mul_zero _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ =>
      common_divisor w _ turns length push x (load := load g) (volume := volume) (ha g) ?_ dt i
    intro k hk
    rw [← (Finset.mem_filter.mp hk).2]
    exact fit k
  simp [grouped, errors]

/-- With no drive, signed fractions from different load groups can
cancel. A zero total and zero measured pickup imply no induction. -/
theorem silent_sum (w : E → Tap) (group : E → G) (turns length area push x : E → ℝ)
    (load : G → ℝ) {volume : ℝ} (dt loss l : ℝ)
    (fit : ∀ k, volume = area k * length k ∧
      (w k).weight = turns k / area k ∧ load (group k) = push k * (w k).free.load ∧
      0 < push k ∧ 0 < area k)
    (cancel : ∑ g, (∑ k ∈ Finset.univ.filter (fun k => group k = g),
      numerator (w k) 1 (length k) (turns k) (push k) 0 (x k)) / load g = 0)
    (hz : measured w (dt * volume / 4) x = 0) :
    let s := dt * volume / 4
    source w s = 0 ∧ Port.current w s loss = 0 ∧ midpoint w s loss l 0 = 0 := by
  intro s
  have errors : ∑ k, projected (w k) s 0 (x k) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ group]
    refine Eq.trans ?_ ((congrArg (fun z => dt / 2 * z) cancel).trans (mul_zero _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ =>
      silent_divisor w _ turns length area push x (load := load g) (volume := volume) ?_ dt
    intro k hk
    rw [← (Finset.mem_filter.mp hk).2]
    exact fit k
  apply from_rest w s loss l x (fun _ => ()) hz
  simp [grouped, errors]

/-- Two periodic unit edges, dt = 1/2, R = L = 1. Both store/load
quotients lie strictly within half an ulp of the same binary64 value.
Using that value would erase an induced current of about 1/48 A. -/
theorem opposed_conductors :
    let q : ℝ := 6004799503160660 / 2^52
    ∃ (w : Bool → Tap) (x : Bool → ℝ),
      (∀ k, |(w k).free.store / (w k).free.load - q| < 1 / 2^53) ∧
      (∀ k, x k = (q - 1) * (w k).free.old) ∧
      measured w (1/8) x = 0 ∧ 0 < grouped w (1/8) 0 x id ∧
      1/49 < midpoint w (1/8) (1/2) 1 0 ∧ midpoint w (1/8) (1/2) 1 0 < 1/48 := by
  intro q
  let cell (a σ : ℝ) : Edge := ⟨4, σ, 0, a, 0, 0⟩
  obtain ⟨p, hp, wp⟩ := Tap.preview (cell (2^50) (2 + 1/2^50))
    (by norm_num [cell, Edge.Admissible]) rfl 1
  obtain ⟨n, hn, wn⟩ := Tap.preview (cell (-(2^50)) (2 + 1/2^49))
    (by norm_num [cell, Edge.Admissible]) rfl 1
  let w (k : Bool) := if k then p else n
  let x (k : Bool) := (q - 1) * (w k).free.old
  have zero : measured w (1/8) x = 0 := by
    norm_num [measured, Fintype.sum_bool, x, w, hp, hn, wp, wn, cell, q]
  have pos : 0 < source w (1/8) := by
    norm_num [source, Fintype.sum_bool, Tap.emf, Tap.free_twice, w, hp, hn, wp, wn, cell, Edge.load]
  refine ⟨w, x, ?_, fun _ => rfl, zero, ?_, ?_⟩
  · intro k
    cases k <;> norm_num [w, hp, hn, cell, Edge.load, q, abs_lt]
  · have h := grouped_bound w (1/8) 0 x id
    rw [terminal_law, zero_mul, sub_zero, zero, zero_sub, abs_neg, abs_of_pos pos] at h
    exact lt_of_lt_of_le pos h
  · norm_num [midpoint, source, impedance, Fintype.sum_bool, Tap.emf, Tap.feedback,
      Tap.free_twice, w, hp, hn, wp, wn, cell, Edge.load]

/-- Keep loads 3 and 6 fixed while perturbing the second stored
coefficient. At δ = 0 the nonzero defects cancel. A smaller store
leaves a live endpoint despite identical measured voltage. -/
theorem connected_discharge (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1 / 2^50) :
    ∃ (w : Bool → Tap) (x : Bool → ℝ),
      measured w (1/8) x = -1/8 ∧
      projected (w true) (1/8) 1 (x true) = -1 / 2^54 ∧
      projected (w false) (1/8) 1 (x false) = 1 / 2^54 - δ/6 ∧
      midpoint w (1/8) (7/8) (1/2) 2 = 1 + δ/12 ∧
      endpoint w (1/8) (7/8) (1/2) 2 = δ/6 := by
  let a : Edge := ⟨4, 2, 0, 4, 0, 0⟩
  let b : Edge := ⟨8 - δ, 4 + δ, 0, -4, 0, 0⟩
  obtain ⟨p, hp, wp⟩ := Tap.preview a (by norm_num [a, Edge.Admissible]) rfl 1
  obtain ⟨n, hn, wn⟩ := Tap.preview b
    (by norm_num [b, Edge.Admissible]; constructor <;> linarith) rfl 1
  let w (k : Bool) := if k then p else n
  let x (k : Bool) : ℝ := if k then 1 - 1/2^52 else -3/2 + 1/2^52
  have ha : a.load = 3 := by norm_num [a, Edge.load]
  have hb : b.load = 6 := by dsimp [b, Edge.load]; ring
  refine ⟨w, x, ?_⟩
  simp only [measured, projected, defect, endpoint, midpoint, source, impedance,
    Fintype.sum_bool, Tap.emf, Tap.feedback, Tap.free_twice, x, w, hp, hn, wp, wn,
    Bool.false_eq_true, ↓reduceIte, ha, hb]
  norm_num [a, b]
  repeat' first | constructor | ring

/-- The residual at the current actually injected. -/
def injected (loss l old i v : ℝ) := v - 2*l*(i-old) - loss*i

/-- The residual using the mean of the two stored currents. -/
def endpoints (loss l old new v : ℝ) := v - l*(new-old) - loss*((old+new)/2)

theorem mismatch (loss l old i new v : ℝ) :
    endpoints loss l old new v - injected loss l old i v =
      (loss + 2*l) * (i - (old+new)/2) := by
  unfold endpoints injected
  ring

private theorem mixture {k g a b z d : ℝ} (hk : 0 < k) (hg : 0 ≤ g)
    (ha : |a| ≤ d) (hb : |b| ≤ d) (eq : (k+g)*z = k*a + g*b) : |z| ≤ d := by
  have pos := add_pos_of_pos_of_nonneg hk hg
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = |(k+g)*z| := by rw [abs_mul, abs_of_pos pos]
    _ ≤ |k*a| + |g*b| := by rw [eq]; exact abs_add_le _ _
    _ ≤ k*d + g*d := by
      rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg hg]
      exact add_le_add (mul_le_mul_of_nonneg_left ha hk.le) (mul_le_mul_of_nonneg_left hb hg)
    _ = _ := (add_mul ..).symm

/-- Bound the errors against the unique coupled solution. The voltage
and midpoint checks use the injected current. The endpoint additionally
needs its own residual and the discrepancy between the two residuals. -/
theorem resolution (w : E → Tap) (group : E → G) (x : E → ℝ) {s loss l : ℝ}
    (hs : 0 ≤ s) (hr : 0 < loss) (hl : 0 < l) (old i new : ℝ) :
    let v := measured w s x
    let a := injected loss l old i v
    let b := endpoints loss l old new v
    let d := max |a| |b| + grouped w s i x group
    let k := loss + 2*l
    let m := midpoint w s loss l old
    |v - terminal w s m| ≤ d ∧ |k * (i - m)| ≤ d ∧
      |k / 2 * (new - endpoint w s loss l old)| ≤ max d |b-a| := by
  intro v a b d k m
  let g := impedance w s
  let e := v - terminal w s i
  have hk : 0 < k := by unfold k; positivity
  have hg : 0 ≤ g := Finset.sum_nonneg fun j _ => (w j).feedback_nonneg hs
  have he : |e| ≤ grouped w s i x group := grouped_bound w s i x group
  have ha : |a| + |e| ≤ d := add_le_add (le_max_left ..) he
  have hb : |b| + |e| ≤ d := add_le_add (le_max_right ..) he
  have zero : 0 ≤ d := le_trans (by positivity) ha
  have equation : (k+g) * (i-m) = e-a := by
    have h : (k+g) * m = source w s + 2*l*old := by
      rw [mul_comm, show k+g = loss + impedance w s + 2*l from add_right_comm ..]
      exact (eq_div_iff (positive w hs hr hl).ne').mp rfl
    rw [mul_sub, h]
    unfold e a injected k g
    rw [terminal_law]
    ring
  refine ⟨?_, ?_, ?_⟩
  · apply mixture hk hg (show |e| ≤ d by linarith [abs_nonneg a])
      (show |a| ≤ d by linarith [abs_nonneg e])
    rw [show v - terminal w s m = e - g * (i-m) by
      unfold e g; rw [terminal_law, terminal_law]; ring]
    rw [mul_sub, mul_left_comm _ g, equation]
    ring
  · have first : |e-a| ≤ d := (abs_sub e a).trans (by rwa [add_comm])
    apply mixture hk hg first
      (show |(0:ℝ)| ≤ d by simpa using zero)
    rw [mul_left_comm _ k, equation]
    ring
  · have first : |e-b| ≤ d := (abs_sub e b).trans (by rwa [add_comm])
    have second : |a-b| ≤ |b-a| := (abs_sub_comm ..).le
    apply mixture hk hg (first.trans (le_max_left ..)) (second.trans (le_max_right ..))
    have eq : k / 2 * (new - endpoint w s loss l old) = k * (i-m) + (a-b) := by
      unfold endpoint a b injected endpoints m k
      ring
    rw [eq, mul_add, mul_left_comm _ k, equation]
    ring

/-- The endpoint bound can exceed both voltage residuals even with
exact pickup. The discrepancy between the two currents matters. -/
theorem endpoint_mismatch :
    ∃ (w : Unit → Tap) (x : Unit → ℝ),
      let v := measured w 3 x
      let a := injected (1/2) (1/4) 0 (-1) v
      let b := endpoints (1/2) (1/4) 0 2 v
      let d := max |a| |b| + grouped w 3 (-1) x id
      grouped w 3 (-1) x id = 0 ∧ d = 1 ∧ |b-a| = 2 ∧
      |(2 - endpoint w 3 (1/2) (1/4) 0) / 2| = 7/4 := by
  let cell : Edge := ⟨4, 0, 0, -1/4, 0, 0⟩
  obtain ⟨p, hp, wp⟩ := Tap.preview cell (by norm_num [cell, Edge.Admissible]) rfl 1
  refine ⟨fun _ => p, fun _ => 1/4, ?_⟩
  norm_num [measured, grouped, projected, defect, injected, endpoints, endpoint, midpoint,
    source, impedance, Fintype.sum_unique, Tap.emf, Tap.feedback, Tap.free_twice, hp, wp,
    cell, Edge.load]

/-- Both values vanish, or they have the same strict sign. -/
def SameDirection (x y : ℝ) : Prop := (x = 0 ∧ y = 0) ∨ 0 < x*y

private theorem direction {k x y d c : ℝ} (hk : 0 < k) (bound : |k * (x-y)| ≤ d)
    (small : c * d ≤ |k*x|) (hc : 2 ≤ c) : SameDirection x y := by
  have narrow := (mul_le_mul_of_nonneg_right hc ((abs_nonneg _).trans bound)).trans small
  rw [abs_mul, abs_of_pos hk] at bound narrow
  have h : 2 * |x-y| ≤ |x| := by
    apply (mul_le_mul_iff_right₀ hk).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left bound (by norm_num)).trans narrow
  have upper := le_abs_self (x-y)
  have lower := neg_le_abs (x-y)
  rcases lt_trichotomy x 0 with neg | zero | pos
  · rw [abs_of_neg neg] at h
    exact Or.inr (mul_pos_of_neg_of_neg neg (by linarith))
  · rw [zero, abs_zero] at h
    rw [zero] at upper lower
    exact Or.inl ⟨zero, by linarith⟩
  · rw [abs_of_pos pos] at h
    exact Or.inr (mul_pos pos (by linarith))

/-- The resistor checks the pickup and Ohm's law separately. Their two
relative tolerances add, even when the winding is almost silent. -/
theorem resistive_direction (w : E → Tap) (group : E → G) (x : E → ℝ) {s loss : ℝ}
    (hs : 0 ≤ s) (hr : 0 < loss) (i : ℝ)
    (pickup : 2^26 * grouped w s i x group ≤ |loss*i|)
    (ohm : 2^26 * |measured w s x - loss*i| ≤ |loss*i|) :
    2^25 * |i - Port.current w s loss| ≤ |i| ∧ SameDirection i (Port.current w s loss) := by
  let k := loss + impedance w s
  have hg : 0 ≤ impedance w s := Finset.sum_nonneg fun j _ => (w j).feedback_nonneg hs
  have hk : 0 < k := denominator w hs hr
  have eq : k * (i - Port.current w s loss) = loss*i - terminal w s i := by
    rw [mul_sub, Port.current, mul_div_cancel₀ _ hk.ne', terminal_law]
    unfold k
    ring
  have small : 2^25 * |k * (i - Port.current w s loss)| ≤ |k*i| := by
    have tri := abs_sub_le (loss*i) (measured w s x) (terminal w s i)
    rw [abs_sub_comm (loss*i) (measured w s x)] at tri
    rw [eq, abs_mul, abs_of_pos hk]
    rw [abs_mul, abs_of_pos hr] at pickup ohm
    have extend : loss * |i| ≤ k * |i| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hg) (abs_nonneg _)
    linarith [grouped_bound w s i x group]
  refine ⟨?_, direction hk le_rfl small (by norm_num)⟩
  rw [abs_mul, abs_mul k i, abs_of_pos hk, mul_left_comm] at small
  exact (mul_le_mul_iff_right₀ hk).mp small

/-- The factor two in the resistor bound is sharp for these two tests.
Even a single edge can use both tolerances in the same direction. -/
theorem resistive_sharp (c : ℝ) (hc : c < 2) :
    ∃ (w : Unit → Tap) (x : Unit → ℝ) (loss : ℝ), 0 < loss ∧
      2^26 * grouped w (1/2) 1 x id = loss ∧
      2^26 * |measured w (1/2) x - loss| = loss ∧
      c < 2^26 * |1 - Port.current w (1/2) loss| := by
  let r := 1 / (2 - c)
  have pos : 0 < r := one_div_pos.mpr (sub_pos.mpr hc)
  let cell : Edge := ⟨4, 0, 0, r/2 + 1/4 - r/2^26, 0, 0⟩
  obtain ⟨p, hp, wp⟩ := Tap.preview cell (by norm_num [cell, Edge.Admissible]) rfl 1
  let w (_ : Unit) := p
  let x (_ : Unit) := r/2 - 1/4
  have edge : projected p (1/2) 1 (x ()) = r / 2^26 := by
    norm_num [projected, defect, x, wp, hp, cell, Edge.load]
    ring
  have voltage : measured w (1/2) x - r = -(r / 2^26) := by
    norm_num [measured, Fintype.sum_unique, x, w, hp, wp, cell]
    ring
  have error : 1 - Port.current w (1/2) r = (2 * r / 2^26) / (r + 1/2) := by
    norm_num [Port.current, source, impedance, Fintype.sum_unique, Tap.emf,
      Tap.feedback, Tap.free_twice, w, hp, wp, cell, Edge.load]
    field_simp
    ring
  refine ⟨w, x, r, pos, ?_, ?_, ?_⟩
  · simp [grouped, w, -one_div]
    rw [edge, abs_of_pos (by positivity)]
    ring
  · rw [voltage, abs_neg, abs_of_pos (by positivity)]
    ring
  · rw [error, abs_of_pos (by positivity)]
    have exact_scale : (2 - c) * r = 1 := by
      rw [show r = 1 / (2-c) from rfl, mul_one_div_cancel (sub_pos.mpr hc).ne']
    field_simp
    linarith

/-- In real arithmetic the relative checks preserve the direction
of the work and both currents, including exact zero readings. -/
theorem directions (w : E → Tap) (group : E → G) (x : E → ℝ) {s loss l : ℝ}
    (hs : 0 ≤ s) (hr : 0 < loss) (hl : 0 < l) (old i new : ℝ) :
    let v := measured w s x
    let a := injected loss l old i v
    let b := endpoints loss l old new v
    let d := max |a| |b| + grouped w s i x group
    let k := loss + 2*l
    let m := midpoint w s loss l old
    ((∀ j, (w j).weight = 0) ∨ 2^26 * d ≤ |v|) →
    2^26 * d ≤ |k*i| → 2^26 * max d |b-a| ≤ |k / 2 * new| →
    SameDirection i m ∧ SameDirection new (endpoint w s loss l old) ∧
    SameDirection (i*v) (-work w s m) := by
  intro v a b d k m hv hi hn
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨voltage, mid, last⟩ := resolution w group x hs hr hl old i new
  have im : SameDirection i m := direction hk mid hi (by norm_num)
  have vv : SameDirection v (terminal w s m) := by
    rcases hv with off | small
    · left
      simp [v, measured, terminal, off]
    · apply direction (k := 1) (d := d) (c := 2^26) one_pos
      · simpa only [one_mul] using voltage
      · simpa only [one_mul] using small
      · norm_num
  refine ⟨im, direction (half_pos hk) last hn (by norm_num), ?_⟩
  rw [(reciprocal w s m).2, neg_mul, neg_neg]
  rcases im with ⟨iz, mz⟩ | ip
  · left
    simp [iz, mz]
  rcases vv with ⟨vz, tz⟩ | vp
  · left
    simp [vz, tz]
  right
  rw [mul_mul_mul_comm]
  exact mul_pos ip vp

/-- The two unit edges of a periodic TE cell with four turns and one.
The proposed current is one ulp above the endpoint mean. It satisfies
the field equation and the endpoint law, yet reverses the work. -/
theorem reversed_pickup :
    let loss : ℝ := 6896136929411071 / 2^55
    let l : ℝ := 7 / 512
    let old : ℝ := 2^32
    let new : ℝ := -3 * 2^30
    let i : ℝ := 2^29 + 1/2^23
    ∃ w : Bool → Tap,
      let v := terminal w (1/8) i
      let m := midpoint w (1/8) loss l old
      endpoints loss l old new v = 0 ∧ |v| < |injected loss l old i v| ∧
        i*v < -8 ∧ 4 < m * terminal w (1/8) m ∧ m * terminal w (1/8) m < 5 := by
  intro loss l old new i
  let cell (e : ℝ) : Edge := ⟨4, 0, 0, e, 0, 0⟩
  obtain ⟨p, hp, wp⟩ := Tap.preview (cell i)
    (by norm_num [cell, Edge.Admissible]) rfl 4
  obtain ⟨q, hq, wq⟩ := Tap.preview (cell (2^27))
    (by norm_num [cell, Edge.Admissible]) rfl 1
  let w (k : Bool) := if k then p else q
  have src : source w (1/8) = 4785074604081153 / 2^22 := by
    norm_num [source, Fintype.sum_bool, Tap.emf, Tap.free_twice, w, hp, hq, wp, wq, cell, i, Edge.load]
  have g : impedance w (1/8) = 17 / 8 := by
    norm_num [impedance, Fintype.sum_bool, Tap.feedback, w, hp, hq, wp, wq, cell, Edge.load]
  refine ⟨w, ?_⟩
  norm_num [terminal_law, endpoints, injected, midpoint, src, g, loss, l, old, new, i, abs_of_neg]

end
end Max.Field.Inductor

/-- info: 'Max.Field.Inductor.defect_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.defect_exact

/-- info: 'Max.Field.Inductor.pickup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.pickup_bound

/-- info: 'Max.Field.Inductor.from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.from_rest

/-- info: 'Max.Field.Inductor.opposed_conductors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.opposed_conductors

/-- info: 'Max.Field.Inductor.common_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.common_divisor

/-- info: 'Max.Field.Inductor.grouped_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.grouped_bound

/-- info: 'Max.Field.Inductor.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.mismatch

/-- info: 'Max.Field.Inductor.resolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.resolution

/-- info: 'Max.Field.Inductor.reversed_pickup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.reversed_pickup

/-- info: 'Max.Field.Inductor.directions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.directions

/-- info: 'Max.Field.Inductor.silent_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.silent_divisor

/-- info: 'Max.Field.Inductor.regrouping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.regrouping

/-- info: 'Max.Field.Inductor.resistive_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.resistive_direction

/-- info: 'Max.Field.Inductor.silent_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.silent_sum

/-- info: 'Max.Field.Inductor.signed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.signed_sum

/-- info: 'Max.Field.Inductor.connected_discharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.connected_discharge

/-- info: 'Max.Field.Inductor.resistive_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.resistive_sharp

/-- info: 'Max.Field.Inductor.endpoint_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Inductor.endpoint_mismatch
