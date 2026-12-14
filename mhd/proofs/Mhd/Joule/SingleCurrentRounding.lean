import Mhd.Joule.SingleCurrentEvidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Rounding a conserved current from owner heat boxes

Each face deposits half its square at each endpoint. At a two-wire anchor,
conservation limits the difference of the two observed magnitudes, and the
owner heat limits their mean square. Both estimates include the stray faces.
-/

namespace Mhd.SingleCurrentRounding

open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- Incident face IDs. Parallel faces have distinct IDs. -/
def star (tail head : E → V) (v : V) : Finset E :=
  Finset.univ.filter fun e => tail e = v ∨ head e = v

/-- A face contributes at its head and withdraws at its tail. -/
def contribution {R : Type*} [AddCommGroup R] (tail head : E → V)
    (v : V) (e : E) (x : R) : R :=
  (if head e = v then x else 0) - (if tail e = v then x else 0)

def inflow {R : Type*} [AddCommGroup R] (tail head : E → V) (i : E → R) (v : V) : R :=
  ∑ e ∈ star tail head v, contribution tail head v e (i e)

/-- Unit resistance and duration, with both half-power slots evaluated. -/
noncomputable def ownerHeat (tail head : E → V) (i : E → ℝ) (v : V) : ℝ :=
  ∑ e, ((if tail e = v then i e ^ 2 / 2 else 0) +
    (if head e = v then i e ^ 2 / 2 else 0))

/-- The corresponding receipt face uses endpoint owners and equal halves. -/
noncomputable def unitFace (tail head : E → V) (e : E) : SingleCurrentEvidence.Face V V where
  tail := tail e
  head := head e
  tailOwner := tail e
  headOwner := head e
  tailShare := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩
  resistance := ⟨1, by norm_num⟩

theorem inflow_eq_netInflow (tail head : E → V) (i : E → ℝ) :
    inflow tail head i = SingleCurrentEvidence.netInflow (unitFace tail head) i := by
  funext v
  unfold inflow star SingleCurrentEvidence.netInflow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;>
    simp [contribution, unitFace, ht, hh]

theorem ownerHeat_eq_receipt (tail head : E → V) (i : E → ℝ) :
    ownerHeat tail head i = SingleCurrentEvidence.ownerHeat (unitFace tail head) 1 i := by
  funext v
  unfold ownerHeat SingleCurrentEvidence.ownerHeat
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;>
    norm_num [SingleCurrentEvidence.Face.weight, unitFace, ht, hh] <;> ring

noncomputable def targetHeat (tail head : E → V) (a : E → ℕ) : V → ℝ :=
  ownerHeat tail head fun e => (a e : ℝ)

def Fits (tail head : E → V) (i : E → ℝ) (center : V → ℝ) (δ : ℝ) : Prop :=
  ∀ v, |ownerHeat tail head i v - center v| ≤ δ

/-- The positive integer amplitudes mark the wires. Each positive face has a
two-wire anchor at one endpoint, and each off-wire face touches a cold owner. -/
structure Anchored (tail head : E → V) (a : E → ℕ) : Prop where
  loopless : ∀ e, tail e ≠ head e
  degree : ∀ v, (star tail head v).card ≤ 4
  cold : ∀ e, a e = 0 → ∃ v, e ∈ star tail head v ∧ targetHeat tail head a v = 0
  anchor : ∀ e, a e ≠ 0 → ∃ v f, e ≠ f ∧ e ∈ star tail head v ∧
    f ∈ star tail head v ∧ a f = a e ∧
    ∀ g ∈ star tail head v, g ≠ e → g ≠ f → a g = 0

variable {tail head : E → V} {a : E → ℕ} {i : E → ℝ} {δ : ℝ}

theorem ownerHeat_eq_star (loopless : ∀ e, tail e ≠ head e) (i : E → ℝ) (v : V) :
    ownerHeat tail head i v = ∑ e ∈ star tail head v, i e ^ 2 / 2 := by
  unfold ownerHeat star
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e = v
  · have hh : head e ≠ v := fun h => loopless e (ht.trans h.symm)
    simp [ht, hh]
  · by_cases hh : head e = v <;> simp [ht, hh]

private theorem abs_contribution (loopless : ∀ e, tail e ≠ head e) {v : V} {e : E}
    (he : e ∈ star tail head v) (x : ℝ) : |contribution tail head v e x| = |x| := by
  rcases (Finset.mem_filter.mp he).2 with ht | hh
  · have hh : head e ≠ v := fun h => loopless e (ht.trans h.symm)
    simp [contribution, ht, hh]
  · have ht : tail e ≠ v := fun h => loopless e (h.trans hh.symm)
    simp [contribution, ht, hh]

/-- A cold owner's upper bound controls each incident square individually. -/
theorem cold_edge_power (loopless : ∀ e, tail e ≠ head e) {v : V} {e : E}
    (he : e ∈ star tail head v) (upper : ownerHeat tail head i v ≤ δ) :
    i e ^ 2 ≤ 2 * δ := by
  rw [ownerHeat_eq_star loopless] at upper
  have term := Finset.single_le_sum (f := fun g => i g ^ 2 / 2)
    (s := star tail head v) (fun g _ => by positivity) he
  linarith

private theorem off_wire_power (design : Anchored tail head a) (box : Fits tail head i
    (targetHeat tail head a) δ) {e : E} (cold : a e = 0) :
    i e ^ 2 ≤ 2 * δ := by
  obtain ⟨v, he, hv⟩ := design.cold e cold
  have upper := (abs_le.mp (box v)).2
  rw [hv, sub_zero] at upper
  exact cold_edge_power design.loopless he upper

theorem cold_edge_magnitude (design : Anchored tail head a) (box : Fits tail head i
    (targetHeat tail head a) δ) {e : E} (cold : a e = 0) :
    |i e| ≤ Real.sqrt (2 * δ) := by
  apply Real.le_sqrt_of_sq_le
  simpa only [sq_abs] using off_wire_power design box cold

omit [Fintype E] in
private theorem sum_le_card_bound {s : Finset E} {g : E → ℝ} {b : ℝ} {k : ℕ}
    (card : s.card ≤ k) (hb : 0 ≤ b) (bounds : ∀ e ∈ s, g e ≤ b) :
    ∑ e ∈ s, g e ≤ (k : ℝ) * b := by
  calc
    ∑ e ∈ s, g e ≤ ∑ _e ∈ s, b := Finset.sum_le_sum bounds
    _ = (s.card : ℝ) * b := by simp
    _ ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast card) hb

/-- A root mean square lies between its two nonnegative entries. A prescribed
magnitude of at least one converts the squared error into a magnitude error. -/
theorem two_wire_magnitude_bound {x y m d q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 1 ≤ m) (difference : |x - y| ≤ d)
    (heat : |(x ^ 2 + y ^ 2) / 2 - m ^ 2| ≤ q) : |x - m| ≤ d + q := by
  let r := Real.sqrt ((x ^ 2 + y ^ 2) / 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (x ^ 2 + y ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have xr : |x - r| ≤ |x - y| := by
    rcases le_total x y with h | h
    · have hs := (sq_le_sq₀ hx hy).mpr h
      have xle := (sq_le_sq₀ hx hr).mp (by linarith : x ^ 2 ≤ r ^ 2)
      have rle := (sq_le_sq₀ hr hy).mp (by linarith : r ^ 2 ≤ y ^ 2)
      rw [abs_of_nonpos (sub_nonpos.mpr xle), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · have hs := (sq_le_sq₀ hy hx).mpr h
      have yle := (sq_le_sq₀ hy hr).mp (by linarith : y ^ 2 ≤ r ^ 2)
      have rle := (sq_le_sq₀ hr hx).mp (by linarith : r ^ 2 ≤ x ^ 2)
      rw [abs_of_nonneg (sub_nonneg.mpr rle), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  have rm : |r - m| ≤ q := by
    calc
      |r - m| = |r - m| * 1 := (mul_one _).symm
      _ ≤ |r - m| * (r + m) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |r ^ 2 - m ^ 2| := by
        rw [show r ^ 2 - m ^ 2 = (r - m) * (r + m) by ring, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ r + m)]
      _ ≤ q := hr2 ▸ heat
  calc
    |x - m| ≤ |x - r| + |r - m| := abs_sub_le x r m
    _ ≤ d + q := add_le_add (xr.trans difference) rm

/-- Conservation at one anchor controls its two through currents even with up
to two leaking off-wire faces. The bound is independent of the wire length. -/
theorem wire_magnitude_bound (design : Anchored tail head a) (hδ : 0 ≤ δ)
    (conserved : ∀ v, inflow tail head i v = 0)
    (box : Fits tail head i (targetHeat tail head a) δ) {e : E} (wire : a e ≠ 0) :
    |(|i e| - (a e : ℝ))| ≤ 2 * Real.sqrt (2 * δ) + 3 * δ := by
  classical
  obtain ⟨v, f, hef, he, hf, same, others⟩ := design.anchor e wire
  let rest := ((star tail head v).erase e).erase f
  have hf' : f ∈ (star tail head v).erase e := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
  have recover : star tail head v = insert e (insert f rest) := by
    simp only [rest, Finset.insert_erase hf', Finset.insert_erase he]
  have ne : e ∉ insert f rest := by simp [rest, hef]
  have nf : f ∉ rest := Finset.notMem_erase _ _
  have restCard : rest.card ≤ 2 := by
    have h := design.degree v
    rw [recover, Finset.card_insert_of_notMem ne, Finset.card_insert_of_notMem nf] at h
    omega
  have restData (g : E) (hg : g ∈ rest) : g ∈ star tail head v ∧ a g = 0 := by
    obtain ⟨hgf, hg'⟩ := Finset.mem_erase.mp hg
    obtain ⟨hge, hgv⟩ := Finset.mem_erase.mp hg'
    exact ⟨hgv, others g hgv hge hgf⟩
  have splitSum (g : E → ℝ) : (∑ k ∈ star tail head v, g k) =
      g e + g f + ∑ k ∈ rest, g k := by
    rw [recover, Finset.sum_insert ne, Finset.sum_insert nf, add_assoc]
  have strayHeat : ∑ g ∈ rest, i g ^ 2 / 2 ≤ 2 * δ := by
    apply sum_le_card_bound restCard hδ
    intro g hg
    linarith only [off_wire_power design box (restData g hg).2]
  have strayNonneg : 0 ≤ ∑ g ∈ rest, i g ^ 2 / 2 := Finset.sum_nonneg fun _ _ => by positivity
  have nominal : targetHeat tail head a v = (a e : ℝ) ^ 2 := by
    unfold targetHeat
    rw [ownerHeat_eq_star design.loopless, splitSum, same, Finset.sum_eq_zero
      (fun g hg => by simp [(restData g hg).2])]
    ring
  have actual := box v
  rw [nominal, ownerHeat_eq_star design.loopless, splitSum] at actual
  have meanSquare : |((|i e| ^ 2 + |i f| ^ 2) / 2 - (a e : ℝ) ^ 2)| ≤ 3 * δ := by
    simp only [sq_abs]
    obtain ⟨lower, upper⟩ := abs_le.mp actual
    apply abs_le.mpr
    constructor <;> linarith
  let flow := fun g => contribution tail head v g (i g)
  have flowAbs (g : E) (hg : g ∈ star tail head v) : |flow g| = |i g| :=
    abs_contribution design.loopless hg _
  have strayFlow : |∑ g ∈ rest, flow g| ≤ 2 * Real.sqrt (2 * δ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_card_bound restCard (Real.sqrt_nonneg _)
    intro g hg
    rw [flowAbs g (restData g hg).1]
    exact cold_edge_magnitude design box (restData g hg).2
  have steady : ∑ g ∈ star tail head v, flow g = 0 := conserved v
  rw [splitSum] at steady
  have diff : |(|i e| - |i f|)| ≤ 2 * Real.sqrt (2 * δ) := by
    calc
      |(|i e| - |i f|)| ≤ |flow e + flow f| := by
        simpa only [abs_neg, sub_neg_eq_add, flowAbs e he, flowAbs f hf] using
          abs_abs_sub_abs_le_abs_sub (flow e) (-(flow f))
      _ = |∑ g ∈ rest, flow g| := by
        rw [show flow e + flow f = -(∑ g ∈ rest, flow g) by linarith only [steady], abs_neg]
      _ ≤ _ := strayFlow
  have positive : 1 ≤ (a e : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr wire
  exact two_wire_magnitude_bound (abs_nonneg _) (abs_nonneg _) positive diff meanSquare

/-- One sign bit per stored face, shared by both endpoints. -/
def signedCurrent (a : E → ℕ) (positive : E → Bool) (e : E) : ℤ :=
  if positive e then (a e : ℤ) else -(a e : ℤ)

/-- Zero uses the positive sign convention. Any off-wire face rounds to zero. -/
noncomputable def roundCurrent (a : E → ℕ) (i : E → ℝ) : E → ℤ :=
  signedCurrent a fun e => decide (0 ≤ i e)

omit [Fintype E] in
theorem roundCurrent_abs (a : E → ℕ) (i : E → ℝ) (e : E) :
    |roundCurrent a i e| = (a e : ℤ) := by
  simp only [roundCurrent, signedCurrent, decide_eq_true_eq]
  split <;> simp

omit [Fintype E] in
private theorem roundCurrent_error_eq (a : E → ℕ) (i : E → ℝ) (e : E) :
    |(roundCurrent a i e : ℝ) - i e| = |(|i e| - (a e : ℝ))| := by
  by_cases hx : 0 ≤ i e
  · simp only [roundCurrent, signedCurrent, decide_eq_true_eq, if_pos hx, Int.cast_natCast,
      abs_of_nonneg hx, abs_sub_comm]
  · simp only [roundCurrent, signedCurrent, decide_eq_true_eq, if_neg hx, Int.cast_neg,
      Int.cast_natCast, abs_of_neg (lt_of_not_ge hx)]
    congr 1
    ring

theorem rounded_face_error (design : Anchored tail head a) (hδ : 0 ≤ δ)
    (conserved : ∀ v, inflow tail head i v = 0)
    (box : Fits tail head i (targetHeat tail head a) δ) (e : E) :
    |(roundCurrent a i e : ℝ) - i e| ≤ 2 * Real.sqrt (2 * δ) + 3 * δ := by
  rw [roundCurrent_error_eq]
  by_cases cold : a e = 0
  · rw [cold, Nat.cast_zero, sub_zero, abs_abs]
    linarith only [cold_edge_magnitude design box cold, Real.sqrt_nonneg (2 * δ), hδ]
  · exact wire_magnitude_bound design hδ conserved box cold

theorem signedCurrent_heat (tail head : E → V) (a : E → ℕ) (positive : E → Bool) :
    ownerHeat tail head (fun e => (signedCurrent a positive e : ℝ)) = targetHeat tail head a := by
  funext v
  unfold targetHeat ownerHeat
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : positive e <;> simp [signedCurrent, h]

omit [Fintype E] in
/-- The strict inequality leaves only zero as a possible integer row sum. -/
theorem integer_row_zero (s : Finset E) (x : E → ℝ) (z : E → ℤ) {η : ℝ}
    (steady : ∑ e ∈ s, x e = 0) (close : ∀ e ∈ s, |(z e : ℝ) - x e| ≤ η)
    (budget : (s.card : ℝ) * η < 1) : ∑ e ∈ s, z e = 0 := by
  have discrepancy : |((∑ e ∈ s, z e : ℤ) : ℝ)| ≤ (s.card : ℝ) * η := by
    calc
      |((∑ e ∈ s, z e : ℤ) : ℝ)| = |∑ e ∈ s, ((z e : ℝ) - x e)| := by
        rw [Finset.sum_sub_distrib, steady, sub_zero, Int.cast_sum]
      _ ≤ ∑ e ∈ s, |(z e : ℝ) - x e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ s, η := Finset.sum_le_sum close
      _ = _ := by simp
  obtain ⟨lo, hi⟩ := abs_lt.mp (discrepancy.trans_lt budget)
  have hl : (-1 : ℤ) < ∑ e ∈ s, z e := by exact_mod_cast lo
  have hu : (∑ e ∈ s, z e) < 1 := by exact_mod_cast hi
  omega

omit [Fintype E] in
private theorem contribution_error_le {v : V} {e : E} (k : ℤ) (x : ℝ) :
    |((contribution tail head v e k : ℤ) : ℝ) - contribution tail head v e x| ≤
      |(k : ℝ) - x| := by
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;>
    simp [contribution, hh, ht]
  rw [show -(k : ℝ) + x = -((k : ℝ) - x) by ring, abs_neg]

theorem four_face_budget (hδ : δ ≤ 1 / 256) :
    4 * (2 * Real.sqrt (2 * δ) + 3 * δ) < 1 := by
  have hs : Real.sqrt (2 * δ) < 9 / 100 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 9 / 100)).mpr (by linarith)
  linarith

/-- A real conserved current fitting all owner boxes rounds to one integral
circulation with the prescribed magnitudes and exact nominal owner heat. -/
theorem anchored_box_rounds (design : Anchored tail head a) (hδ : 0 ≤ δ)
    (radius : δ ≤ 1 / 256) (conserved : ∀ v, inflow tail head i v = 0)
    (box : Fits tail head i (targetHeat tail head a) δ) :
    (∀ v, inflow tail head (roundCurrent a i) v = 0) ∧
    ownerHeat tail head (fun e => (roundCurrent a i e : ℝ)) = targetHeat tail head a := by
  refine ⟨?_, signedCurrent_heat tail head a _⟩
  intro v
  apply integer_row_zero _ _ _ (steady := conserved v)
    (η := 2 * Real.sqrt (2 * δ) + 3 * δ)
  · intro e _
    exact (contribution_error_le (tail := tail) (head := head) (v := v) (e := e)
      (roundCurrent a i e) (i e)).trans (rounded_face_error design hδ conserved box e)
  · have degree : ((star tail head v).card : ℝ) ≤ 4 := by exact_mod_cast design.degree v
    exact (mul_le_mul_of_nonneg_right degree (by positivity)).trans_lt (four_face_budget radius)

private theorem inflow_intCast (tail head : E → V) (z : E → ℤ) (v : V) :
    inflow tail head (fun e => (z e : ℝ)) v = ((inflow tail head z v : ℤ) : ℝ) := by
  simp only [inflow, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> simp [contribution, hh, ht]

/-- On checked anchored designs, feasibility of the whole owner box is
equivalent to a finite sign assignment with exact integer conservation. -/
theorem box_iff_finite_signs (design : Anchored tail head a) (hδ : 0 ≤ δ)
    (radius : δ ≤ 1 / 256) :
    (∃ j : E → ℝ, (∀ v, inflow tail head j v = 0) ∧
      Fits tail head j (targetHeat tail head a) δ) ↔
    ∃ positive : E → Bool, ∀ v, inflow tail head (signedCurrent a positive) v = 0 := by
  constructor
  · rintro ⟨j, steady, box⟩
    exact ⟨fun e => decide (0 ≤ j e), (anchored_box_rounds design hδ radius steady box).1⟩
  · rintro ⟨positive, steady⟩
    refine ⟨fun e => (signedCurrent a positive e : ℝ), ?_, ?_⟩
    · intro v
      rw [inflow_intCast, steady, Int.cast_zero]
    · intro v
      rw [signedCurrent_heat, sub_self, abs_zero]
      exact hδ

/-- At radius zero the signed real current itself equals the integer replay. -/
theorem zero_width_recovers_current (design : Anchored tail head a)
    (conserved : ∀ v, inflow tail head i v = 0)
    (box : Fits tail head i (targetHeat tail head a) 0) (e : E) :
    (roundCurrent a i e : ℝ) = i e := by
  have h := rounded_face_error design le_rfl conserved box e
  simpa only [mul_zero, Real.sqrt_zero, add_zero, abs_nonpos_iff, sub_eq_zero] using h

/-- At twice the certified radius the four-face error estimate exceeds one. -/
theorem four_face_bound_at_one_over_128 :
    4 * (2 * Real.sqrt (2 * (1 / 128 : ℝ)) + 3 * (1 / 128)) = 35 / 32 := by
  have root : Real.sqrt (2 * (1 / 128 : ℝ)) = 1 / 8 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [root]
  norm_num

/-- A box of radius 1/512 about a shifted center still rounds when each center
moves at most 1/512. A background heat of at most 8 scaled by 1/4096 meets this bound. -/
theorem shifted_box_rounds (design : Anchored tail head a) {center : V → ℝ}
    (shift : ∀ v, |center v - targetHeat tail head a v| ≤ 1 / 512)
    (conserved : ∀ v, inflow tail head i v = 0)
    (box : Fits tail head i center (1 / 512)) :
    (∀ v, inflow tail head (roundCurrent a i) v = 0) ∧
    ownerHeat tail head (fun e => (roundCurrent a i e : ℝ)) = targetHeat tail head a := by
  apply anchored_box_rounds design (δ := 1 / 256) (by norm_num) le_rfl conserved
  intro v
  calc
    |ownerHeat tail head i v - targetHeat tail head a v| ≤
        |ownerHeat tail head i v - center v| + |center v - targetHeat tail head a v| :=
      abs_sub_le _ _ _
    _ ≤ 1 / 512 + 1 / 512 := add_le_add (box v) (shift v)
    _ = 1 / 256 := by norm_num

/-- info: 'Mhd.SingleCurrentRounding.inflow_eq_netInflow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inflow_eq_netInflow

/-- info: 'Mhd.SingleCurrentRounding.ownerHeat_eq_receipt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ownerHeat_eq_receipt

/-- info: 'Mhd.SingleCurrentRounding.cold_edge_magnitude' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cold_edge_magnitude

/-- info: 'Mhd.SingleCurrentRounding.wire_magnitude_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wire_magnitude_bound

/-- info: 'Mhd.SingleCurrentRounding.integer_row_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_row_zero

/-- info: 'Mhd.SingleCurrentRounding.anchored_box_rounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_box_rounds

/-- info: 'Mhd.SingleCurrentRounding.box_iff_finite_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms box_iff_finite_signs

/-- info: 'Mhd.SingleCurrentRounding.zero_width_recovers_current' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_width_recovers_current

/-- info: 'Mhd.SingleCurrentRounding.four_face_bound_at_one_over_128' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_face_bound_at_one_over_128

/-- info: 'Mhd.SingleCurrentRounding.shifted_box_rounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_box_rounds

end Mhd.SingleCurrentRounding
