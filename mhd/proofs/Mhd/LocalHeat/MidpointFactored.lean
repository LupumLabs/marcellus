import Mhd.LocalHeat.LocalHeatProjection
import Mhd.LocalHeat.MidpointTermBounds

/-! # Factored midpoint replay and closed heat verdicts -/

namespace Mhd.MidpointFactored

open LocalHeatAdjoint Matrix MidpointTermBounds

structure Request where
  lower : ℤ
  upper : ℤ
  ordered : lower ≤ upper

inductive Verdict where
  | inside
  | below
  | above
  | unresolved
  deriving DecidableEq

def Verdict.Sound (v : Verdict) (request : Request) (heat : ℝ) : Prop :=
  match v with
  | .inside => heat ∈ Set.Icc (request.lower : ℝ) (request.upper : ℝ)
  | .below => heat < request.lower
  | .above => (request.upper : ℝ) < heat
  | .unresolved => True

private def margin (a b : ℕ) (limit : ℤ) : ℤ := limit - a - b

private def atMost (a b : ℕ) (limit : ℤ) : Bool :=
  decide (0 ≤ margin a b limit ∧ 4 * (a : ℤ) * b ≤ (margin a b limit) ^ 2)

private def strictlyLess (a b : ℕ) (limit : ℤ) : Bool :=
  decide (0 < margin a b limit ∧ 4 * (a : ℤ) * b < (margin a b limit) ^ 2)

/-- Classify an outward midpoint enclosure in ticks of a common heat unit. -/
def classify (request : Request) (qLower qUpper wUpper : ℕ) : Verdict :=
  if request.upper < 0 then .above
  else if atMost qUpper wUpper request.upper &&
    (decide (request.lower ≤ 0) || atMost wUpper request.lower.toNat qLower) then .inside
  else if decide (0 < request.lower) && strictlyLess qUpper wUpper request.lower then .below
  else if strictlyLess wUpper request.upper.toNat qLower then .above
  else .unresolved

noncomputable def lowerEnd (q w : ℝ) : ℝ := (max 0 (Real.sqrt q - Real.sqrt w)) ^ 2

noncomputable def upperEnd (q w : ℝ) : ℝ := (Real.sqrt q + Real.sqrt w) ^ 2

private theorem strict_upper_iff {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    upperEnd a b < t ↔ 0 < t - a - b ∧ 4 * a * b < (t - a - b) ^ 2 := by
  have cross : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  have crossSq : (2 * Real.sqrt a * Real.sqrt b) ^ 2 = 4 * a * b := by
    calc
      _ = 4 * (Real.sqrt a) ^ 2 * (Real.sqrt b) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have expand : upperEnd a b = a + b + 2 * Real.sqrt a * Real.sqrt b := by
    unfold upperEnd
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [expand]
  constructor
  · intro h
    have h' : 2 * Real.sqrt a * Real.sqrt b < t - a - b := by linarith
    exact ⟨cross.trans_lt h', crossSq ▸ (sq_lt_sq₀ cross (cross.trans_lt h').le).2 h'⟩
  · rintro ⟨positive, squared⟩
    have h := (sq_lt_sq₀ cross positive.le).1 (crossSq.symm ▸ squared)
    linarith

private theorem strict_lower_iff {q w t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    t < lowerEnd q w ↔ upperEnd w t < q := by
  have nonneg : 0 ≤ max 0 (Real.sqrt q - Real.sqrt w) := le_max_left _ _
  unfold lowerEnd upperEnd
  rw [← Real.sq_sqrt ht, sq_lt_sq₀ (Real.sqrt_nonneg _) nonneg, lt_max_iff,
    or_iff_right (not_lt_of_ge (Real.sqrt_nonneg _))]
  rw [Real.sq_sqrt ht, ← Real.sq_sqrt hq,
    sq_lt_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)]
  rw [Real.sq_sqrt hq]
  constructor <;> intro h <;> linarith

private theorem atMost_spec {a b : ℕ} {limit : ℤ} (h : atMost a b limit = true) :
    upperEnd (a : ℝ) (b : ℝ) ≤ limit := by
  have H : 0 ≤ margin a b limit ∧ 4 * (a : ℤ) * b ≤ (margin a b limit) ^ 2 := of_decide_eq_true h
  have hs : 0 ≤ (limit : ℝ) - a - b := by
    exact_mod_cast (show 0 ≤ limit - (a : ℤ) - (b : ℤ) from H.1)
  have hp : 4 * (a : ℝ) * b ≤ ((limit : ℝ) - a - b) ^ 2 := by
    exact_mod_cast (show 4 * (a : ℤ) * (b : ℤ) ≤ (limit - (a : ℤ) - (b : ℤ)) ^ 2 from H.2)
  exact (midpoint_upper_test_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 ⟨by linarith, hp⟩

private theorem strictlyLess_spec {a b : ℕ} {limit : ℤ} (h : strictlyLess a b limit = true) :
    upperEnd (a : ℝ) (b : ℝ) < limit := by
  apply (strict_upper_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2
  have H : 0 < margin a b limit ∧ 4 * (a : ℤ) * b < (margin a b limit) ^ 2 := of_decide_eq_true h
  constructor
  · exact_mod_cast (show 0 < limit - (a : ℤ) - (b : ℤ) from H.1)
  · exact_mod_cast (show 4 * (a : ℤ) * (b : ℤ) < (limit - (a : ℤ) - (b : ℤ)) ^ 2 from H.2)

private theorem lower_nonneg (q w : ℝ) : 0 ≤ lowerEnd q w := sq_nonneg _

private theorem outward_enclosure {q w heat : ℝ} {qLower qUpper wUpper : ℕ}
    (hlo : (qLower : ℝ) ≤ q) (hhi : q ≤ qUpper) (hr : w ≤ wUpper)
    (enclosed : heat ∈ Set.Icc (lowerEnd q w) (upperEnd q w)) :
    heat ∈ Set.Icc (lowerEnd qLower wUpper) (upperEnd qUpper wUpper) := by
  have lower : lowerEnd qLower wUpper ≤ lowerEnd q w :=
    (sq_le_sq₀ (le_max_left _ _) (le_max_left _ _)).2
      (max_le_max le_rfl (sub_le_sub (Real.sqrt_le_sqrt hlo) (Real.sqrt_le_sqrt hr)))
  have upper : upperEnd q w ≤ upperEnd qUpper wUpper :=
    (sq_le_sq₀ (by positivity) (by positivity)).2
      (add_le_add (Real.sqrt_le_sqrt hhi) (Real.sqrt_le_sqrt hr))
  exact ⟨lower.trans enclosed.1, enclosed.2.trans upper⟩

/-- Strict exclusion needs a separating endpoint, and touching can only prove inclusion. -/
theorem classify_sound (request : Request) {q w heat : ℝ} {qLower qUpper wUpper : ℕ}
    (hlo : (qLower : ℝ) ≤ q) (hhi : q ≤ qUpper) (hr : w ≤ wUpper)
    (enclosed : heat ∈ Set.Icc (lowerEnd q w) (upperEnd q w)) :
    (classify request qLower qUpper wUpper).Sound request heat := by
  have bounds := outward_enclosure hlo hhi hr enclosed
  have nonneg := (lower_nonneg qLower wUpper).trans bounds.1
  unfold classify
  split
  · rename_i upperNegative
    have upperNegative' : (request.upper : ℝ) < 0 := by exact_mod_cast upperNegative
    exact upperNegative'.trans_le nonneg
  split
  · rename_i accepted
    obtain ⟨hupper, hlower⟩ := Bool.and_eq_true_iff.mp accepted
    refine ⟨?_, bounds.2.trans (atMost_spec hupper)⟩
    rcases Bool.or_eq_true_iff.mp hlower with automatic | tested
    · have h : request.lower ≤ 0 := of_decide_eq_true automatic
      have h' : (request.lower : ℝ) ≤ 0 := by exact_mod_cast h
      exact h'.trans nonneg
    · by_cases positive : 0 < request.lower
      · have castLower : (request.lower.toNat : ℝ) = (request.lower : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg positive.le
        have tested' : upperEnd (wUpper : ℝ) (request.lower : ℝ) ≤ (qLower : ℝ) := by
          simpa only [castLower, Int.cast_natCast] using atMost_spec tested
        have hpositive : 0 < (request.lower : ℝ) := by exact_mod_cast positive
        have h := (midpoint_upper_test_iff (Nat.cast_nonneg _) hpositive.le).1 tested'
        exact ((midpoint_positive_lower_test_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          hpositive).2 h).trans bounds.1
      · have h : (request.lower : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp positive
        exact h.trans nonneg
  split
  · rename_i separated
    exact bounds.2.trans_lt (strictlyLess_spec (Bool.and_eq_true_iff.mp separated).2)
  split
  · rename_i upperNonnegative _ _ separated
    have hupper : 0 ≤ request.upper := le_of_not_gt upperNonnegative
    have castUpper : (request.upper.toNat : ℝ) = (request.upper : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hupper
    have tested : upperEnd (wUpper : ℝ) (request.upper : ℝ) < (qLower : ℝ) := by
      simpa only [castUpper, Int.cast_natCast] using strictlyLess_spec separated
    have hupper' : (0 : ℝ) ≤ request.upper := by exact_mod_cast hupper
    exact ((strict_lower_iff (Nat.cast_nonneg _) hupper').2 tested).trans_le bounds.1
  · trivial

section FactoredTerms

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

omit [Fintype Vertex] in
/-- A nonzero current step keeps the affine feasibility check independent of the current grid. -/
theorem affine_feasible_iff (G : Graph Vertex Edge) (j z : Edge → ℝ) {step : ℝ} (hstep : step ≠ 0) :
    G.divergence (j - step • z) = G.divergence j ↔ G.divergence z = 0 := by
  rw [G.divergence_sub]
  have scale : G.divergence (step • z) = step • G.divergence z :=
    G.incidence.mulVec_smul step z
  rw [scale, sub_eq_self, smul_eq_zero, or_iff_right hstep]

variable (G : Graph Vertex Edge)

omit [Fintype Vertex] in
theorem regionHeat_ticks (weight x : Edge → ℝ) (duration tick : ℝ) :
    G.regionHeat weight (duration / tick) x = G.regionHeat weight duration x / tick := by
  unfold Graph.regionHeat
  ring

/-- Derive the gradient from a voltage drop before forming any squared residual. -/
def factoredGradient (conductance : Edge → ℝ) (potential : Vertex → ℝ) (e : Edge) : ℝ :=
  conductance e * (potential (G.head e) - potential (G.tail e))

omit [Fintype Edge] in
theorem factoredGradient_eq (conductance : Edge → ℝ) (potential : Vertex → ℝ)
    (material : ∀ e, G.resistance e = (conductance e)⁻¹) :
    factoredGradient G conductance potential = G.gradient potential := by
  classical
  funext e
  have drop : (G.incidenceᵀ *ᵥ potential) e = potential (G.head e) - potential (G.tail e) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Graph.incidence,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    simp [eq_comm]
  simp only [factoredGradient, Graph.gradient, drop, material, div_inv_eq_mul, mul_comm]

/-- Positive heat terms use one represented conductance as divisor. -/
def heatTerm (conductance factor residual : ℝ) : ℝ := factor * residual ^ 2 / conductance

variable {G} (conductance : Edge → ℝ) (material : ∀ e, G.resistance e = (conductance e)⁻¹)
variable (j weight : Edge → ℝ) (w : Witness G (G.divergence j))

include material

theorem center_terms (time : ℝ) :
    (∑ e, heatTerm (conductance e) (time * weight e / 4)
      (2 * j e - w.flow e - factoredGradient G conductance w.potential e)) =
      G.regionHeat weight time (j - w.midpoint) := by
  unfold Graph.regionHeat Graph.regionCross Graph.energyPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [factoredGradient_eq G conductance w.potential material, material]
  simp only [heatTerm, div_eq_mul_inv, Witness.midpoint, Witness.gradient, Graph.weightedCurrent, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem radius_terms (time cap : ℝ) :
    (∑ e, heatTerm (conductance e) (time * cap / 4)
      (w.flow e - factoredGradient G conductance w.potential e)) = time * cap * w.gapSq / 4 := by
  unfold Witness.gapSq Graph.energy Graph.energyPair
  calc
    _ = ∑ e, (time * cap / 4) *
        (G.resistance e * (w.flow - w.gradient) e * (w.flow - w.gradient) e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [factoredGradient_eq G conductance w.potential material, material]
      simp only [heatTerm, div_eq_mul_inv, Witness.gradient, Pi.sub_apply]
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Supply `time` as the duration divided by the positive heat quantum. -/
theorem factored_verdict_sound (request : Request) (time : ℝ) (htime : 0 ≤ time) (cap : ℝ)
    (nonneg : ∀ e, 0 ≤ weight e) (bounded : ∀ e, weight e ≤ cap)
    (centerTerms radiusTerms : Edge → Term)
    (center : ∀ e, (centerTerms e).value = heatTerm (conductance e) (time * weight e / 4)
      (2 * j e - w.flow e - factoredGradient G conductance w.potential e))
    (radius : ∀ e, (radiusTerms e).value = heatTerm (conductance e) (time * cap / 4)
      (w.flow e - factoredGradient G conductance w.potential e)) :
    (classify request (sumLower centerTerms) (sumUpper centerTerms) (sumUpper radiusTerms)).Sound
      request (G.regionHeat weight time (j - w.exactCorrection.current)) := by
  have q := sum_encloses centerTerms
  have r := (sum_encloses radiusTerms).2
  simp only [sumValue, center] at q
  simp only [sumValue, radius] at r
  rw [center_terms conductance material j weight w time] at q
  rw [radius_terms conductance material j w time cap] at r
  exact classify_sound request q.1 q.2 r (w.certified_midpoint_heat_interval weight j htime nonneg bounded)

end

end FactoredTerms

private def zeroRequest : Request := ⟨0, 0, by decide⟩

example : classify zeroRequest 0 0 0 = .inside := by decide
example : classify zeroRequest 1 1 1 = .unresolved := by decide
example : classify zeroRequest 2 2 1 = .above := by decide
example : classify ⟨1, 2, by decide⟩ 1 1 0 = .inside := by decide
example : classify ⟨2, 3, by decide⟩ 0 1 0 = .below := by decide
example : classify ⟨0, 1, by decide⟩ 0 9 0 = .unresolved := by decide

namespace ParallelControl

private noncomputable def conductance (e : Fin 2) : ℝ := if e = 0 then 1 else 255 / 256

private noncomputable def graph : Graph (Fin 2) (Fin 2) where
  tail _ := 0
  head _ := 1
  resistance e := (conductance e)⁻¹
  resistance_pos e := by fin_cases e <;> norm_num [conductance]

private noncomputable def current (e : Fin 2) : ℝ := if e = 0 then 1 else 0

private noncomputable def witness : Witness graph (graph.divergence current) where
  flow _ := 1 / 2
  potential v := if v = 0 then 0 else 1 / 2
  feasible := by
    funext v
    fin_cases v <;> norm_num [Graph.divergence, Graph.incidence, graph, mulVec, dotProduct,
      Fin.sum_univ_two, current]

private noncomputable def tick : ℝ := 1 / 2 ^ 28

private def center (e : Fin 2) : Term :=
  if e = 0 then ⟨2 ^ 25, 1, by decide⟩ else ⟨511 ^ 2 * 2 ^ 15, 255, by decide⟩

private def radius (e : Fin 2) : Term :=
  if e = 0 then ⟨0, 1, by decide⟩ else ⟨2 ^ 15, 255, by decide⟩

private def request : Request := ⟨66920960, 67296768, by decide⟩

-- The same directed ticks as the reference replay at exponent -28.
example :
    (sumLower center, sumUpper center, sumUpper radius) = (67108992, 67108993, 129) := by decide

/-- Certify the corrected heat in the original rational request, in joules. -/
private theorem corrected_heat :
    graph.regionHeat (fun _ ↦ 1 / 2) 1 (current - witness.exactCorrection.current) ∈
      Set.Icc (2493 / 10000) (2507 / 10000) := by
  have sound := factored_verdict_sound conductance (fun _ ↦ rfl) current (fun _ ↦ 1 / 2) witness
    request (1 / tick) (by norm_num [tick]) (1 / 2) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
    center radius
    (fun e ↦ by fin_cases e <;> norm_num [center, Term.value, tick, heatTerm, factoredGradient,
      conductance, graph, current, witness])
    (fun e ↦ by fin_cases e <;> norm_num [radius, Term.value, tick, heatTerm, factoredGradient,
      conductance, graph, witness])
  have accepted : classify request (sumLower center) (sumUpper center) (sumUpper radius) = .inside :=
    by decide
  rw [accepted] at sound
  change graph.regionHeat (fun _ ↦ 1 / 2) (1 / tick) (current - witness.exactCorrection.current) ∈
    Set.Icc (request.lower : ℝ) (request.upper : ℝ) at sound
  rw [regionHeat_ticks] at sound
  have positive : 0 < tick := by norm_num [tick]
  have lower := (le_div_iff₀ positive).1 sound.1
  have upper := (div_le_iff₀ positive).1 sound.2
  exact ⟨(show (2493 / 10000 : ℝ) ≤ (request.lower : ℝ) * tick by norm_num [request, tick]).trans lower,
    upper.trans (show (request.upper : ℝ) * tick ≤ (2507 / 10000 : ℝ) by norm_num [request, tick])⟩

end ParallelControl

end Mhd.MidpointFactored

/-- info: 'Mhd.MidpointFactored.classify_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.MidpointFactored.classify_sound

/-- info: 'Mhd.MidpointFactored.affine_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.MidpointFactored.affine_feasible_iff

/-- info: 'Mhd.MidpointFactored.factored_verdict_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.MidpointFactored.factored_verdict_sound
