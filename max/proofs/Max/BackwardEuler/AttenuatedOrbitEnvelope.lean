import Max.BackwardEuler.AttenuatedRotationReset
import Max.Frontiers.ExactQuadraticMaximum
import Max.Remeshing.RemeshingQuadraticEnvelope
import Mathlib.Analysis.Convex.Combination

/-! # Exact continuation from a closed orbit prefix

A closed prefix answers a continuation query for every starting field.
A smaller majorant may still certify the same physical gain.
-/

namespace Max.AttenuatedOrbitEnvelope

open NeutralQuadraticEnvelope (State Label energy reset envelope)
open AttenuatedRotationReset (rowAdvance rowValue turns run)
open RemeshingQuadraticEnvelope (maxValue piece_le_maxValue maxValue_le_iff)
open Set

noncomputable section
set_option autoImplicit false

def orbitRow (ρ : ℝ) : ℕ → ℂ
  | 0 => 1 / 4
  | n+1 => rowAdvance ρ (orbitRow ρ n)

private def advanceLinear (ρ : ℝ) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mul ℂ ℂ ((ρ : ℂ) * star (NeutralQuadraticEnvelope.generator : ℂ))).restrictScalars ℝ

private theorem advanceLinear_apply (ρ : ℝ) (z : ℂ) : advanceLinear ρ z = rowAdvance ρ z := rfl

def prefixRows (ρ : ℝ) (n : ℕ) : Set ℂ := range fun i : Fin (n+1) => orbitRow ρ i

def prefixValue (ρ : ℝ) (n : ℕ) (x : State) : ℝ :=
  max (energy x) (maxValue (fun i : Fin (n+1) => fun v => rowValue (orbitRow ρ i) v ^ 2) x)

private theorem reset_energy_after_turns (ρ : ℝ) (n : ℕ) (x : State) :
    energy (reset (turns ρ n x)) = rowValue (orbitRow ρ n) x ^ 2 := by
  induction n generalizing x with
  | zero => simpa [orbitRow] using AttenuatedRotationReset.anchor_value x
  | succ n ih =>
    rw [AttenuatedRotationReset.turns_succ, ih, orbitRow, AttenuatedRotationReset.row_advance]

private theorem energy_turns_le (ρ : ℝ) (hρ : |ρ| ≤ 1) (n : ℕ) (x : State) :
    energy (turns ρ n x) ≤ energy x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [AttenuatedRotationReset.turns_succ]
    exact (ih _).trans (AttenuatedRotationReset.energy_rotate ρ x hρ)

/-- Closing the next orbit row makes the entire prefix hull invariant. -/
theorem advance_maps_prefix_hull {ρ : ℝ} {n : ℕ}
    (closes : orbitRow ρ (n+1) ∈ convexHull ℝ (prefixRows ρ n)) :
    MapsTo (rowAdvance ρ) (convexHull ℝ (prefixRows ρ n)) (convexHull ℝ (prefixRows ρ n)) := by
  intro z hz
  have vertices : (advanceLinear ρ) '' prefixRows ρ n ⊆ convexHull ℝ (prefixRows ρ n) := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [advanceLinear_apply]
    change orbitRow ρ (i.val+1) ∈ _
    by_cases inside : i.val+1 < n+1
    · exact subset_convexHull ℝ _ ⟨⟨i.val+1, inside⟩, rfl⟩
    · have last : i.val+1 = n+1 := by omega
      simpa only [last] using closes
  have image : advanceLinear ρ z ∈ (advanceLinear ρ) '' convexHull ℝ (prefixRows ρ n) :=
    ⟨z, hz, rfl⟩
  rw [LinearMap.image_convexHull] at image
  exact convexHull_min vertices (convex_convexHull ℝ _) image

theorem orbit_mem_prefix_hull {ρ : ℝ} {n : ℕ}
    (closes : orbitRow ρ (n+1) ∈ convexHull ℝ (prefixRows ρ n)) (j : ℕ) :
    orbitRow ρ j ∈ convexHull ℝ (prefixRows ρ n) := by
  induction j with
  | zero => exact subset_convexHull ℝ _ ⟨0, rfl⟩
  | succ j ih => exact advance_maps_prefix_hull closes ih

private theorem convex_row_sublevel (x : State) (bound : ℝ) :
    Convex ℝ {s : ℂ | rowValue s x ^ 2 ≤ bound} := by
  intro p hp q hq a b ha hb sum
  change rowValue p x ^ 2 ≤ bound at hp
  change rowValue q x ^ 2 ≤ bound at hq
  change rowValue (a • p + b • q) x ^ 2 ≤ bound
  have combined : rowValue (a • p + b • q) x = a * rowValue p x + b * rowValue q x := by
    simp only [rowValue, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination -x.2 * sum
  let v := rowValue p x
  let w := rowValue q x
  have gap : a * v ^ 2 + b * w ^ 2 - (a * v + b * w) ^ 2 = a*b*(v-w)^2 := by
    calc
      _ = a*b*(v-w)^2 + (1-(a+b))*(a*v^2+b*w^2) := by ring
      _ = _ := by rw [sum]; ring
  rw [combined]
  change (a*v+b*w)^2 ≤ bound
  calc
    _ ≤ a*v^2+b*w^2 := sub_nonneg.mp (gap ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    _ ≤ a*bound+b*bound := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = bound := by rw [← add_mul, sum, one_mul]

/-- Every word is bounded by the prefix, whose pieces all come from attained word energies. -/
theorem prefix_isLUB {ρ : ℝ} (hρ : |ρ| ≤ 1) {n : ℕ}
    (closes : orbitRow ρ (n+1) ∈ convexHull ℝ (prefixRows ρ n)) (x : State) :
    IsLUB (range (fun p : List Label => energy (run ρ p x))) (prefixValue ρ n x) := by
  constructor
  · rintro _ ⟨p, rfl⟩
    change energy (run ρ p x) ≤ prefixValue ρ n x
    rcases AttenuatedRotationReset.word_normal_form ρ p with ⟨j, eq⟩ | ⟨j, eq⟩
    · rw [eq]
      exact (energy_turns_le ρ hρ j x).trans (le_max_left ..)
    · rw [eq, Function.comp_apply, reset_energy_after_turns]
      have vertices : prefixRows ρ n ⊆ {s : ℂ | rowValue s x ^ 2 ≤ prefixValue ρ n x} := by
        rintro _ ⟨i, rfl⟩
        exact (piece_le_maxValue (fun k : Fin (n+1) => fun v => rowValue (orbitRow ρ k) v ^ 2) x i).trans
          (le_max_right ..)
      exact convexHull_min vertices (convex_row_sublevel x _) (orbit_mem_prefix_hull closes j)
  · intro bound hb
    apply max_le (hb ⟨[], rfl⟩)
    apply (maxValue_le_iff _ _ _).mpr
    intro i
    have recorded := hb ⟨List.replicate i.val Label.rotation ++ [Label.reset], rfl⟩
    change energy (run ρ (List.replicate i.val Label.rotation ++ [Label.reset]) x) ≤ bound at recorded
    rw [AttenuatedRotationReset.run_append, AttenuatedRotationReset.run_rotations] at recorded
    change energy (reset (turns ρ i.val x)) ≤ bound at recorded
    rwa [reset_energy_after_turns] at recorded

private def halfRows : Fin 6 → ℂ :=
  ![⟨1/4, 0⟩, ⟨3/40, -1/10⟩, ⟨-7/400, -3/50⟩,
    ⟨-117/4000, -11/1000⟩, ⟨-527/40000, 21/2500⟩, ⟨-237/400000, 779/100000⟩]

private theorem half_orbit (j : Fin 6) : orbitRow (1/2) j = halfRows j := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [orbitRow, rowAdvance, halfRows, NeutralQuadraticEnvelope.generator_coordinates,
      Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Matrix.cons_val_two]

private def halfClosingVertices : Fin 3 → Fin 5 := ![3, 0, 4]
private def halfClosingWeights : Fin 3 → ℝ := ![9/860, 25/516, 607/645]

theorem half_prefix_closes : orbitRow (1/2) 5 ∈ convexHull ℝ (prefixRows (1/2) 4) := by
  have nonnegative (j : Fin 3) (_ : j ∈ Finset.univ) : 0 ≤ halfClosingWeights j := by
    fin_cases j <;> norm_num [halfClosingWeights, Matrix.cons_val_two]
  have sum : ∑ j, halfClosingWeights j = 1 := by
    norm_num [Fin.sum_univ_three, halfClosingWeights, Matrix.cons_val_two]
  have inside (j : Fin 3) (_ : j ∈ Finset.univ) :
      orbitRow (1/2) (halfClosingVertices j) ∈ convexHull ℝ (prefixRows (1/2) 4) :=
    subset_convexHull ℝ _ ⟨halfClosingVertices j, rfl⟩
  have combined := (convex_convexHull ℝ (prefixRows (1/2) 4)).sum_mem nonnegative sum inside
  have closes : (∑ j, halfClosingWeights j • orbitRow (1/2) (halfClosingVertices j)) =
      orbitRow (1/2) 5 := by
    have rows (j : Fin 3) : orbitRow (1/2) (halfClosingVertices j) =
        halfRows (halfClosingVertices j).castSucc := half_orbit (halfClosingVertices j).castSucc
    rw [show orbitRow (1/2) 5 = halfRows 5 from half_orbit 5]
    simp only [rows, Fin.sum_univ_three]
    change (9/860 : ℝ) • (⟨-117/4000, -11/1000⟩ : ℂ) + (25/516 : ℝ) • (⟨1/4, 0⟩ : ℂ) +
      (607/645 : ℝ) • (⟨-527/40000, 21/2500⟩ : ℂ) = ⟨-237/400000, 779/100000⟩
    apply Complex.ext <;> norm_num [Complex.smul_re, Complex.smul_im]
  exact closes ▸ combined

/-- At one binary digit of damping, five reset delays plus the physical piece suffice exactly. -/
theorem half_exact_continuation (x : State) :
    IsLUB (range (fun p : List Label => energy (run (1/2) p x))) (prefixValue (1/2) 4 x) :=
  prefix_isLUB (by norm_num) half_prefix_closes x

private def upwardProbe : State := (⟨0, 1/4⟩, 1)

private theorem probe_energy : energy upwardProbe = 17/16 := by
  norm_num [energy, upwardProbe, Complex.sq_norm, Complex.normSq_apply]

private theorem probe_exact : prefixValue (1/2) 4 upwardProbe = 17/16 := by
  have below : maxValue (fun i : Fin 5 => fun x => rowValue (orbitRow (1/2) i) x ^ 2) upwardProbe ≤
      17/16 := by
    apply (maxValue_le_iff _ _ _).2
    intro i
    have row : orbitRow (1/2) i = halfRows i.castSucc := half_orbit i.castSucc
    rw [row]
    fin_cases i <;> norm_num [rowValue, upwardProbe, halfRows, Matrix.cons_val_two,
      Complex.star_def, Complex.mul_re]
  rw [prefixValue, probe_energy, max_eq_left below]

/-- A row of the four-piece triangle is strictly above the exact supremum at this input. -/
theorem triangle_strict_outer_control :
    prefixValue (1/2) 4 upwardProbe < rowValue ⟨-33/260, 14/65⟩ upwardProbe ^ 2 := by
  rw [probe_exact]
  norm_num [rowValue, upwardProbe, Complex.star_def, Complex.mul_re]

private def realPart : State →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ)
private def imagPart : State →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ)
private def axisPart : State →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℂ ℝ

private def physicalPiece : QuadraticForm ℝ State :=
  QuadraticMap.linMulLin realPart realPart + QuadraticMap.linMulLin imagPart imagPart +
    QuadraticMap.linMulLin axisPart axisPart

private def rowPiece (s : ℂ) : QuadraticForm ℝ State :=
  let l := axisPart + s.re • realPart + s.im • imagPart
  QuadraticMap.linMulLin l l

private theorem physicalPiece_apply (x : State) : physicalPiece x = energy x := by
  change x.1.re * x.1.re + x.1.im * x.1.im + x.2 * x.2 = ‖x.1‖ ^ 2 + x.2 ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply, sq]

private theorem rowPiece_apply (s : ℂ) (x : State) : rowPiece s x = rowValue s x ^ 2 := by
  change (x.2 + s.re * x.1.re + s.im * x.1.im) * (x.2 + s.re * x.1.re + s.im * x.1.im) = _
  simp only [rowValue, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

def rowFamily {I : Type*} (rows : I → ℂ) : Option I → QuadraticForm ℝ State
  | none => physicalPiece
  | some i => rowPiece (rows i)

theorem row_family_nonnegative {I : Type*} (rows : I → ℂ) (i : Option I) (x : State) :
    0 ≤ rowFamily rows i x := by
  cases i with
  | none => rw [rowFamily, physicalPiece_apply]; unfold energy; positivity
  | some j => rw [rowFamily, rowPiece_apply]; positivity

theorem row_family_maximum {I : Type*} [Fintype I] [Nonempty I] (rows : I → ℂ) (x : State) :
    NeutralQuadraticEnvelope.quadraticMaximum (rowFamily rows) x =
      max (energy x) (maxValue (fun i y => rowValue (rows i) y ^ 2) x) := by
  change maxValue (fun i y => rowFamily rows i y) x = _
  apply le_antisymm
  · apply (maxValue_le_iff _ _ _).2
    intro i
    cases i with
    | none => rw [rowFamily, physicalPiece_apply]; exact le_max_left ..
    | some j =>
      rw [rowFamily, rowPiece_apply]
      exact (piece_le_maxValue (fun i y => rowValue (rows i) y ^ 2) x j).trans (le_max_right ..)
  · apply max_le
    · simpa only [rowFamily, physicalPiece_apply] using
        piece_le_maxValue (fun i y => rowFamily rows i y) x none
    · apply (maxValue_le_iff _ _ _).2
      intro j
      simpa only [rowFamily, rowPiece_apply] using
        piece_le_maxValue (fun i y => rowFamily rows i y) x (some j)

private theorem row_radius_bound (s : ℂ) (hs : ‖s‖ ≤ 1/4) (x : State) :
    rowValue s x ^ 2 ≤ (17/16) * energy x := by
  have cross : |(star s * x.1).re| ≤ ‖x.1‖ / 4 := by
    calc
      _ ≤ ‖star s * x.1‖ := Complex.abs_re_le_norm _
      _ = ‖s‖ * ‖x.1‖ := by simp
      _ ≤ (1/4) * ‖x.1‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = _ := by ring
  have againstRadial : |rowValue s x| ≤ |x.2| + ‖x.1‖ / 4 :=
    (abs_add_le ..).trans (add_le_add_right cross _)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) againstRadial 2).trans
    ((le_max_right ..).trans (NeutralQuadraticEnvelope.envelope_le_gain x))

/-- A finite invariant real row hull gives a one-phase witness with one extra physical piece. -/
theorem row_family_certificate {I : Type*} [Fintype I] [Nonempty I] (rows : I → ℂ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (radius : ∀ i, ‖rows i‖ ≤ 1/4)
    (anchor : (1/4 : ℂ) ∈ convexHull ℝ (range rows))
    (stable : MapsTo (rowAdvance ρ) (convexHull ℝ (range rows)) (convexHull ℝ (range rows))) :
    (∀ x, energy x ≤ NeutralQuadraticEnvelope.quadraticMaximum (rowFamily rows) x ∧
      NeutralQuadraticEnvelope.quadraticMaximum (rowFamily rows) x ≤ (17/16) * energy x) ∧
    ∀ l x, NeutralQuadraticEnvelope.quadraticMaximum (rowFamily rows) (AttenuatedRotationReset.step ρ l x) ≤
      NeutralQuadraticEnvelope.quadraticMaximum (rowFamily rows) x := by
  let W := NeutralQuadraticEnvelope.quadraticMaximum (rowFamily rows)
  have W_eq (x : State) :
      W x = max (energy x) (maxValue (fun i y => rowValue (rows i) y ^ 2) x) :=
    row_family_maximum rows x
  have lower (x : State) : energy x ≤ W x := by
    rw [W_eq]
    exact le_max_left ..
  have hull_bound (x : State) {s : ℂ} (hs : s ∈ convexHull ℝ (range rows)) :
      rowValue s x ^ 2 ≤ W x := by
    apply convexHull_min _ (convex_row_sublevel x _) hs
    rintro _ ⟨i, rfl⟩
    change rowValue (rows i) x ^ 2 ≤ W x
    rw [W_eq]
    exact (piece_le_maxValue (fun j y => rowValue (rows j) y ^ 2) x i).trans (le_max_right ..)
  constructor
  · intro x
    refine ⟨lower x, ?_⟩
    rw [row_family_maximum]
    apply max_le
    · nlinarith only [show 0 ≤ energy x by unfold energy; positivity]
    · exact (maxValue_le_iff _ _ _).2 (fun i => row_radius_bound (rows i) (radius i) x)
  · intro l x
    change W (AttenuatedRotationReset.step ρ l x) ≤ W x
    cases l with
    | rotation =>
      change W (AttenuatedRotationReset.rotate ρ x) ≤ W x
      rw [W_eq]
      refine max_le ((AttenuatedRotationReset.energy_rotate ρ x hρ).trans (lower x)) ?_
      apply (maxValue_le_iff _ _ _).2
      intro i
      rw [← AttenuatedRotationReset.row_advance]
      exact hull_bound x (stable (subset_convexHull ℝ _ ⟨i, rfl⟩))
    | reset =>
      change W (reset x) ≤ W x
      rw [W_eq]
      refine max_le ((AttenuatedRotationReset.anchor_value x).le.trans (hull_bound x anchor)) ?_
      apply (maxValue_le_iff _ _ _).2
      intro i
      have row : rowValue (rows i) (reset x) = rowValue (1/4) x := by
        simp [rowValue, reset, NeutralQuadraticEnvelope.resetWith, Complex.mul_re]
      rw [row]
      exact hull_bound x anchor

def halfPiece : Option (Fin 5) → QuadraticForm ℝ State := rowFamily (fun i : Fin 5 => orbitRow (1/2) i)

theorem half_quadratic_envelope (x : State) :
    NeutralQuadraticEnvelope.quadraticMaximum halfPiece x = prefixValue (1/2) 4 x := by
  exact row_family_maximum _ x

theorem half_pieces_nonnegative (i : Option (Fin 5)) (x : State) : 0 ≤ halfPiece i x :=
  row_family_nonnegative _ i x

private theorem halfPiece_row (i : Fin 5) (x : State) :
    halfPiece (some i) x = rowValue (halfRows i.castSucc) x ^ 2 := by
  have row : orbitRow (1/2) i = halfRows i.castSucc := half_orbit i.castSucc
  rw [halfPiece, rowFamily, rowPiece_apply, row]

private theorem halfPiece_physical (x : State) : halfPiece none x = energy x := physicalPiece_apply x

private def winnerInput : Option (Fin 5) → State
  | none => (1, 0)
  | some i => ![((1 : ℂ), 4), (⟨0, -1⟩, 8), (⟨-1, -1⟩, 16), (⟨-1, 0⟩, 32), (⟨0, 1⟩, 64)] i

/-- Each one of the six exact pieces has a strict winning input. -/
theorem half_pieces_strictly_attained (i : Option (Fin 5)) :
    ∃ x : State, ∀ j, j ≠ i → halfPiece j x < halfPiece i x := by
  refine ⟨winnerInput i, fun j distinct => ?_⟩
  rcases i with _ | i
  · rcases j with _ | j
    · exact False.elim (distinct rfl)
    · rw [halfPiece_row, halfPiece_physical]
      fin_cases j <;>
        norm_num [winnerInput, rowValue, halfRows, energy, Complex.sq_norm, Complex.normSq_apply,
          Complex.star_def, Complex.mul_re, Matrix.cons_val_two]
  · rcases j with _ | j
    · rw [halfPiece_physical, halfPiece_row]
      fin_cases i <;>
        norm_num [winnerInput, rowValue, halfRows, energy, Complex.sq_norm, Complex.normSq_apply,
          Complex.star_def, Complex.mul_re, Matrix.cons_val_two]
    · simp only [halfPiece_row]
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (distinct rfl)
        | norm_num [winnerInput, rowValue, halfRows, Complex.star_def, Complex.mul_re, Matrix.cons_val_two]

/-- Every exact quadratic representation of the half-damped continuation needs six pieces. -/
theorem half_exact_needs_six {J : Type*} [Fintype J] [Nonempty J] (P : J → QuadraticForm ℝ State)
    (represents : ∀ x : State,
      IsLUB (range (fun p : List Label => energy (run (1/2) p x)))
        (NeutralQuadraticEnvelope.quadraticMaximum P x)) :
    6 ≤ Fintype.card J := by
  have same (x : State) :
      NeutralQuadraticEnvelope.quadraticMaximum halfPiece x =
        NeutralQuadraticEnvelope.quadraticMaximum P x := by
    rw [half_quadratic_envelope]
    exact (half_exact_continuation x).unique (represents x)
  simpa using NeutralQuadraticEnvelope.exact_quadratic_maximum_card_le
    halfPiece P half_pieces_strictly_attained same

end
end Max.AttenuatedOrbitEnvelope

/-- info: 'Max.AttenuatedOrbitEnvelope.prefix_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedOrbitEnvelope.prefix_isLUB

/-- info: 'Max.AttenuatedOrbitEnvelope.half_exact_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedOrbitEnvelope.half_exact_continuation

/-- info: 'Max.AttenuatedOrbitEnvelope.triangle_strict_outer_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedOrbitEnvelope.triangle_strict_outer_control

/-- info: 'Max.AttenuatedOrbitEnvelope.half_pieces_strictly_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedOrbitEnvelope.half_pieces_strictly_attained

/-- info: 'Max.AttenuatedOrbitEnvelope.half_exact_needs_six' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedOrbitEnvelope.half_exact_needs_six

/-- info: 'Max.AttenuatedOrbitEnvelope.row_family_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedOrbitEnvelope.row_family_certificate
