import Navier.CyclicTail.MetricRestriction
import Navier.CyclicTail.RelaxationCommutator

/-!
# Exact finite moments of the full shifted image

Use physical coordinates, including all signs and all six incoming edges. The
input is extended by zero from cube N. Only after evaluating the shifted image
through N + 1 do we take a smaller cut or split the checkerboard colors.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.FullImage

open scoped InnerProductSpace

set_option autoImplicit false

abbrev Row := Fin 3 → ℚ
abbrev Field := Wave → Row

def cube (N : ℕ) : Finset Wave :=
  Fintype.piFinset (fun _ : Fin 3 =>
    (Finset.range (2 * N + 1)).image (fun n : ℕ => (n : ℤ) - N))

theorem mem_cube (N : ℕ) (k : Wave) : k ∈ cube N ↔ ¬∃ i, N < (k i).natAbs := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range, not_exists]
  refine forall_congr' fun i => ⟨?_, ?_⟩
  · rintro ⟨n, h, e⟩
    omega
  · intro h
    exact ⟨(k i + N).toNat, by omega, by omega⟩

def input (N : ℕ) (f : Field) (k : Wave) : Row :=
  if ∃ i, N < (k i).natAbs then 0 else f k

def projection (k : Wave) (v : Row) : Row := fun i =>
  v i - (∑ j, v j * (k j : ℚ)) / weight k * k i

def incoming (k : Wave) (j : Fin 3) (s : Bool) (v : Row) : Row :=
  let l := neighbor k j s
  let q := projection l v
  if tail k ∧ tail l then
    let z : Row := fun i => (sign s : ℚ) * k (j + 1) * q i + if i = j + 1 then q j else 0
    fun i => 3 / (weight l : ℚ) * projection k z i
  else 0

/-- All rows, including the outgoing shell. No transversality assumption is needed. -/
def response (N : ℕ) (a ρ : ℚ) (f : Field) (k : Wave) : Row :=
  let x := input N f
  fun i => x k i + a / 6 * (∑ j, ∑ s, incoming k j s (x (neighbor k j s)) i) - ρ * x k i

/-- A single input at (3,1,0) sends a unit component beyond its cube. -/
theorem exit_example :
    response 3 20 (1 / 20) (fun k => if k = ![3, 1, 0] then ![0, 0, 1] else 0)
      ![4, 1, 0] 2 = 1 := by decide +kernel

def moment (N : ℕ) (f g : Field) : ℚ :=
  ∑ k ∈ cube N, ∑ i, g k i * f k i

def cut (R : ℕ) (even : Bool) (f : Field) (k : Wave) : Row :=
  if decide ((∑ i, k i) % 2 = 0) = even then input R f k else 0

def outside (R : ℕ) (f : Field) (k : Wave) : Row :=
  if ∃ i, R < (k i).natAbs then f k else 0

/-- A rational upper bound for a product of two retained norms. -/
def RootBound (H R : ℕ) (even : Bool) (x y : Field) (u : ℚ) : Prop :=
  0 ≤ u ∧ moment H (cut R even x) (cut R even x) *
    moment H (cut R even y) (cut R even y) ≤ u ^ 2

/-- The words use the input mass as unit, scaled by 10⁻¹⁸. The two roots
are in the original units of the moments, with no rounding of the tail. -/
structure Certificate (N R : ℕ) (ρ : ℚ) (f : Field) (loss cap : ℕ) : Prop where
  positive : let x := input N f
             0 < moment (N + 1) x x
  deficit : let x := input N f
            let y := response N 20 ρ f
            loss * (moment (N + 1) x x / 10 ^ 18) ≤ -moment (N + 1) x y
  bounds : let x := input N f
           let y := response N 20 ρ f
           ∃ u v, RootBound (N + 1) R true x y u ∧ RootBound (N + 1) R false x y v ∧
             u + v + |moment (N + 1) (outside R x) y| ≤ cap * (moment (N + 1) x x / 10 ^ 18)

noncomputable section

def realRow (v : Row) : Vec := WithLp.toLp 2 (fun i => (v i : ℝ))

@[simp] theorem realRow_zero : realRow 0 = 0 := by ext i; simp [realRow]

private theorem real_projection (k : Wave) (v : Row) :
    realRow (projection k v) = project k (realRow v) := by
  ext i
  simp [project, projection, PiLp.inner_apply, waveVec, realRow]

private theorem real_incoming (k : Wave) (j : Fin 3) (s : Bool) (v : Row) :
    realRow (incoming k j s v) = block k j s (realRow v) := by
  dsimp only [incoming, block]
  split
  · rw [← real_projection]
    have z : realRow (fun i => (sign s : ℚ) * k (j + 1) * projection (neighbor k j s) v i +
          if i = j + 1 then projection (neighbor k j s) v j else 0) =
        ((sign s : ℝ) * k (j + 1)) • realRow (projection (neighbor k j s) v) +
          realRow (projection (neighbor k j s) v) j • EuclideanSpace.single (j + 1) 1 := by
      ext i
      by_cases h : i = j + 1 <;> simp [realRow, h]
    rw [← z, ← real_projection]
    ext i
    simp [realRow]
  · exact realRow_zero

def lift (N : ℕ) (f : Field) : Lattice :=
  ⟨fun k => realRow (input N f k), memℓp_gen (by
    refine summable_of_ne_finset_zero (s := cube N) fun k hk => ?_
    rw [mem_cube, not_not] at hk
    simp [input, hk])⟩

theorem lift_apply (N : ℕ) (f : Field) (k : Wave) :
    lift N f k = realRow (input N f k) := rfl

theorem lift_support (N : ℕ) (f : Field) : exterior N (lift N f) = 0 := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply, lift_apply]
  simp only [input]
  split <;> simp

theorem response_apply (N : ℕ) (a ρ : ℚ) (f : Field) (k : Wave) :
    realRow (response N a ρ f k) =
      (atAmplitude (a : ℝ) (lift N f) - (ρ : ℝ) • lift N f : Lattice) k := by
  change _ = lift N f k + ((a : ℝ) / 6) • drift (lift N f) k - (ρ : ℝ) • lift N f k
  rw [drift_action]
  simp only [lift_apply, ← real_incoming]
  ext i
  simp [response, realRow, WithLp.ofLp_sum, Finset.sum_apply]

/-- The finite table represents the shifted image in the whole lattice. -/
theorem lift_response (N : ℕ) (a ρ : ℚ) (f : Field) :
    lift (N + 1) (response N a ρ f) =
      atAmplitude (a : ℝ) (lift N f) - (ρ : ℝ) • lift N f := by
  have z : exterior (N + 1) (atAmplitude (a : ℝ) (lift N f) - (ρ : ℝ) • lift N f) = 0 := by
    rw [map_sub, map_smul, (amplitude_support _ (lift_support N f)).1,
      exterior_eq_zero_of_le (Nat.le_succ N) (lift_support N f), smul_zero, sub_zero]
  refine lp.ext (funext fun k => ?_)
  rw [lift_apply, input]
  split
  · rename_i hk
    have e := congrArg (fun x : Lattice => x k) z
    dsimp only at e
    rw [exterior_apply, if_pos hk] at e
    rw [realRow_zero, e]
    rfl
  · exact response_apply N a ρ f k

theorem lift_input (N : ℕ) (f : Field) : lift (N + 1) (input N f) = lift N f := by
  refine lp.ext (funext fun k => ?_)
  rw [lift_apply, lift_apply, input]
  split
  · rename_i hk
    obtain ⟨i, hi⟩ := hk
    rw [input, if_pos (show ∃ j, N < (k j).natAbs from ⟨i, by omega⟩)]
  · rfl

theorem inner_lift (N : ℕ) (f g : Field) :
    ⟪lift N f, lift N g⟫_ℝ = (moment N f g : ℝ) := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := cube N)]
  · rw [moment, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [lift_apply, input, (mem_cube N k).mp hk, realRow, PiLp.inner_apply]
  · intro k hk
    rw [mem_cube, not_not] at hk
    simp [lift_apply, input, hk]

theorem norm_lift (N : ℕ) (f : Field) : ‖lift N f‖ ^ 2 = (moment N f f : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_lift]

/-- The full second moment includes every exit even though the input vanishes there. -/
theorem response_norm (N : ℕ) (a ρ : ℚ) (f : Field) :
    ‖atAmplitude (a : ℝ) (lift N f) - (ρ : ℝ) • lift N f‖ ^ 2 =
      (moment (N + 1) (response N a ρ f) (response N a ρ f) : ℝ) := by
  rw [← lift_response, norm_lift]

theorem lift_outside (N R : ℕ) (f : Field) :
    lift N (outside R f) = exterior R (lift N f) := by
  refine lp.ext (funext fun k => ?_)
  simp only [exterior_apply, lift_apply, input, outside]
  split_ifs <;> simp

theorem lift_cut (N R : ℕ) (even : Bool) (f : Field) :
    lift N (cut R even f) =
      if even then retainedEven R (lift N f) else retainedOdd R (lift N f) := by
  refine lp.ext (funext fun k => ?_)
  cases even <;>
    simp only [Bool.false_eq_true, ↓reduceIte, retainedEven, retainedOdd, lp.coeFn_smul,
      Pi.smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, checker_apply,
      inside, sub_apply, ContinuousLinearMap.id_apply, exterior_apply,
      lift_apply, input, cut, color]
  all_goals
    by_cases hc : (∑ i, k i) % 2 = 0 <;> simp [hc]
    split_ifs <;> simp
    module

variable {H R : ℕ} {x y : Field} {u : ℚ} {even : Bool}

theorem RootBound.sound (h : RootBound H R even x y u) :
    ‖lift H (cut R even x)‖ * ‖lift H (cut R even y)‖ ≤ (u : ℝ) := by
  apply le_of_sq_le_sq _ (by exact_mod_cast h.1)
  rw [mul_pow, norm_lift, norm_lift]
  exact_mod_cast h.2

variable {N loss cap : ℕ} {ρ : ℚ} {f : Field}

/-- Obtain the analytic witness directly from finite rational comparisons. -/
theorem Certificate.sound (cert : Certificate N R ρ f loss cap) :
    ∃ x : Lattice, x ≠ 0 ∧
      (loss : ℝ) * (‖x‖ ^ 2 / 10 ^ 18) ≤ -⟪x, atAmplitude 20 x - (ρ : ℝ) • x⟫_ℝ ∧
      (let y := atAmplitude 20 x - (ρ : ℝ) • x
       restrictedMass R x y + |⟪exterior R x, y⟫_ℝ| ≤ (cap : ℝ) * (‖x‖ ^ 2 / 10 ^ 18)) := by
  let X := input N f
  let Y := response N 20 ρ f
  have image : lift (N + 1) Y =
      atAmplitude 20 (lift (N + 1) X) - (ρ : ℝ) • lift (N + 1) X := by
    simp only [X, Y, lift_input, lift_response, Rat.cast_ofNat]
  refine ⟨lift (N + 1) X, ?_, ?_, ?_⟩
  · have pos : 0 < ‖lift (N + 1) X‖ ^ 2 := by
      rw [norm_lift]
      exact_mod_cast cert.positive
    intro h
    simp [h] at pos
  · rw [← image, norm_lift, inner_lift]
    exact_mod_cast cert.deficit
  · dsimp only
    rw [← image, ← lift_outside, inner_lift, norm_lift]
    obtain ⟨u, v, hu, hv, bound⟩ := cert.bounds
    have he := hu.sound
    have ho := hv.sound
    simp only [lift_cut, Bool.false_eq_true, ↓reduceIte] at he ho
    exact (add_le_add_left (add_le_add he ho) _).trans (by exact_mod_cast bound)

end
end Navier.CyclicTail.Lattice.Relaxation.FullImage

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.FullImage.lift_response' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.FullImage.lift_response

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.FullImage.Certificate.sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.FullImage.Certificate.sound
