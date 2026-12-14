import Mhd.Frontiers.HallSixLayerBasis

/-! Exact orthogonal decomposition of the six-layer generator, including
the supply and the penalty projection. The mode index comes first after
the transformation. Each of the four vectors has order bx, vx, by, vy. -/

namespace Mhd.HallSixLayer

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four val_five

abbrev State := Fin 4 → LayerVec
abbrev Modes := Fin 4 → Vec

def OnLive (q : State) : Prop := ∀ i, Live (q i)

def toModes (q : State) : Modes := fun k =>
  ![analyze (q 0) k, analyze (T (q 1)) k, analyze (q 2) k, analyze (T (q 3)) k]

def fromModes (x : Modes) : State :=
  ![synth (fun k => x k 0), -T (synth (fun k => x k 1)),
    synth (fun k => x k 2), -T (synth (fun k => x k 3))]

theorem Live.smul {f : LayerVec} (h : Live f) (t : ℝ) : Live (t • f) := by
  constructor <;> simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h.1, h.2, mul_zero]

theorem Live.add {f g : LayerVec} (h : Live f) (h' : Live g) : Live (f + g) := by
  constructor <;> simp only [Pi.add_apply] <;> linarith [h.1, h.2, h'.1, h'.2]

theorem Live.neg {f : LayerVec} (h : Live f) : Live (-f) := by
  simpa using h.smul (-1)

theorem T_smul (t : ℝ) (f : LayerVec) : T (t • f) = t • T f := by
  rw [T, T, C_smul, smul_comm]

theorem T_neg (f : LayerVec) : T (-f) = -T f := by
  rw [← neg_one_smul ℝ f, T_smul, neg_one_smul]

theorem T_add (f g : LayerVec) : T (f + g) = T f + T g := by
  funext i
  fin_cases i <;> simp [T, C] <;> ring

theorem ofModes_live (x : Modes) : OnLive (fromModes x) := by
  intro i
  fin_cases i <;> simp [fromModes] <;> first | exact live_synth _ | exact (live_T _).neg

theorem to_from (x : Modes) : toModes (fromModes x) = x := by
  funext k i
  fin_cases i <;>
    simp [toModes, fromModes, T_neg, T_sq, analyze_synth, analyze_P]

theorem from_to {q : State} (hq : OnLive q) : fromModes (toModes q) = q := by
  funext i
  fin_cases i <;> simp [fromModes, toModes, synth_analyze,
    (live_T _).project, T_sq, (hq _).project]

def pair (q p : State) : ℝ := ∑ i, dotProduct (q i) (p i)

theorem pair_modes (q p : State) (hp : OnLive p) :
    pair q p = ∑ k, dotProduct (toModes q k) (toModes p k) := by
  have h (i : Fin 4) := analyze_isometry (f := q i) (hp i)
  have ht (i : Fin 4) := (analyze_isometry (f := T (q i)) (live_T (p i))).trans
    (T_isometry (hp i))
  unfold pair
  rw [Fin.sum_univ_four, ← h 0, ← ht 1, ← h 2, ← ht 3]
  simp [dotProduct, Fin.sum_univ_four, toModes]
  ring

def G (c l : ℝ) (q : State) : State :=
  ![l • (C (q 1) - H c (q 2)), l • C (q 0),
    l • (H c (q 0) + C (q 3)), l • C (q 2)]

def modalG (r l : ℝ) (x : Vec) : Vec :=
  let Ω := ω*l
  let W := 3*l/4
  ![Ω*x 1 - r*W*x 2, -Ω*x 0, r*W*x 0 + Ω*x 3, -Ω*x 2]

theorem live_H (c : ℝ) (f : LayerVec) : Live (H c f) := (live_C _).neg

theorem G_live (c l : ℝ) (q : State) : OnLive (G c l q) := by
  intro i
  fin_cases i
  · simp only [G, sub_eq_add_neg]
    exact ((live_C _).add (live_H _ _).neg).smul _
  · exact (live_C _).smul _
  · exact ((live_H _ _).add (live_C _)).smul _
  · exact (live_C _).smul _

theorem C_eq (f : LayerVec) : C f = ω • T f := by
  rw [T, smul_inv_smul₀ ω_ne]

theorem analyze_neg (f : LayerVec) : analyze (-f) = -analyze f := by
  rw [← neg_one_smul ℝ f, analyze_smul, neg_one_smul]

/-- In the two high modes it is only the magnetic coupling that changes.
No commutation of C and H is needed, even on the full six-layer domain. -/
theorem toModes_G (c l : ℝ) (q : State) (k : Fin 4) :
    toModes (G c l q) k = modalG (multiplier c k) l (toModes q k) := by
  funext i
  fin_cases i <;> simp [toModes, G, modalG, T_smul, T_C, analyze_smul, analyze_add,
    analyze_sub, analyze_neg, analyze_H, analyze_P, C_eq (q 1), C_eq (q 3)] <;> ring!

theorem conjugate_G (c l : ℝ) (x : Modes) :
    toModes (G c l (fromModes x)) = fun k => modalG (multiplier c k) l (x k) := by
  funext k
  rw [toModes_G, to_from]

/-- Includes both the fixed supply and the Gram projection. -/
theorem toModes_diagonal (d : Vec) (q : State) (k : Fin 4) :
    toModes (fun i => d i • q i) k = fun i => d i * toModes q k i := by
  funext i
  fin_cases i <;> simp [toModes, T_smul, analyze_smul]

theorem toModes_sub (q p : State) : toModes (q - p) = toModes q - toModes p := by
  have h (f g : LayerVec) : T (f - g) = T f - T g := by
    rw [sub_eq_add_neg, T_add, T_neg, sub_eq_add_neg]
  funext k i
  fin_cases i <;> simp [toModes, h, analyze_sub]

theorem toModes_smul (t : ℝ) (q : State) : toModes (t • q) = t • toModes q := by
  funext k i
  fin_cases i <;> simp [toModes, T_smul, analyze_smul]

end
end Mhd.HallSixLayer
