import Mhd.Frontiers.HallSixLayerReduction

/-! Coefficient-adapted physical storage. The mixed blocks use C with a
common coefficient. Only same-polarity magnetic and velocity blocks use
the two spectral projections. The extension to all layers has range two. -/

namespace Mhd.HallSixLayer

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four val_five

def highV (f : LayerVec) : LayerVec := (3/2 : ℝ) • P (M (P f))

theorem live_P (f : LayerVec) : Live (P f) := by
  rw [← synth_analyze]
  exact live_synth _

theorem live_high (f : LayerVec) : Live (high f) := (live_C _).smul _

theorem M_smul (t : ℝ) (f : LayerVec) : M (t • f) = t • M f := by
  funext i
  fin_cases i <;> simp [M]

theorem P_smul (t : ℝ) (f : LayerVec) : P (t • f) = t • P f := by
  funext i
  fin_cases i <;> simp [P, Matrix.vecHead, Matrix.vecTail] <;> ring!

theorem highV_pullback (f : LayerVec) : -T (high (T f)) = highV f := by
  have h : C (T f) = -ω • P f := by rw [C_eq, T_sq, smul_neg, neg_smul]
  rw [high, T_smul, T_C, h, M_smul, P_smul, ← neg_smul, smul_smul, smul_smul,
    show -(-2 : ℝ) * -ω * -ω = 3/2 by nlinarith [ω_sq]]
  rfl

theorem T_highV (f : LayerVec) : T (highV f) = high (T f) := by
  rw [← highV_pullback, T_neg, T_sq, neg_neg, (live_high _).project]

theorem high_idem (f : LayerVec) : high (high f) = high f := by
  have h : analyze (high (high f)) = analyze (high f) := by
    simp [analyze_high]
  simpa only [synth_analyze, (live_high _).project] using congrArg synth h

theorem highV_idem (f : LayerVec) : highV (highV f) = highV f := by
  rw [← highV_pullback, T_highV, high_idem, highV_pullback]

def mag (z Z : ℝ) (f : LayerVec) : LayerVec := z • f + (Z-z) • high f
def vel (w W : ℝ) (f : LayerVec) : LayerVec := w • f + (W-w) • highV f

def choose (z Z : ℝ) : Vec := ![z, z, Z, Z]

theorem analyze_mag (z Z : ℝ) (f : LayerVec) (k : Fin 4) :
    analyze (mag z Z f) k = choose z Z k * analyze f k := by
  rw [mag, analyze_add, analyze_smul, analyze_smul, analyze_high]
  fin_cases k <;> simp [choose] <;> ring!

theorem T_vel (w W : ℝ) (f : LayerVec) : T (vel w W f) = mag w W (T f) := by
  rw [vel, T_add, T_smul, T_smul, T_highV, mag]

def stencil (t z w Z W : ℝ) (q : State) : State :=
  ![(6/5 : ℝ) • q 0 + t • C (q 1) + mag z Z (q 2),
    (6/5 : ℝ) • q 1 + (-t) • C (q 0) + vel w W (q 3),
    (6/5 : ℝ) • q 2 + (-t) • C (q 3) + mag z Z (q 0),
    (6/5 : ℝ) • q 3 + t • C (q 2) + vel w W (q 1)]

def sparse (x z w : ℝ) (v : Vec) : Vec :=
  ![6/5*v 0 + x*v 1 + z*v 2, 6/5*v 1 + x*v 0 + w*v 3,
    6/5*v 2 - x*v 3 + z*v 0, 6/5*v 3 - x*v 2 + w*v 1]

theorem stencil_modes (t z w Z W : ℝ) (q : State) (k : Fin 4) :
    toModes (stencil t z w Z W q) k =
      sparse (t*ω) (choose z Z k) (choose w W k) (toModes q k) := by
  funext i
  fin_cases i <;> simp [toModes, stencil, sparse, T_add, T_smul, T_C, T_vel, T_neg,
    analyze_smul, analyze_add, analyze_neg, analyze_mag, analyze_P,
    C_eq (q 1), C_eq (q 3)] <;> ring!

theorem stencil_live (t z w Z W : ℝ) {q : State} (hq : OnLive q) :
    OnLive (stencil t z w Z W q) := by
  have hm (i : Fin 4) : Live (mag z Z (q i)) :=
    ((hq i).smul _).add ((live_high _).smul _)
  have hv (i : Fin 4) : Live (vel w W (q i)) :=
    ((hq i).smul _).add (((live_P _).smul _).smul _)
  intro i
  fin_cases i
  · exact (((hq 0).smul _).add ((live_C _).smul _)).add (hm 2)
  · exact (((hq 1).smul _).add ((live_C _).smul _)).add (hv 3)
  · exact (((hq 2).smul _).add ((live_C _).smul _)).add (hm 0)
  · exact (((hq 3).smul _).add ((live_C _).smul _)).add (hv 1)

theorem stencil_pullback (t z w Z W : ℝ) {q : State} (hq : OnLive q) :
    stencil t z w Z W q =
      pullback (fun k => sparse (t*ω) (choose z Z k) (choose w W k)) q := by
  rw [← from_to (stencil_live t z w Z W hq), pullback]
  exact congrArg fromModes (funext (stencil_modes t z w Z W q))

def distance (i j : Fin 6) : ℕ :=
  let d := (i.val - j.val) + (j.val - i.val)
  min d (6 - d)

def impulse (j : Fin 6) (a : ℝ) : LayerVec := fun i => if i = j then a else 0

def RangeTwo (A : State → State) : Prop :=
  ∀ i j : Fin 6, 2 < distance i j → ∀ (x : Vec) (m : Fin 4),
    A (fun n => impulse j (x n)) m i = 0

private theorem far_opposite :
    ∀ i j : Fin 6, 2 < distance i j → j = i + 3 := by decide

private theorem opposite (i : Fin 6) (a : ℝ) :
    let f := impulse (i + 3) a
    f i = 0 ∧ C f i = 0 ∧ high f i = 0 ∧ highV f i = 0 := by
  fin_cases i <;> norm_num [impulse, C, high, highV, M, P, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff, Fin.val_add]

theorem stencil_range_two (t z w Z W : ℝ) : RangeTwo (stencil t z w Z W) := by
  intro i j h x m
  rw [far_opposite i j h]
  have hf (a : ℝ) := (opposite i a).1
  have hc (a : ℝ) := (opposite i a).2.1
  have hm (a : ℝ) := (opposite i a).2.2.1
  have hv (a : ℝ) := (opposite i a).2.2.2
  fin_cases m <;> simp [stencil, mag, vel, hf, hc, hm, hv]

/-- The specific range-two repair at arbitrary R and common scale l. -/
def repair (R l : ℝ) : State → State :=
  stencil (2/(5*l)) (4/(5*l)) (1/(2*l)) (4/(5*R*l)) ((4/(5*R) - 3*R/10)/l)

def individual (r l : ℝ) : Vec → Vec :=
  sparse (Real.sqrt 3 / 5 / l) (4/(5*r*l)) ((4/(5*r) - 3*r/10)/l)

theorem repair_range_two (R l : ℝ) : RangeTwo (repair R l) := stencil_range_two _ _ _ _ _

theorem repair_pullback (c l : ℝ) {q : State} (hq : OnLive q) :
    repair (1 + 2*c/3) l q = pullback (fun k => individual (multiplier c k) l) q := by
  rw [repair, stencil_pullback _ _ _ _ _ hq]
  apply congrArg (fun U => pullback U q)
  funext k
  fin_cases k <;> simp [choose, individual, multiplier, ω] <;> congr 1 <;> ring

theorem repair_example :
    repair (5/3) 16 = stencil (1/40) (1/20) (1/32) (3/100) (-1/800) := by
  norm_num [repair]

end
end Mhd.HallSixLayer
