import Mhd.Frontiers.HallSixLayerModes

/-! Transport of the terminal quadratic form, and two obstructions in
the original physical coordinates. No bounds on storage are used in the tests. -/

namespace Mhd.HallSixLayer

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four val_five

def supply : Vec := ![-1, -1, 7/5, 7/5]
def lower : Vec := ![0, 0, 1, 1]

def diagonal (d : Vec) (q : State) : State := fun i => d i • q i
def diag4 (d x : Vec) : Vec := fun i => d i * x i

def output (q p : State) : State := diagonal lower (p - (6/5 : ℝ) • q)
def output4 (x y : Vec) : Vec := diag4 lower (y - (6/5 : ℝ) • x)

/-- Here p is the storage image of q. For symmetric storage the drift
term equals twice the commutator quadratic form, as proved below. -/
def terminal (c l : ℝ) (q p : State) : ℝ :=
  pair q (diagonal supply q) + 4 * pair p (G c l q) -
    15/4 * pair (output q p) (output q p)

def terminal4 (r l : ℝ) (x y : Vec) : ℝ :=
  dotProduct x (diag4 supply x) + 4 * dotProduct y (modalG r l x) -
    15/4 * dotProduct (output4 x y) (output4 x y)

theorem H_adjoint (c : ℝ) (f g : LayerVec) :
    dotProduct (H c f) g = dotProduct f (H c g) := by
  have hm (u v : LayerVec) : dotProduct (M u) v = dotProduct u (M v) := by
    simp [M, dotProduct, Fin.sum_univ_succ]
  rw [H, H, neg_dotProduct, C_skew, neg_neg, dotProduct_neg, ← C_skew f,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hm]

theorem G_skew (c l : ℝ) (q p : State) :
    pair (G c l q) p = -pair q (G c l p) := by
  simp [pair, G, Fin.sum_univ_four, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, add_dotProduct, dotProduct_add, C_skew, H_adjoint]
  ring

theorem terminal_commutator (c l : ℝ) (A : State → State) (q : State)
    (hs : pair q (A (G c l q)) = pair (A q) (G c l q)) :
    terminal c l q (A q) =
      pair q (diagonal supply q) + 2 * (pair q (A (G c l q)) - pair q (G c l (A q))) -
      15/4 * pair (output q (A q)) (output q (A q)) := by
  have hp (u v : State) : pair u v = pair v u := by
    unfold pair
    exact Finset.sum_congr rfl (fun i _ => dotProduct_comm _ _)
  rw [terminal, hs, hp q (G c l (A q)), G_skew]
  ring

theorem output_live {q p : State} (hq : OnLive q) (hp : OnLive p) :
    OnLive (output q p) := by
  intro i
  simp only [output, diagonal, Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg]
  exact ((hp i).add ((hq i).smul _).neg).smul _

theorem toModes_output (q p : State) (k : Fin 4) :
    toModes (output q p) k = output4 (toModes q k) (toModes p k) := by
  unfold output diagonal
  rw [toModes_diagonal, toModes_sub, toModes_smul]
  rfl

/-- Covariance includes the supply, commutator and complete Gram penalty. -/
theorem terminal_modes (c l : ℝ) {q p : State} (hq : OnLive q) (hp : OnLive p) :
    terminal c l q p =
      ∑ k, terminal4 (multiplier c k) l (toModes q k) (toModes p k) := by
  have hj : OnLive (diagonal supply q) := fun i => (hq i).smul _
  rw [terminal, pair_modes _ _ hj, pair_modes _ _ (G_live _ _ _),
    pair_modes _ _ (output_live hq hp), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold diagonal
  rw [toModes_G, toModes_output, toModes_diagonal]
  rfl

def pullback (U : Fin 4 → Vec → Vec) (q : State) : State :=
  fromModes (fun k => U k (toModes q k))

theorem terminal_pullback (c l : ℝ) (U : Fin 4 → Vec → Vec)
    {q : State} (hq : OnLive q) :
    terminal c l q (pullback U q) =
      ∑ k, terminal4 (multiplier c k) l (toModes q k) (U k (toModes q k)) := by
  rw [pullback, terminal_modes c l hq (ofModes_live _), to_from]

theorem pair_nonneg (q : State) : 0 ≤ pair q q := by
  unfold pair dotProduct
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

def velocity (f : LayerVec) : State := ![0, f, 0, 0]

/-- A constant four by four matrix in physical variables, at every layer. -/
def pointwise (U : Matrix (Fin 4) (Fin 4) ℝ) (q : State) : State :=
  fun i => ∑ j, U i j • q j

theorem velocity_terminal (c l : ℝ) (f : LayerVec) (p : State) :
    terminal c l (velocity f) p =
      -dotProduct f f + 4 * dotProduct (p 0) (l • C f) -
      15/4 * pair (output (velocity f) p) (output (velocity f) p) := by
  have cz : C 0 = 0 := (kernel_iff _).mpr ⟨0, 0, by funext i; fin_cases i <;> rfl⟩
  have hz : H c 0 = 0 := by simp [H, cz, show M 0 = 0 by funext i; fin_cases i <;> rfl]
  simp [terminal, pair, diagonal, supply, velocity, G, Fin.sum_univ_four, cz, hz]

theorem pointwise_velocity (c l : ℝ) (U : Matrix (Fin 4) (Fin 4) ℝ) (f : LayerVec) :
    terminal c l (velocity f) (pointwise U (velocity f)) =
      -(1 + 15/4 * ((U 2 1)^2 + (U 3 1)^2)) * dotProduct f f := by
  have hz : dotProduct f (C f) = 0 := by
    have h := C_skew f f
    rw [dotProduct_comm] at h
    linarith
  rw [velocity_terminal]
  simp [pointwise, pair, output, diagonal, lower, velocity, Fin.sum_univ_four,
    smul_dotProduct, dotProduct_smul, hz]
  ring

def testField : LayerVec := ![1, 0, -1, 0, 0, 0]

theorem testField_live : Live testField := by norm_num [Live, testField]

theorem testField_norm : dotProduct testField testField = 2 := by
  norm_num [dotProduct, Fin.sum_univ_succ, testField]

theorem cross_term_disagrees :
    dotProduct (T testField) testField = 0 ∧ dotProduct (T testField) (T testField) = 2 := by
  refine ⟨?_, (T_isometry testField_live).trans testField_norm⟩
  have h := T_skew testField testField
  rw [dotProduct_comm testField] at h
  linarith

theorem pointwise_impossible (c l : ℝ) (U : Matrix (Fin 4) (Fin 4) ℝ) :
    ¬ ∀ q, OnLive q → 0 ≤ terminal c l q (pointwise U q) := by
  intro h
  have hv : OnLive (velocity testField) := by
    intro i
    fin_cases i <;> norm_num [Live, velocity, testField]
  have ht := h _ hv
  rw [pointwise_velocity, testField_norm] at ht
  nlinarith [sq_nonneg (U 2 1), sq_nonneg (U 3 1)]

/-- Even arbitrary coupling to the live space cannot repair the parity kernel. -/
theorem kernel_impossible (c l : ℝ) (A : State → State) :
    ¬ ∀ q, 0 ≤ terminal c l q (A q) := by
  intro h
  let f : LayerVec := ![1, 0, 1, 0, 1, 0]
  have hf : C f = 0 := (kernel_iff _).mpr ⟨1, 0, rfl⟩
  have hn : dotProduct f f = 3 := by norm_num [dotProduct, Fin.sum_univ_succ, f]
  have ht := h (velocity f)
  rw [velocity_terminal, hf, hn, smul_zero, dotProduct_zero] at ht
  linarith [pair_nonneg (output (velocity f) (A (velocity f)))]

end
end Mhd.HallSixLayer
