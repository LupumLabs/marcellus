import Max.Remeshing.RemeshingWhitneyWriteHaloStripMass

/-! Full native edge residual for the Whitney write-halo strip. The two signed moments on each
column interface cancel after the column is joined to the next one or a cap. -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Matrix
open RemeshingWhitneyControls (realMat realVec realMat_mulVec)

set_option autoImplicit false

/-- Vertex potentials, divided by the amplitude of the template. -/
def unitPotential : Shape → Fin 3 → ℚ
  | .leftLower => ![0,-2,1]
  | .source | .childTop | .childBottom => ![0,-2,-2]
  | .leftUpper => ![0,1,-2]
  | .lowerOne => ![1,-1/2,0]
  | .lowerTwo => ![1,0,0]
  | .upperOne => ![0,0,-1/2]
  | .upperTwo => ![0,-1/2,1]
  | .rightLower => ![0,1,-1/2]
  | .rightMiddle => ![0,-1/2,-1/2]
  | .rightUpper => ![0,-1/2,1]

def unitGradient (s : Shape) (k : Fin 3) : ℚ := unitPotential s (next k) - unitPotential s k

/-- All three signed Whitney test moments of the normalized gradient. -/
def unitMoments : Shape → Fin 3 → ℚ
  | .leftLower | .source | .leftUpper | .rightMiddle => ![-1,0,1]
  | .lowerOne => ![0,-1/2,1/2]
  | .lowerTwo => ![1/2,-3/2,1]
  | .upperOne => ![-3/2,1/2,1]
  | .upperTwo | .rightLower | .rightUpper => ![1,0,-1]
  | .childTop => ![-1/3,-1/3,2/3]
  | .childBottom => ![-2/3,1/3,1/3]

/-- Kernel evaluation of the physical moments for the complete finite catalogue. -/
theorem gradient_moments (s : Shape) : gram s *ᵥ unitGradient s = unitMoments s := by
  cases s <;> decide +kernel

noncomputable section

variable {n : ℕ}

def cellAmplitude : Cell n → ℝ
  | none | some (.left _) => amplitude 0
  | some (.column i _ _) => amplitude i.val
  | some (.right _) | some .tip => amplitude n

private theorem vertex_potential (c : Cell n) (k : Fin 3) :
    potential (coarseVertices c k) =
      cellAmplitude c * (unitPotential (coarseShape c) k : ℝ) := by
  cases c with
  | none => fin_cases k <;> norm_num [potential, coarseVertices, cellAmplitude, unitPotential,
      coarseShape, Matrix.cons_val_two]
  | some c =>
    cases c with
    | left t | right t => cases t <;> fin_cases k <;> norm_num [potential, coarseVertices,
        ordinaryVertices, cellAmplitude, coarseShape, shape, unitPotential, Matrix.cons_val_two, Fin.ext_iff] <;> ring
    | column i t f => cases t <;> cases f <;> fin_cases k <;> norm_num [potential, coarseVertices,
        ordinaryVertices, cellAmplitude, coarseShape, shape, unitPotential, Matrix.cons_val_two,
        Fin.val_succ, amplitude_succ, Fin.ext_iff] <;> ring
    | tip => fin_cases k <;> norm_num [potential, coarseVertices, ordinaryVertices, cellAmplitude,
        coarseShape, shape, unitPotential, Matrix.cons_val_two] <;> ring

theorem localized_p (c : Cell n) : coarseLocal (p n) c =
    cellAmplitude c • realVec (unitGradient (coarseShape c)) := by
  funext k
  rw [p, local_gradient, vertex_potential, vertex_potential]
  simp [unitGradient, realVec, mul_sub]

private def moment (x : Coarse n) (c : Cell n) : ℝ :=
  cellAmplitude c * (coarseLocal x c ⬝ᵥ realVec (unitMoments (coarseShape c)))

private theorem local_test (x : Coarse n) (c : Cell n) :
    localForm (coarseShape c) (coarseLocal x c) (coarseLocal (p n) c) = moment x c := by
  rw [localForm, toBilin'_apply', localized_p, mulVec_smul, realMat_mulVec, gradient_moments, dotProduct_smul]
  rfl

private def edgeFlux (x : Coarse n) (i : Fin (n+1)) : ℝ :=
  amplitude i.val * (x (.inl (.vertical i false)) - x (.inl (.vertical i true)))

/-- The physical right-hand side tests the constant broken field (-1,0) on the source. -/
def load (x : Coarse n) : ℝ := (x (.inl (.leftSpoke true)) + x (.inl (.leftSpoke false))) / 2

theorem source_load (x : Coarse n) :
    load x = ![x (.inl (.leftSpoke true)), x (.inl (.leftSpoke false)), x (.inr ())] ⬝ᵥ
      realVec (fun j => WhitneyWriteHaloControlsSource.load j 0) := by
  rw [WhitneyWriteHaloControlsSource.load_entries]
  norm_num [load, realVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  ring

private theorem left_cancellation (x : Coarse n) :
    moment x none + (moment x (some (.left true)) + moment x (some (.left false))) =
      load x + edgeFlux x 0 := by
  norm_num [moment, coarseLocal, coarseIncidence, ordinaryIncidence, signed, coarseShape, shape,
    unitMoments, cellAmplitude, realVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, load, edgeFlux]
  ring

private theorem column_cancellation (x : Coarse n) (i : Fin n) :
    (moment x (some (.column i true true)) + moment x (some (.column i true false))) +
      (moment x (some (.column i false true)) + moment x (some (.column i false false))) =
        edgeFlux x i.succ - edgeFlux x i.castSucc := by
  norm_num [moment, coarseLocal, coarseIncidence, ordinaryIncidence, signed, coarseShape, shape,
    unitMoments, cellAmplitude, realVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
    edgeFlux, Fin.val_succ, amplitude_succ]
  ring

private theorem right_cancellation (x : Coarse n) :
    (moment x (some (.right true)) + moment x (some (.right false))) + moment x (some .tip) =
      -edgeFlux x (Fin.last n) := by
  norm_num [moment, coarseLocal, coarseIncidence, ordinaryIncidence, signed, coarseShape, shape,
    unitMoments, cellAmplitude, realVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, edgeFlux]
  ring

private def ordinaryEquiv (n : ℕ) : (Bool ⊕ (Fin n × Bool × Bool) ⊕ Bool ⊕ Unit) ≃ Ordinary n where
  toFun
    | .inl t => .left t
    | .inr (.inl (i,t,f)) => .column i t f
    | .inr (.inr (.inl t)) => .right t
    | .inr (.inr (.inr _)) => .tip
  invFun
    | .left t => .inl t
    | .column i t f => .inr (.inl (i,t,f))
    | .right t => .inr (.inr (.inl t))
    | .tip => .inr (.inr (.inr ()))
  left_inv := by rintro (t | ⟨i,t,f⟩ | t | ⟨⟩) <;> rfl
  right_inv := by rintro (t | ⟨i,t,f⟩ | t | _) <;> rfl

private theorem ordinary_sum (f : Ordinary n → ℝ) : ∑ c, f c =
    (f (.left true) + f (.left false)) +
      ((∑ i, ((f (.column i true true) + f (.column i true false)) +
        (f (.column i false true) + f (.column i false false)))) +
      ((f (.right true) + f (.right false)) + f .tip)) := by
  rw [← Equiv.sum_comp (ordinaryEquiv n) f]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, ordinaryEquiv]

private theorem telescope (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  linarith

/-- Complete assembled edge equation, tested against every native real cochain. -/
theorem coarse_mass_p (x : Coarse n) : coarseMass n x (p n) = load x := by
  simp only [coarseMass_apply, local_test, Fintype.sum_option, ordinary_sum, column_cancellation,
    right_cancellation, telescope]
  linarith only [left_cancellation x]

theorem p_energy (n : ℕ) : coarseMass n (p n) (p n) = 1/2 := by
  rw [coarse_mass_p]
  norm_num [load, p, gradient, coarseEnds, commonEnds, potential]

end
end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.coarse_mass_p' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.coarse_mass_p
