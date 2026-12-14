import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The real six-layer Hall transform. The two parity means are removed
before inverting the velocity quarter-turn. Magnetic coordinates are unchanged. -/

namespace Mhd.HallSixLayer

noncomputable section

theorem val_five {α : Type} (a b c d e f : α) : ![a,b,c,d,e,f] 5 = f := rfl

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four val_five

abbrev LayerVec := Fin 6 → ℝ
abbrev Vec := Fin 4 → ℝ

/-- Periodic centered difference with indices in increasing layer order. -/
def C (f : LayerVec) : LayerVec :=
  ![(f 1 - f 5)/2, (f 2 - f 0)/2, (f 3 - f 1)/2,
    (f 4 - f 2)/2, (f 5 - f 3)/2, (f 0 - f 4)/2]

def M (f : LayerVec) : LayerVec := ![0, 0, f 2, f 3, 0, 0]

def H (c : ℝ) (f : LayerVec) : LayerVec := -C (C f + c • M (C f))

def Live (f : LayerVec) : Prop :=
  f 0 + f 2 + f 4 = 0 ∧ f 1 + f 3 + f 5 = 0

def P (f : LayerVec) : LayerVec :=
  let u := (f 0 + f 2 + f 4)/3
  let v := (f 1 + f 3 + f 5)/3
  f - ![u, v, u, v, u, v]

def high (f : LayerVec) : LayerVec := (-2 : ℝ) • C (M (C f))

theorem kernel_iff (f : LayerVec) :
    C f = 0 ↔ ∃ u v : ℝ, f = ![u, v, u, v, u, v] := by
  constructor
  · intro h
    have h' := fun i => congrFun h i
    have h1 := h' 1
    have h2 := h' 2
    have h4 := h' 4
    have h5 := h' 5
    norm_num [C] at h1 h2 h4 h5
    refine ⟨f 0, f 1, ?_⟩
    funext i
    fin_cases i <;> norm_num <;> linarith!
  · rintro ⟨u, v, rfl⟩
    funext i
    fin_cases i <;> norm_num [C]

theorem live_iff_perp (f : LayerVec) :
    Live f ↔ ∀ g, C g = 0 → dotProduct f g = 0 := by
  constructor
  · rintro ⟨he, ho⟩ g hg
    obtain ⟨u, v, rfl⟩ := (kernel_iff g).mp hg
    simp [dotProduct, Fin.sum_univ_succ]
    linear_combination u * he + v * ho
  · intro h
    have he := h ![1, 0, 1, 0, 1, 0] ((kernel_iff _).mpr ⟨_, _, rfl⟩)
    have ho := h ![0, 1, 0, 1, 0, 1] ((kernel_iff _).mpr ⟨_, _, rfl⟩)
    simp [dotProduct, Fin.sum_univ_succ] at he ho
    constructor <;> linarith

theorem live_C (f : LayerVec) : Live (C f) := by
  constructor <;> norm_num [C] <;> ring!

theorem Live.project {f : LayerVec} (hf : Live f) : P f = f := by
  funext i
  fin_cases i <;> simp [P, hf.1, hf.2] <;> rfl

theorem C_skew (f g : LayerVec) : dotProduct (C f) g = -dotProduct f (C g) := by
  simp [dotProduct, Fin.sum_univ_succ, C]
  ring

theorem C_sq (f : LayerVec) : C (C f) = (-3/4 : ℝ) • P f := by
  funext i
  fin_cases i <;> norm_num [C, P] <;> ring!

theorem H_split (c : ℝ) (f : LayerVec) :
    H c f = (3/4 : ℝ) • P f + (c/2) • high f := by
  funext i
  fin_cases i <;> norm_num [H, high, C, M, P] <;> ring!

/-- An explicit off-diagonal entry rules out simultaneous diagonalization. -/
theorem commutator_entry (c : ℝ) :
    let e : LayerVec := ![0, 1, 0, 0, 0, 0]
    C (H c e) 0 - H c (C e) 0 = c/8 := by
  norm_num [C, H, M]
  ring

theorem noncommuting {c : ℝ} (hc : 0 < c) :
    ¬ Function.Commute C (H c) := by
  intro h
  have he := commutator_entry c
  dsimp only at he
  rw [h _, sub_self] at he
  linarith

def ω : ℝ := Real.sqrt 3 / 2
def T (f : LayerVec) : LayerVec := ω⁻¹ • C f

theorem ω_sq : ω ^ 2 = 3/4 := by
  unfold ω
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem ω_ne : ω ≠ 0 := by
  intro h
  have := ω_sq
  rw [h] at this
  norm_num at this

theorem C_smul (a : ℝ) (f : LayerVec) : C (a • f) = a • C f := by
  funext i
  fin_cases i <;> simp [C] <;> ring!

theorem T_C (f : LayerVec) : T (C f) = (-ω) • P f := by
  rw [T, C_sq, smul_smul, show ω⁻¹ * (-3 / 4) = -ω by
    rw [show -3/4 = ω * -ω by nlinarith [ω_sq], inv_mul_cancel_left₀ ω_ne]]

theorem T_sq (f : LayerVec) : T (T f) = -P f := by
  rw [T, T, C_smul, ← T, T_C, smul_smul, mul_neg, inv_mul_cancel₀ ω_ne, neg_one_smul]

theorem live_T (f : LayerVec) : Live (T f) := by
  constructor <;> simp [T, C] <;> ring!

theorem T_skew (f g : LayerVec) : dotProduct (T f) g = -dotProduct f (T g) := by
  rw [T, T, smul_dotProduct, dotProduct_smul, C_skew, smul_neg]

theorem T_isometry {f g : LayerVec} (hg : Live g) :
    dotProduct (T f) (T g) = dotProduct f g := by
  rw [T_skew, T_sq, hg.project, dotProduct_neg, neg_neg]




/-! The analysis and synthesis maps below use the four real eigenvectors.
The first two have norm factor 1/√6 and the last two have factor 1/√2. -/

private def a := Real.sqrt 6 / 6
private def b := Real.sqrt 2 / 2

private theorem a_sq : a ^ 2 = 1/6 := by
  unfold a
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

private theorem b_sq : b ^ 2 = 1/2 := by
  unfold b
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

def analyze (f : LayerVec) : Vec :=
  ![a*(f 1 + f 3 - 2*f 5), a*(-2*f 0 + f 2 + f 4),
    b*(f 1 - f 3), b*(f 2 - f 4)]

def synth (x : Vec) : LayerVec :=
  ![-2*a*x 1, a*x 0 + b*x 2, a*x 1 + b*x 3, a*x 0 - b*x 2, a*x 1 - b*x 3, -2*a*x 0]

theorem live_synth (x : Vec) : Live (synth x) := by
  constructor <;> simp [synth] <;> ring

theorem synth_analyze (f : LayerVec) : synth (analyze f) = P f := by
  funext i
  fin_cases i <;> simp [synth, analyze, P] <;> ring_nf <;>
    simp only [a_sq, b_sq] <;> ring!

theorem analyze_synth (x : Vec) : analyze (synth x) = x := by
  funext i
  fin_cases i <;> simp [synth, analyze] <;> ring_nf <;>
    simp only [a_sq, b_sq] <;> ring!

theorem analyze_adjoint (f : LayerVec) (x : Vec) :
    dotProduct (analyze f) x = dotProduct f (synth x) := by
  simp [analyze, synth, dotProduct, Fin.sum_univ_succ]
  ring

theorem analyze_isometry {f g : LayerVec} (hg : Live g) :
    dotProduct (analyze f) (analyze g) = dotProduct f g := by
  rw [analyze_adjoint, synth_analyze, hg.project]

theorem analyze_smul (t : ℝ) (f : LayerVec) : analyze (t • f) = t • analyze f := by
  funext i
  fin_cases i <;> simp [analyze] <;> ring!

theorem analyze_add (f g : LayerVec) :
    analyze (f + g) = analyze f + analyze g := by
  funext i
  fin_cases i <;> simp [analyze] <;> ring!

theorem analyze_sub (f g : LayerVec) :
    analyze (f - g) = analyze f - analyze g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, analyze_add, analyze_smul, neg_one_smul, sub_eq_add_neg]

theorem analyze_P (f : LayerVec) : analyze (P f) = analyze f := by
  rw [← synth_analyze, analyze_synth]

def multiplier (c : ℝ) : Vec := ![1, 1, 1 + 2*c/3, 1 + 2*c/3]

theorem analyze_high (f : LayerVec) :
    analyze (high f) = ![0, 0, analyze f 2, analyze f 3] := by
  funext i
  fin_cases i <;> norm_num [high, C, M, analyze] <;> ring_nf <;> simp

theorem analyze_H (c : ℝ) (f : LayerVec) (k : Fin 4) :
    analyze (H c f) k = multiplier c k * (3/4) * analyze f k := by
  rw [H_split, analyze_add, analyze_smul, analyze_P, analyze_smul, analyze_high]
  fin_cases k <;> simp [multiplier] <;> ring!

end
end Mhd.HallSixLayer
