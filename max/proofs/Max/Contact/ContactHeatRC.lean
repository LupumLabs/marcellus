import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous, source-free RC contact heat

Each positive capacitor connects a contact node to the shared reference. All contacts close
at the same fast time and have constant positive conductances. The state is a voltage.
An exact checker can verify
the matrix equation with the capacitances on either side and evaluate the certified form on
centered *charge*. This avoids division by capacitances in the matrix check.
-/

namespace Max.ContactHeatRC

open Matrix Filter Topology
open scoped BigOperators

variable {N E : Type*} [Fintype N] [DecidableEq N] [Fintype E]

/-- A finite oriented contact list. Parallel contacts have separate names and power readings. -/
structure Contacts (N E : Type*) where
  tail : E → N
  head : E → N

namespace Contacts

def incidence (g : Contacts N E) : Matrix E N ℝ := fun e i =>
  (if g.tail e = i then 1 else 0) - (if g.head e = i then 1 else 0)

noncomputable def laplacian (g : Contacts N E) (r : E → ℝ) : Matrix N N ℝ :=
  g.incidenceᵀ * Matrix.of (fun e i => r e * g.incidence e i)

noncomputable def loss (g : Contacts N E) (r : E → ℝ) (v : N → ℝ) : ℝ :=
  ∑ e, r e * (v (g.tail e) - v (g.head e)) ^ 2

omit [Fintype E] in
theorem incidence_mulVec (g : Contacts N E) (v : N → ℝ) (e : E) :
    (g.incidence *ᵥ v) e = v (g.tail e) - v (g.head e) := by
  simp [Matrix.mulVec, dotProduct, incidence, sub_mul, ite_mul, Finset.sum_sub_distrib]

omit [Fintype N] in
theorem laplacian_entries (g : Contacts N E) (r : E → ℝ) (i j : N) :
    g.laplacian r i j = ∑ e, g.incidence e i * (r e * g.incidence e j) := rfl

omit [Fintype N] in
theorem laplacian_transpose (g : Contacts N E) (r : E → ℝ) :
    (g.laplacian r)ᵀ = g.laplacian r := by
  ext i j
  change (∑ e, g.incidence e j * (r e * g.incidence e i)) = _
  rw [laplacian_entries]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype E] in
private theorem scaled_rows (g : Contacts N E) (r : E → ℝ) (v : N → ℝ) :
    Matrix.of (fun e i => r e * g.incidence e i) *ᵥ v =
      fun e => r e * (g.incidence *ᵥ v) e := by
  funext e
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem laplacian_constant (g : Contacts N E) (r : E → ℝ) (z : ℝ) :
    g.laplacian r *ᵥ (fun _ => z) = 0 := by
  rw [laplacian, ← mulVec_mulVec, scaled_rows]
  simp only [incidence_mulVec, sub_self, mul_zero]
  exact mulVec_zero _

theorem laplacian_energy (g : Contacts N E) (r : E → ℝ) (v : N → ℝ) :
    v ⬝ᵥ (g.laplacian r *ᵥ v) = g.loss r v := by
  rw [laplacian, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, scaled_rows]
  simp only [dotProduct, loss, incidence_mulVec]
  apply Finset.sum_congr rfl
  intro e _
  ring

end Contacts

/-- Capacitance-weighted mean, defined for the nonempty positive-capacitance network. -/
noncomputable def mean (c v : N → ℝ) : ℝ := (∑ i, c i * v i) / ∑ i, c i

noncomputable def centered (c v : N → ℝ) : N → ℝ := fun i => v i - mean c v

noncomputable def potential (c : N → ℝ) (W : Matrix N N ℝ) (v : N → ℝ) : ℝ :=
  let q := diagonal c *ᵥ v
  q ⬝ᵥ (W *ᵥ q)

noncomputable def dissipation (L : Matrix N N ℝ) (c : N → ℝ) (W : Matrix N N ℝ)
    (v : N → ℝ) : ℝ :=
  (L *ᵥ v) ⬝ᵥ (W *ᵥ (diagonal c *ᵥ v)) +
    (diagonal c *ᵥ v) ⬝ᵥ (W *ᵥ (L *ᵥ v))

/-- The exact matrix identity checked before evaluating the marked heat. -/
def ExactForm (L : Matrix N N ℝ) (c : N → ℝ) (W : Matrix N N ℝ)
    (r : ℝ) (b : N → ℝ) : Prop :=
  L * W * diagonal c + diagonal c * W * L = r • vecMulVec b b

/-- The native loop checks one ordered triangle using rows of two symmetric matrices. -/
theorem exactForm_of_lower_rows [LinearOrder N] {L W : Matrix N N ℝ} {c b : N → ℝ} {r : ℝ}
    (symL : Lᵀ = L) (symW : Wᵀ = W)
    (rows : ∀ i j, j ≤ i →
      (L i ⬝ᵥ W j)*c j + (L j ⬝ᵥ W i)*c i = r*b i*b j) :
    ExactForm L c W r b := by
  have allRows (i j : N) : (L i ⬝ᵥ W j)*c j + (L j ⬝ᵥ W i)*c i = r*b i*b j := by
    rcases le_total j i with h|h
    · exact rows i j h
    · rw [add_comm, rows j i h]
      ring
  have left (i j : N) : (L*W) i j = L i ⬝ᵥ W j := by
    change (L i ⬝ᵥ fun k => W k j) = _
    exact congrArg (fun f => L i ⬝ᵥ f) (congrFun symW j)
  have right (i j : N) : (W*L) i j = L j ⬝ᵥ W i := by
    change (W i ⬝ᵥ (fun k => L k j)) = _
    rw [dotProduct_comm]
    exact congrArg (fun f => f ⬝ᵥ W i) (congrFun symL j)
  unfold ExactForm
  rw [Matrix.mul_assoc (diagonal c)]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, left, right]
  linear_combination allRows i j

/-- A global voltage trajectory of the admitted constant, source-free RC law. -/
def Follows (c : N → ℝ) (L : Matrix N N ℝ) (v : ℝ → N → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun s => v s i) (-((L *ᵥ v t) i) / c i) t

private noncomputable def generator (c : N → ℝ) (L : Matrix N N ℝ) :
    (N → ℝ) →L[ℝ] (N → ℝ) :=
  (Matrix.toLin' (diagonal (fun i => -(c i)⁻¹) * L)).toContinuousLinearMap

private theorem generator_apply (c : N → ℝ) (L : Matrix N N ℝ) (v : N → ℝ) (i : N) :
    generator c L v i = -((L *ᵥ v) i) / c i := by
  change (Matrix.toLin' (diagonal (fun j => -(c j)⁻¹) * L) v) i = _
  rw [Matrix.toLin'_apply, ← mulVec_mulVec, mulVec_diagonal, div_eq_mul_inv]
  ring

/-- Every initial voltage has a global solution of the constant linear law. Negative fast times
supply a mathematical extension of the closed network, independent of the pre-event history. -/
theorem follows_exists (c v₀ : N → ℝ) (L : Matrix N N ℝ) :
    ∃ v : ℝ → N → ℝ, v 0 = v₀ ∧ Follows c L v := by
  let A := generator c L
  let v : ℝ → N → ℝ := fun t => (NormedSpace.exp (t • A)) v₀
  refine ⟨v,?_,?_⟩
  · simp [v]
  intro t i
  have he := hasDerivAt_exp_smul_const' A t
  have h := ((ContinuousLinearMap.apply ℝ (N → ℝ) v₀).hasFDerivAt).comp_hasDerivAt t he
  have hi := hasDerivAt_pi.mp h i
  change HasDerivAt (fun t => v t i) ((generator c L (v t)) i) t at hi
  rwa [generator_apply] at hi

theorem follows_unique {c : N → ℝ} {L : Matrix N N ℝ} {v w : ℝ → N → ℝ}
    (hv : Follows c L v) (hw : Follows c L w) (initial : v 0 = w 0) : v = w := by
  let A := generator c L
  apply ODE_solution_unique_univ (v := fun _ x => A x) (s := fun _ => Set.univ)
    (fun _ => A.lipschitz.lipschitzOnWith) _ _ initial
  · intro t
    refine ⟨hasDerivAt_pi.mpr (fun i => ?_), Set.mem_univ _⟩
    simpa only [A, generator_apply] using hv t i
  · intro t
    refine ⟨hasDerivAt_pi.mpr (fun i => ?_), Set.mem_univ _⟩
    simpa only [A, generator_apply] using hw t i

omit [DecidableEq N] in
private theorem dot_deriv {v w : ℝ → N → ℝ} {dv dw : N → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s => v s i) (dv i) t)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (dw i) t) :
    HasDerivAt (fun s => v s ⬝ᵥ w s) (dv ⬝ᵥ w t + v t ⬝ᵥ dw) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hv i).mul (hw i)))

omit [DecidableEq N] in
private theorem matrix_deriv (A : Matrix N N ℝ) {v : ℝ → N → ℝ} {dv : N → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s => v s i) (dv i) t) (i : N) :
    HasDerivAt (fun s => (A *ᵥ v s) i) ((A *ᵥ dv) i) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hv j).const_mul (A i j))

omit [DecidableEq N] in
private theorem move_mulVec (A : Matrix N N ℝ) (x y : N → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem exact_value {L W : Matrix N N ℝ} {c b v : N → ℝ} {r : ℝ}
    (sym : Lᵀ = L) (h : ExactForm L c W r b) :
    (L *ᵥ v) ⬝ᵥ (W *ᵥ (diagonal c *ᵥ v)) +
      (diagonal c *ᵥ v) ⬝ᵥ (W *ᵥ (L *ᵥ v)) = r * (b ⬝ᵥ v)^2 := by
  rw [move_mulVec L, sym, move_mulVec (diagonal c), diagonal_transpose]
  simp only [mulVec_mulVec, ← dotProduct_add, ← add_mulVec, ← Matrix.mul_assoc]
  rw [h, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_comm v b]
  simp only [op_smul_eq_smul, smul_eq_mul]
  ring

theorem potential_deriv_form {c : N → ℝ} {L : Matrix N N ℝ} (W : Matrix N N ℝ)
    (hc : ∀ i, 0 < c i)
    {v : ℝ → N → ℝ} (ode : Follows c L v) (t : ℝ) :
    HasDerivAt (fun s => potential c W (v s)) (-dissipation L c W (v t)) t := by
  have hq (i : N) : HasDerivAt (fun s => (diagonal c *ᵥ v s) i) (-(L *ᵥ v t) i) t := by
    simpa [mulVec_diagonal, (hc i).ne', mul_div_cancel₀, mul_div_cancel_left₀]
      using (ode t i).const_mul (c i)
  have deriv := dot_deriv hq (matrix_deriv W hq)
  convert deriv using 1
  · rfl
  change -dissipation L c W (v t) = (-(L *ᵥ v t)) ⬝ᵥ _ + _ ⬝ᵥ (W *ᵥ (-(L *ᵥ v t)))
  rw [neg_dotProduct, mulVec_neg, dotProduct_neg, ← neg_add]
  rfl

theorem potential_deriv {c b : N → ℝ} {L W : Matrix N N ℝ} {r : ℝ}
    (hc : ∀ i, 0 < c i) (sym : Lᵀ = L) (h : ExactForm L c W r b)
    {v : ℝ → N → ℝ} (ode : Follows c L v) (t : ℝ) :
    HasDerivAt (fun s => potential c W (v s)) (-(r * (b ⬝ᵥ v t)^2)) t := by
  simpa only [dissipation, exact_value sym h] using potential_deriv_form W hc ode t

/-- Finite-time heat equals the decrease of the registered quadratic charge potential. -/
theorem exact_integral {c b : N → ℝ} {L W : Matrix N N ℝ} {r : ℝ}
    (hc : ∀ i, 0 < c i) (sym : Lᵀ = L) (h : ExactForm L c W r b)
    {v : ℝ → N → ℝ} (ode : Follows c L v) (s t : ℝ) :
    ∫ u in s..t, r * (b ⬝ᵥ v u)^2 = potential c W (v s) - potential c W (v t) := by
  have hv (i : N) : Continuous (fun u => v u i) :=
    continuous_iff_continuousAt.mpr fun u => (ode u i).continuousAt
  have hb : Continuous (fun u => b ⬝ᵥ v u) :=
    continuous_finsetSum Finset.univ (fun i _ => (hv i).const_mul (b i))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => potential c W (v u)) (f' := fun u => -(r * (b ⬝ᵥ v u)^2))
    (a := s) (b := t) (fun u _ => potential_deriv hc sym h ode u)
    ((continuous_const.mul (hb.pow 2)).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at hi
  linarith

namespace Contacts

/-- Each connectedness witness is a finite walk of actual contacts, in either direction. -/
def Connected (g : Contacts N E) : Prop := ∀ i j : N,
  Relation.ReflTransGen (fun k l => ∃ e, (k = g.tail e ∧ l = g.head e) ∨
    (k = g.head e ∧ l = g.tail e)) i j

omit [Fintype N] in
theorem laplacian_combine (g : Contacts N E) (a b : ℝ) (p q : E → ℝ) :
    g.laplacian (fun e => a*p e + b*q e) = a • g.laplacian p + b • g.laplacian q := by
  ext i j
  simp only [laplacian_entries, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- A common change of conductance scale preserves the same quadratic heat witness. -/
theorem exactForm_scale (g : Contacts N E) {r : E → ℝ} {m : E} {c : N → ℝ}
    {W : Matrix N N ℝ} (h : ExactForm (g.laplacian r) c W (r m) (g.incidence m)) (a : ℝ) :
    ExactForm (g.laplacian (fun e => a*r e)) c W (a*r m) (g.incidence m) := by
  have hl : g.laplacian (fun e => a*r e) = a • g.laplacian r := by
    simpa using g.laplacian_combine a 0 r r
  unfold ExactForm at h ⊢
  rw [hl, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_smul]

/-- One charge potential controls the named power on all centered voltages. -/
def UpperForm (g : Contacts N E) (c : N → ℝ) (W : Matrix N N ℝ) (r : E → ℝ) (m : E) : Prop :=
  ∀ v : N → ℝ, (∑ i, c i*v i) = 0 →
    r m*(v (g.tail m)-v (g.head m))^2 ≤ dissipation (g.laplacian r) c W v

/-- The witness is fixed across an entire affine segment of simultaneous rate vectors. -/
theorem upperForm_segment (g : Contacts N E) {c : N → ℝ} {W : Matrix N N ℝ}
    {p q : E → ℝ} {m : E} (hp : g.UpperForm c W p m) (hq : g.UpperForm c W q m)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    g.UpperForm c W (fun e => (1-t)*p e+t*q e) m := by
  intro v hz
  have h := add_le_add (mul_le_mul_of_nonneg_left (hp v hz) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (hq v hz) ht)
  simp only [dissipation, laplacian_combine, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h ⊢
  linarith

omit [Fintype N] [DecidableEq N] in
theorem loss_nonneg (g : Contacts N E) (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (v : N → ℝ) :
    0 ≤ g.loss r v := Finset.sum_nonneg (fun e _ => mul_nonneg (hr e) (sq_nonneg _))

omit [Fintype N] [DecidableEq N] in
private theorem walk_bound (g : Contacts N E) (r : E → ℝ) (hr : ∀ e, 0 < r e)
    (conn : g.Connected) (i j : N) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ v : N → ℝ, (v i - v j)^2 ≤ k * g.loss r v := by
  have edge (e : E) (v : N → ℝ) :
      (v (g.tail e) - v (g.head e))^2 ≤ (r e)⁻¹ * g.loss r v := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (hr e)).2
    rw [mul_comm]
    exact Finset.single_le_sum (f := fun m => r m * (v (g.tail m) - v (g.head m))^2)
      (fun m _ => mul_nonneg (hr m).le (sq_nonneg _)) (Finset.mem_univ e)
  induction conn i j with
  | refl => exact ⟨0, le_rfl, fun _ => by simp⟩
  | @tail j k _ hjk ih =>
    obtain ⟨K,hK,hpath⟩ := ih
    obtain ⟨e,he⟩ := hjk
    refine ⟨2*(K+(r e)⁻¹), mul_nonneg (by norm_num) (add_nonneg hK (inv_pos.mpr (hr e)).le), fun v => ?_⟩
    have hlast : (v j-v k)^2 ≤ (r e)⁻¹*g.loss r v := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact edge _ _
      · rw [sub_sq_comm]
        exact edge e v
    have hs := sq_nonneg ((v i-v j)-(v j-v k))
    nlinarith [hpath v]

omit [DecidableEq N] in
/-- A graph-dependent positive energy gap on the zero-total-charge voltage subspace. -/
theorem exists_gap [Nonempty N] (g : Contacts N E) (conn : g.Connected)
    (c : N → ℝ) (hc : ∀ i, 0 < c i) (r : E → ℝ) (hr : ∀ e, 0 < r e) :
    ∃ k : ℝ, 0 < k ∧ ∀ v : N → ℝ, (∑ i, c i*v i) = 0 →
      k * (∑ i, c i*(v i)^2) ≤ g.loss r v := by
  classical
  let root : N := Classical.choice inferInstance
  choose K hK hbound using (fun i => g.walk_bound r hr conn i root)
  let B := ∑ i, c i*K i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (hc i).le (hK i))
  have hB' : 0 < B+1 := by linarith
  refine ⟨(B+1)⁻¹, inv_pos.mpr hB', fun v hcenter => ?_⟩
  have hshift : ∑ i, c i*(v i-v root)^2 =
      (∑ i, c i*(v i)^2) - (∑ i, c i*v i)*(2*v root) + (∑ i, c i)*(v root)^2 := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hbound i v) (hc i).le)
  rw [hshift,hcenter,zero_mul,sub_zero] at hv
  simp only [← mul_assoc, ← Finset.sum_mul] at hv
  have hsum : 0 ≤ (∑ i, c i)*(v root)^2 :=
    mul_nonneg (Finset.sum_nonneg (fun i _ => (hc i).le)) (sq_nonneg _)
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hB').2
  change _ ≤ B*g.loss r v at hv
  nlinarith [g.loss_nonneg r (fun e => (hr e).le) v]

/-- Constant physical charge follows from the column sums of the oriented Laplacian. -/
theorem charge_conserved (g : Contacts N E) {c : N → ℝ} (hc : ∀ i, 0 < c i)
    {r : E → ℝ} {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) (t : ℝ) :
    ∑ i, c i*v t i = ∑ i, c i*v 0 i := by
  have hz (s : ℝ) : (fun _ : N => (1:ℝ)) ⬝ᵥ (g.laplacian r *ᵥ v s) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, laplacian_transpose, laplacian_constant,
      zero_dotProduct]
  have hder (s : ℝ) : HasDerivAt (fun u => ∑ i, c i * v u i) 0 s := by
    have hq (i : N) : HasDerivAt (fun u => c i * v u i) (-((g.laplacian r *ᵥ v s) i)) s := by
      convert (ode s i).const_mul (c i) using 1 <;> first | rfl | field_simp [(hc i).ne']
    simpa only [Finset.sum_neg_distrib, show (∑ i, (g.laplacian r *ᵥ v s) i) = 0 by
      simpa only [dotProduct, one_mul] using hz s, neg_zero] using
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hq i))
  exact is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0

private theorem shifted_follows (g : Contacts N E) {c : N → ℝ} {r : E → ℝ}
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) (z : ℝ) :
    Follows c (g.laplacian r) (fun s i => v s i-z) := by
  intro t i
  have h : g.laplacian r *ᵥ (fun j => v t j-z) = g.laplacian r *ᵥ v t := by
    change g.laplacian r *ᵥ (v t - fun _ => z) = _
    rw [mulVec_sub, laplacian_constant, sub_zero]
  rw [h]
  exact (ode t i).sub_const z

private theorem shifted_center [Nonempty N] (g : Contacts N E) {c : N → ℝ} (hc : ∀ i, 0 < c i)
    {r : E → ℝ} {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) (t : ℝ) :
    (∑ i, c i*(v t i-mean c (v 0))) = 0 := by
  have hc' : 0 < ∑ i, c i := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mean, g.charge_conserved hc ode t]
  field_simp [hc'.ne']
  ring

/-- Twice the stored capacitor energy changes at minus twice the total contact power. -/
theorem energy_deriv (g : Contacts N E) {c : N → ℝ} (hc : ∀ i, 0 < c i)
    {r : E → ℝ} {x : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) x) (t : ℝ) :
    HasDerivAt (fun s => ∑ i, c i * (x s i)^2) (-2*g.loss r (x t)) t := by
  have hterm (i : N) : HasDerivAt (fun s => c i*(x s i)^2)
      (-2*(x t i * (g.laplacian r *ᵥ x t) i)) t := by
    convert ((ode t i).pow 2).const_mul (c i) using 1 <;> first | rfl | (field_simp [(hc i).ne']; ring)
  rw [← laplacian_energy, dotProduct, Finset.mul_sum]
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)

private theorem centered_decay [Nonempty N] (g : Contacts N E) (conn : g.Connected)
    {c : N → ℝ} (hc : ∀ i, 0 < c i) {r : E → ℝ} (hr : ∀ e, 0 < r e)
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) :
    Tendsto (fun t i => v t i - mean c (v 0)) atTop (𝓝 0) := by
  let x : ℝ → N → ℝ := fun t i => v t i - mean c (v 0)
  let en : ℝ → ℝ := fun t => ∑ i, c i*(x t i)^2
  have hode := g.shifted_follows ode (mean c (v 0))
  obtain ⟨k,hk,hgap⟩ := g.exists_gap conn c hc r hr
  have hbound (t : ℝ) (ht : 0 ≤ t) : Real.exp (2*k*t)*en t ≤ en 0 := by
    have hw (s : ℝ) : HasDerivAt (fun z => Real.exp (2*k*z)*en z)
        (Real.exp (2*k*s)*(2*k*en s-2*g.loss r (x s))) s := by
      have h₁ := ((hasDerivAt_id s).const_mul (2*k)).exp
      simp only [id_eq] at h₁
      have h₂ : HasDerivAt en (-2*g.loss r (x s)) s := g.energy_deriv hc hode s
      convert h₁.mul h₂ using 1 <;> first | rfl | ring
    have hanti := antitone_of_hasDerivAt_nonpos hw (fun s =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
        have hh : k*en s ≤ g.loss r (x s) := hgap (x s) (g.shifted_center hc ode s)
        linarith))
    simpa using hanti ht
  have he : Tendsto (fun t : ℝ => Real.exp (-(2*k*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (show 0 < 2*k by linarith)).mpr tendsto_id)
  have hcap : Tendsto (fun t : ℝ => en 0 / Real.exp (2*k*t)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_zero] using
      ((tendsto_const_nhds (x := en 0)).mul he)
  have hE : Tendsto en atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun t => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hc i).le (sq_nonneg (x t i))))) _ hcap
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (le_div_iff₀ (Real.exp_pos _)).2 (by rw [mul_comm]; exact hbound t ht)
  apply tendsto_pi_nhds.mpr
  intro i
  have hsq : Tendsto (fun t => (x t i)^2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun t => en t / c i) (fun _ => sq_nonneg _) ?_ ?_
    · intro t
      apply (le_div_iff₀ (hc i)).2
      rw [mul_comm]
      exact Finset.single_le_sum (f := fun j => c j * (x t j)^2)
        (fun j _ => mul_nonneg (hc j).le (sq_nonneg _)) (Finset.mem_univ i)
    · simpa only [zero_div] using hE.div_const (c i)
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq

/-- The reset is the initial capacitance-weighted mean at every node. -/
theorem reset_limit [Nonempty N] (g : Contacts N E) (conn : g.Connected)
    {c : N → ℝ} (hc : ∀ i, 0 < c i) {r : E → ℝ} (hr : ∀ e, 0 < r e)
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) (i : N) :
    Tendsto (fun t => v t i) atTop (𝓝 (mean c (v 0))) := by
  have h := tendsto_pi_nhds.mp (g.centered_decay conn hc hr ode) i
  simpa using h.add_const (mean c (v 0))

/-- The energy lost in the ideal reset equals the time integral of all contact powers. -/
theorem total_heat_limit [Nonempty N] (g : Contacts N E) (conn : g.Connected)
    {c : N → ℝ} (hc : ∀ i, 0 < c i) {r : E → ℝ} (hr : ∀ e, 0 < r e)
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) :
    Tendsto (fun t : ℝ => ∫ s in 0..t, g.loss r (v s)) atTop
      (𝓝 ((∑ i, c i*(centered c (v 0) i)^2)/2)) := by
  let x : ℝ → N → ℝ := fun t i => v t i-mean c (v 0)
  let en : (N → ℝ) → ℝ := fun y => ∑ i, c i*(y i)^2
  have hode : Follows c (g.laplacian r) x := g.shifted_follows ode _
  have hx : Continuous x := continuous_pi (fun i => continuous_iff_continuousAt.mpr
    (fun t => (hode t i).continuousAt))
  have hrate : Continuous (fun t => g.loss r (x t)) := by unfold loss; fun_prop
  have heq (s : ℝ) : g.loss r (x s) = g.loss r (v s) := by
    simp [loss,x]
  have hfinite (t : ℝ) : ∫ s in 0..t, g.loss r (v s) = (en (x 0)-en (x t))/2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s => en (x s)) (f' := fun s => -2*g.loss r (x s))
      (fun u _ => g.energy_deriv hc hode u)
      ((hrate.const_mul (-2)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h
    simp only [heq] at h
    linarith
  have hcen : Continuous en := by dsimp [en]; fun_prop
  have hzero : Tendsto (fun t => en (x t)) atTop (𝓝 0) := by
    have hl : Tendsto x atTop (𝓝 0) := g.centered_decay conn hc hr ode
    simpa [Function.comp_def,en] using hcen.continuousAt.tendsto.comp hl
  change Tendsto _ atTop (𝓝 (en (x 0)/2))
  simpa only [hfinite, sub_zero] using ((tendsto_const_nhds (x := en (x 0))).sub hzero).div_const 2

private theorem running_integral_mono {p : ℝ → ℝ} (hp : Continuous p) (hn : ∀ t, 0 ≤ p t) :
    Monotone (fun t : ℝ => ∫ s in 0..t, p s) := by
  intro s t hst
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hp.intervalIntegrable 0 s) (hp.intervalIntegrable s t)
  have hpos := intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume) hst hn
  linarith

/-- Even without an attribution witness, each contact has a nonnegative integrated heat at most
the total reset loss. This proves existence for the common-form bounds below. -/
theorem exists_marked_heat [Nonempty N] (g : Contacts N E) (conn : g.Connected)
    {c : N → ℝ} (hc : ∀ i, 0 < c i) {r : E → ℝ} (hr : ∀ e, 0 < r e)
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) (m : E) :
    ∃ J : ℝ, 0 ≤ J ∧ J ≤ (∑ i, c i*(centered c (v 0) i)^2)/2 ∧
      Tendsto (fun t : ℝ => ∫ s in 0..t, r m*(v s (g.tail m)-v s (g.head m))^2)
        atTop (𝓝 J) := by
  let p : ℝ → ℝ := fun s => r m*(v s (g.tail m)-v s (g.head m))^2
  let q : ℝ → ℝ := fun s => g.loss r (v s)
  let total : ℝ := (∑ i, c i*(centered c (v 0) i)^2)/2
  let I : ℝ → ℝ := fun t => ∫ s in 0..t, p s
  have hv : Continuous v := continuous_pi (fun i =>
    continuous_iff_continuousAt.mpr (fun s => (ode s i).continuousAt))
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hq : Continuous q := by dsimp [q,loss]; fun_prop
  have hn (s : ℝ) : 0 ≤ p s := mul_nonneg (hr m).le (sq_nonneg _)
  have hmono : Monotone I := running_integral_mono hp hn
  have hmonoQ := running_integral_mono hq (fun s => g.loss_nonneg r (fun e => (hr e).le) (v s))
  have htotal := g.total_heat_limit conn hc hr ode
  have hb (t : ℝ) : I t ≤ total := by
    rcases le_total 0 t with ht|ht
    · apply le_trans (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
        (hp.intervalIntegrable 0 t) (hq.intervalIntegrable 0 t) (fun s _ =>
          Finset.single_le_sum (f := fun e => r e*(v s (g.tail e)-v s (g.head e))^2)
            (fun e _ => mul_nonneg (hr e).le (sq_nonneg _)) (Finset.mem_univ m)))
      apply le_of_tendsto_of_tendsto tendsto_const_nhds htotal
      filter_upwards [eventually_ge_atTop t] with z hz
      exact hmonoQ hz
    · apply le_trans (hmono ht)
      have hnon : 0 ≤ total := div_nonneg (Finset.sum_nonneg (fun i _ =>
        mul_nonneg (hc i).le (sq_nonneg _))) (by norm_num)
      simpa [I] using hnon
  have hlim := tendsto_atTop_ciSup hmono (show BddAbove (Set.range I) from
    ⟨total,by rintro _ ⟨t,rfl⟩; exact hb t⟩)
  refine ⟨_,?_,le_of_tendsto hlim (.of_forall hb),hlim⟩
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact intervalIntegral.integral_nonneg_of_forall ht hn

/-- A checked matrix gives the actual integral of marked contact power for every admitted RC trajectory. -/
theorem marked_heat_limit [Nonempty N] (g : Contacts N E) (conn : g.Connected)
    {c : N → ℝ} (hc : ∀ i, 0 < c i) {r : E → ℝ} (hr : ∀ e, 0 < r e)
    (m : E) {W : Matrix N N ℝ} (form : ExactForm (g.laplacian r) c W (r m) (g.incidence m))
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) :
    Tendsto (fun t : ℝ => ∫ s in 0..t, r m * (v s (g.tail m) - v s (g.head m))^2)
      atTop (𝓝 (potential c W (centered c (v 0)))) := by
  let x : ℝ → N → ℝ := fun t i => v t i - mean c (v 0)
  have hx : Tendsto x atTop (𝓝 0) := g.centered_decay conn hc hr ode
  have hcont : Continuous (potential c W) := by
    unfold potential Matrix.mulVec dotProduct
    fun_prop
  have hpot : Tendsto (fun t => potential c W (x t)) atTop (𝓝 0) := by
    simpa [potential, Function.comp_def] using hcont.continuousAt.tendsto.comp hx
  have hrow (s : ℝ) : g.incidence m ⬝ᵥ x s = v s (g.tail m) - v s (g.head m) := by
    change (g.incidence *ᵥ x s) m = _
    rw [g.incidence_mulVec]
    dsimp [x]
    ring
  have he (t : ℝ) := exact_integral hc (g.laplacian_transpose r) form
    (g.shifted_follows ode (mean c (v 0))) 0 t
  change ∀ t, ∫ s in 0..t, r m*(g.incidence m ⬝ᵥ x s)^2 =
    potential c W (x 0) - potential c W (x t) at he
  simp only [hrow] at he
  change Tendsto _ atTop (𝓝 (potential c W (x 0)))
  simpa only [he,sub_zero] using ((tendsto_const_nhds (x := potential c W (x 0))).sub hpot)

/-- A common dissipation inequality bounds the actual energy integral up to each finite horizon. -/
theorem upper_integral [Nonempty N] (g : Contacts N E) {c : N → ℝ} (hc : ∀ i, 0 < c i)
    {r : E → ℝ} {W : Matrix N N ℝ} {m : E} (upper : g.UpperForm c W r m)
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, r m*(v s (g.tail m)-v s (g.head m))^2) ≤
      potential c W (centered c (v 0)) -
        potential c W (fun i => v t i - mean c (v 0)) := by
  let x : ℝ → N → ℝ := fun t i => v t i-mean c (v 0)
  have hode : Follows c (g.laplacian r) x := g.shifted_follows ode _
  have hx : Continuous x := continuous_pi (fun i => continuous_iff_continuousAt.mpr
    (fun s => (hode s i).continuousAt))
  have hv : Continuous v := continuous_pi (fun i => continuous_iff_continuousAt.mpr
    (fun s => (ode s i).continuousAt))
  let D : ℝ → ℝ := fun s => dissipation (g.laplacian r) c W (x s)
  have hD : Continuous D := by dsimp [D,dissipation,Matrix.mulVec,dotProduct]; fun_prop
  have hp : Continuous (fun s => r m*(v s (g.tail m)-v s (g.head m))^2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s => potential c W (x s)) (f' := fun s => -(D s))
    (fun u _ => potential_deriv_form W hc hode u) (hD.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht (hp.intervalIntegrable 0 t)
    (hD.intervalIntegrable 0 t) (fun s _ => by
      simpa [x] using upper (x s) (g.shifted_center hc ode s))
  change _ ≤ potential c W (x 0)-potential c W (x t)
  linarith

/-- Every physical marked-heat limit is bounded by a registered upper form. -/
theorem upper_heat [Nonempty N] (g : Contacts N E) (conn : g.Connected)
    {c : N → ℝ} (hc : ∀ i, 0 < c i) {r : E → ℝ} (hr : ∀ e, 0 < r e)
    {W : Matrix N N ℝ} {m : E} (upper : g.UpperForm c W r m)
    {v : ℝ → N → ℝ} (ode : Follows c (g.laplacian r) v) {joules : ℝ}
    (reading : Tendsto (fun t : ℝ => ∫ s in 0..t, r m*(v s (g.tail m)-v s (g.head m))^2)
      atTop (𝓝 joules)) : joules ≤ potential c W (centered c (v 0)) := by
  have hcont : Continuous (potential c W) := by unfold potential Matrix.mulVec dotProduct; fun_prop
  have hpot := hcont.continuousAt.tendsto.comp (g.centered_decay conn hc hr ode)
  rw [show potential c W (0 : N → ℝ) = 0 by simp [potential]] at hpot
  have hup := (tendsto_const_nhds (x := potential c W (centered c (v 0)))).sub hpot
  rw [sub_zero] at hup
  apply le_of_tendsto_of_tendsto reading hup
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact g.upper_integral hc upper ode ht

end Contacts

/-! ## Rate-independent quadratic attribution

These algebraic statements test a common storage form at a unit baseline and at each single-edge
rate increase. The actual drop and response directions must share the supplied reciprocity pairing.
-/
namespace RateInvariant

variable {Edge State : Type*} [Fintype Edge] [DecidableEq Edge]
    [AddCommGroup State] [Module ℝ State]

/-- The left side minus the right side of the quadratic dissipation
identity, with the factor of two coming from differentiating the form. -/
def residual (drop : Edge → State →ₗ[ℝ] ℝ) (direction : Edge → State)
    (weight : Edge → ℝ) (form : State →ₗ[ℝ] State →ₗ[ℝ] ℝ)
    (rate : Edge → ℝ) (x : State) : ℝ :=
  ∑ i, rate i * (drop i x * (2 * form (direction i) x - weight i * drop i x))

theorem edge_residual_zero
    {drop : Edge → State →ₗ[ℝ] ℝ} {direction : Edge → State}
    {weight : Edge → ℝ} {form : State →ₗ[ℝ] State →ₗ[ℝ] ℝ}
    (base : ∀ x, residual drop direction weight form (fun _ => 1) x = 0)
    (bump : ∀ i x, residual drop direction weight form
      (fun j => 1 + if j = i then 1 else 0) x = 0)
    (i : Edge) (x : State) :
    drop i x * (2 * form (direction i) x - weight i * drop i x) = 0 := by
  let term : Edge → ℝ := fun j =>
    drop j x * (2 * form (direction j) x - weight j * drop j x)
  have sum_zero : (∑ j, term j) = 0 := by
    simpa only [residual, one_mul, term] using base x
  have increased_sum_zero : (∑ j, (1 + if j = i then 1 else 0) * term j) = 0 :=
    bump i x
  have single_term : (∑ j, if j = i then term j else 0) = term i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ different
      simp [different]
    · simp
  simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib, single_term,
    sum_zero, zero_add] at increased_sum_zero
  exact increased_sum_zero

theorem dissipation_along_each_direction
    {drop : Edge → State →ₗ[ℝ] ℝ} {direction : Edge → State}
    {weight : Edge → ℝ} {form : State →ₗ[ℝ] State →ₗ[ℝ] ℝ}
    (base : ∀ x, residual drop direction weight form (fun _ => 1) x = 0)
    (bump : ∀ i x, residual drop direction weight form
      (fun j => 1 + if j = i then 1 else 0) x = 0)
    (i : Edge) (nondegenerate : drop i (direction i) ≠ 0) (x : State) :
    2 * form (direction i) x = weight i * drop i x := by
  have factored (y : State) := edge_residual_zero base bump i y
  apply sub_eq_zero.mp
  by_cases hx : drop i x = 0
  · have hd := (mul_eq_zero.mp (factored (direction i))).resolve_left nondegenerate
    have hxd : drop i (x + direction i) ≠ 0 := by
      simpa only [map_add, hx, zero_add] using nondegenerate
    have hsum := (mul_eq_zero.mp (factored (x + direction i))).resolve_left hxd
    simp only [map_add] at hsum
    linear_combination hsum - hd
  · exact (mul_eq_zero.mp (factored x)).resolve_left hx

/-- Rate-invariant weighted heat forces one weight on each component of the
nonzero incidence overlap relation. Reciprocity and symmetry suffice. -/
theorem equal_weights_along_overlaps
    {drop : Edge → State →ₗ[ℝ] ℝ} {direction : Edge → State}
    {weight : Edge → ℝ} {form : State →ₗ[ℝ] State →ₗ[ℝ] ℝ}
    (base : ∀ x, residual drop direction weight form (fun _ => 1) x = 0)
    (bump : ∀ i x, residual drop direction weight form
      (fun j => 1 + if j = i then 1 else 0) x = 0)
    (nondegenerate : ∀ i, drop i (direction i) ≠ 0)
    (reciprocity : ∀ i j, drop i (direction j) = drop j (direction i))
    (symmetry : ∀ x y, form x y = form y x)
    {i j : Edge}
    (path : Relation.ReflTransGen (fun l r => drop l (direction r) ≠ 0) i j) :
    weight i = weight j := by
  have equal_of_overlap (l r : Edge) (overlap : drop l (direction r) ≠ 0) :
      weight l = weight r := by
    have hl := dissipation_along_each_direction base bump l (nondegenerate l) (direction r)
    have hr := dissipation_along_each_direction base bump r (nondegenerate r) (direction l)
    rw [← symmetry (direction l) (direction r), ← reciprocity l r] at hr
    exact mul_right_cancel₀ overlap (hl.symm.trans hr)
  induction path with
  | refl => rfl
  | @tail l r _ overlap ih => exact ih.trans (equal_of_overlap l r overlap)

omit [DecidableEq Edge] in
theorem residual_zero_of_edgewise_identity
    {drop : Edge → State →ₗ[ℝ] ℝ} {direction : Edge → State}
    {weight : Edge → ℝ} {form : State →ₗ[ℝ] State →ₗ[ℝ] ℝ}
    (edge_identity : ∀ i x, 2 * form (direction i) x = weight i * drop i x)
    (rate : Edge → ℝ) (x : State) :
    residual drop direction weight form rate x = 0 := by
  simp [residual, edge_identity]

omit [DecidableEq Edge] in
theorem constant_weight_gives_dissipation
    {drop : Edge → State →ₗ[ℝ] ℝ} {direction : Edge → State}
    (mass : State →ₗ[ℝ] State →ₗ[ℝ] ℝ)
    (duality : ∀ i x, mass (direction i) x = drop i x)
    (weight : ℝ) (rate : Edge → ℝ) (x : State) :
    residual drop direction (fun _ => weight) ((weight / 2) • mass) rate x = 0 := by
  apply residual_zero_of_edgewise_identity
  intro i y
  simp only [LinearMap.smul_apply, smul_eq_mul, duality]
  ring

end RateInvariant

end Max.ContactHeatRC
