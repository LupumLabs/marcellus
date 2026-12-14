import Max.Contact.ContactHeatRC
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Heat at a three-capacitor contact closure

For conductances `a,b` on the path, `x,y` are the voltage drops from node 1 to 2
and 2 to 3. Their ODE is the source-free Kirchhoff system for unit capacitors.
The limit below is an improper integral of instantaneous power in fast time.
A staggered closure has a different input trajectory, even when both event times
coincide in the limit of the slow clock.
-/

namespace Max.ContactHeatPath
open Filter Topology

/-- Future loss of the left contact of the path, in joules. -/
noncomputable def leftQ (a b x y : ℝ) : ℝ :=
  x^2 / 4 + b / (12*(a+b)) * (x^2 + 4*x*y + y^2)

noncomputable def energy (x y : ℝ) : ℝ := (x^2+x*y+y^2)/3

theorem split (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    leftQ a b x y + leftQ b a y x = energy x y := by
  have h₁ : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  have h₂ : b+a ≠ 0 := ne_of_gt (add_pos hb ha)
  unfold leftQ energy
  field_simp
  ring

/-- Local dissipation identity along any differentiable physical voltage-difference trajectory. -/
theorem rate (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-2*a*x t+b*y t) t)
    (hy : HasDerivAt y (a*x t-2*b*y t) t) :
    HasDerivAt (fun s => leftQ a b (x s) (y s)) (-a*x t^2) t := by
  have h₁ : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hxy := ((((hx.pow 2).add (((hx.const_mul 4).mul hy))).add (hy.pow 2)).const_mul
       (b / (12*(a+b))))
  have h := ((hx.pow 2).div_const 4).add hxy
  convert h using 1 <;> first | rfl | (field_simp; ring)

theorem finiteInterval (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (-2*a*x t+b*y t) t)
    (hy : ∀ t, HasDerivAt y (a*x t-2*b*y t) t) (s t : ℝ) :
    ∫ u in s..t, a*(x u)^2 = leftQ a b (x s) (y s) - leftQ a b (x t) (y t) := by
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun u => (hx u).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => leftQ a b (x u) (y u)) (f' := fun u => -(a*(x u)^2))
    (a := s) (b := t)
    (fun u _ => by simpa only [neg_mul] using rate a b ha hb x y u (hx u) (hy u))
    ((continuous_const.mul (hc.pow 2)).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem energyRate (a b : ℝ) (x y : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (-2*a*x t+b*y t) t)
    (hy : HasDerivAt y (a*x t-2*b*y t) t) :
    HasDerivAt (fun s => energy (x s) (y s)) (-(a*x t^2+b*y t^2)) t := by
  have h := ((((hx.pow 2).add (hx.mul hy)).add (hy.pow 2))).div_const 3
  convert h using 1 <;> first | rfl | ring

private theorem left_unit_gaps (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    leftQ a b 1 1 = 1/4 + b/(2*(a+b)) := by
  have h₁ : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  unfold leftQ
  field_simp
  ring

/-- Strict heat bounds for the initial differences (1,1) and both contacts conducting. -/
theorem bounds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1/4 < leftQ a b 1 1 ∧ leftQ a b 1 1 < 3/4 := by
  rw [left_unit_gaps a b ha hb]
  have hk : (0:ℝ) < 2*(a+b) := by linarith
  have hlo := div_pos hb hk
  have hhi : b/(2*(a+b)) < 1/2 := (div_lt_iff₀ hk).2 (by linarith)
  constructor <;> linarith

/-- Every interior heat value is attained with positive, constant contact rates. -/
theorem covers (s : ℝ) (lo : 1/4 < s) (hi : s < 3/4) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ leftQ a b 1 1 = s := by
  have ha : 0 < 3-4*s := by linarith
  have hb : 0 < 4*s-1 := by linarith
  refine ⟨3-4*s,4*s-1,ha,hb,?_⟩
  rw [left_unit_gaps _ _ ha hb]
  have h : 3-4*s+(4*s-1) = 2 := by ring
  rw [h]
  ring

theorem twins : leftQ 3 1 1 1 = 3/8 ∧ leftQ 1 3 1 1 = 5/8 := by
  norm_num [leftQ]

/-- Staged fast closure with both final rates equal; the first gap has fallen from 1 to 1/2. -/
theorem staggered : (3/16:ℝ) + leftQ 1 1 (1/2) (5/4) = 55/128 ∧
    leftQ 1 1 1 1 = 1/2 := by norm_num [leftQ]

theorem staggeredCurve (h : ℝ) :
    (1-h^2)/4 + leftQ 1 1 h ((3-h)/2) = (11+6*h-h^2)/32 := by
  unfold leftQ
  ring

theorem convexForm (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    leftQ a b x y = (1-b/(a+b))*(x^2/4) + (b/(a+b))*((2*x+y)^2/12) := by
  have h₁ : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  unfold leftQ
  field_simp
  ring

/-- The normalized relative rate is necessary and sufficient for attribution on every initial field. -/
theorem minimal (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    (∀ x y, leftQ a b x y = leftQ c d x y) ↔ b/(a+b)=d/(c+d) := by
  constructor
  · intro h
    have hh := h 1 1
    rw [convexForm _ _ _ _ ha hb,convexForm _ _ _ _ hc hd] at hh
    linarith
  · intro h x y
    rw [convexForm _ _ _ _ ha hb,convexForm _ _ _ _ hc hd,h]

/-- Bounds the decay rate by twice any common lower conductance. -/
theorem decay (a b m x y : ℝ) (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ b) :
    2*m*energy x y ≤ a*x^2+b*y^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg y)
  have h₃ := mul_nonneg hm (sq_nonneg (x-y))
  unfold energy
  nlinarith

theorem energyBound (a b m : ℝ) (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ b)
    (x y : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (-2*a*x t+b*y t) t)
    (hy : ∀ t, HasDerivAt y (a*x t-2*b*y t) t) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (2*m*t)*energy (x t) (y t) ≤ energy (x 0) (y 0) := by
  have hw (s : ℝ) : HasDerivAt (fun u => Real.exp (2*m*u)*energy (x u) (y u))
      (Real.exp (2*m*s)*(2*m*energy (x s) (y s)-(a*(x s)^2+b*(y s)^2))) s := by
    have h₁ := ((hasDerivAt_id s).const_mul (2*m)).exp
    simp only [id_eq] at h₁
    have h₂ := energyRate a b x y s (hx s) (hy s)
    convert h₁.mul h₂ using 1 <;> first | rfl | ring
  have hanti := antitone_of_hasDerivAt_nonpos hw
    (fun s => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (decay a b m (x s) (y s) hm ha hb)))
  simpa using hanti ht

theorem leftNonneg (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ leftQ a b x y := by
  rw [convexForm _ _ _ _ ha hb]
  have h₀ : 0 ≤ b / (a+b) := (div_pos hb (add_pos ha hb)).le
  have h₁ : 0 ≤ 1-b/(a+b) := sub_nonneg.mpr ((div_le_iff₀ (add_pos ha hb)).2 (by linarith))
  positivity

/-- The exact integral of the actual left-contact power in the infinite fast-time limit. -/
theorem heatLimit (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (-2*a*x t+b*y t) t)
    (hy : ∀ t, HasDerivAt y (a*x t-2*b*y t) t) :
    Tendsto (fun t : ℝ => ∫ u in 0..t, a*(x u)^2) atTop (𝓝 (leftQ a b (x 0) (y 0))) := by
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  have he : Tendsto (fun t : ℝ => Real.exp (-(2*m*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (show 0 < 2*m by linarith)).mpr tendsto_id)
  have hcap : Tendsto (fun t : ℝ => energy (x 0) (y 0) / Real.exp (2*m*t)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_zero] using
      ((tendsto_const_nhds (x := energy (x 0) (y 0))).mul he)
  have hq : Tendsto (fun t : ℝ => leftQ a b (x t) (y t)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun t => leftNonneg a b (x t) (y t) ha hb)) _ hcap
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply (le_div_iff₀ (Real.exp_pos _)).2
    rw [mul_comm]
    apply le_trans _ (energyBound a b m hm.le (min_le_left _ _) (min_le_right _ _) x y hx hy t ht)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [split a b (x t) (y t) ha hb, leftNonneg b a (y t) (x t) hb ha]
  simpa only [finiteInterval a b ha hb x y hx hy,sub_zero] using
    ((tendsto_const_nhds (x := leftQ a b (x 0) (y 0))).sub hq)

/-- Derivatives of the extreme node voltages reconstructed about their conserved mean. -/
theorem nodeRates (a b x y : ℝ) :
    (2*(-2*a*x+b*y)+(a*x-2*b*y))/3 = -a*x ∧
    -((-2*a*x+b*y)+2*(a*x-2*b*y))/3 = b*y := by
  constructor <;> ring

/-- Voltage across contact 12 while it alone is closed, in units of its RC time. -/
noncomputable def firstGap (t : ℝ) : ℝ := Real.exp (-2*t)

private theorem firstGap_rate (t : ℝ) :
    HasDerivAt firstGap (-2*firstGap t) t := by
  have h := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  change HasDerivAt (fun u : ℝ => Real.exp (-2*u)) (-2*Real.exp (-2*t)) t
  simpa [mul_comm] using h

/-- During the one-contact stage these are the actual voltages and rates of change on the two connected capacitors. -/
theorem first_phase_law (t : ℝ) :
    HasDerivAt (fun s => (1+firstGap s)/2) (-firstGap t) t ∧
    HasDerivAt (fun s => (1-firstGap s)/2) (firstGap t) t := by
  constructor
  · convert ((firstGap_rate t).const_add 1).div_const 2 using 1 <;> first | rfl | ring
  · convert ((firstGap_rate t).const_sub 1).div_const 2 using 1 <;> first | rfl | ring

theorem first_phase_heat (t : ℝ) :
    ∫ s in 0..t, (firstGap s)^2 = (1-(firstGap t)^2)/4 := by
  have hd (s : ℝ) : HasDerivAt (fun u => (1-(firstGap u)^2)/4) ((firstGap s)^2) s := by
    convert (((firstGap_rate s).pow 2).const_sub 1).div_const 4 using 1 <;> first | rfl | ring
  have hc : Continuous firstGap := continuous_iff_continuousAt.mpr fun s => (firstGap_rate s).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) ((hc.pow 2).intervalIntegrable _ _)
  simpa [firstGap] using he

/-- After a relative delay, the named heat includes both stages of the actual trajectory. -/
theorem staggered_heat_limit (delay : ℝ) (x y : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (-2*x t+y t) t) (hy : ∀ t, HasDerivAt y (x t-2*y t) t)
    (startX : x 0 = firstGap delay) (startY : y 0 = (3-firstGap delay)/2) :
    Tendsto (fun t : ℝ => (∫ s in 0..delay, (firstGap s)^2) + ∫ s in 0..t, (x s)^2)
      atTop (𝓝 ((11+6*firstGap delay-(firstGap delay)^2)/32)) := by
  have h := heatLimit 1 1 (by norm_num) (by norm_num) x y (by simpa using hx) (by simpa using hy)
  have total := (tendsto_const_nhds (x := (∫ s in 0..delay, (firstGap s)^2))).add h
  rw [first_phase_heat, startX, startY, staggeredCurve] at total
  rw [first_phase_heat]
  simpa using total

theorem logarithmic_delay : firstGap (Real.log 2/2) = 1/2 := by
  unfold firstGap
  rw [show -2*(Real.log 2/2) = -(Real.log 2) by ring, Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-- Heat on contact 12 in a triangle of unit capacitors. The initial
voltages are (1, 1, -2) and the conductances on contacts 12, 23, 13
are a, 1, 2. The formula uses joules. -/
noncomputable def triangleContactHeat (a : ℝ) : ℝ :=
  3 * a / (4 * (3 * a + 2) * (a + 3))

/-- In voltage coordinates (u + v, -u + v, -2v), these three equalities
come from integrating the derivatives of u², uv and v² during relaxation. -/
theorem triangle_heat_of_moments (a u2 uv v2 : ℝ) (rate : 0 < a)
    (first : (4 * a + 3) * u2 + 3 * uv = 0)
    (mixed : u2 + (4 * a + 12) * uv + 3 * v2 = 0)
    (second : uv + 9 * v2 = 1) :
    4 * a * u2 = triangleContactHeat a := by
  have factor1 : 0 < 3 * a + 2 := by linarith
  have factor2 : 0 < a + 3 := by linarith
  have denominator : 4 * (3 * a + 2) * (a + 3) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) factor1) factor2).ne'
  have eliminated : 16 * (3 * a + 2) * (a + 3) * u2 = 3 := by
    linear_combination (12 * a + 35) * first - 9 * mixed + 3 * second
  unfold triangleContactHeat
  apply (eq_div_iff denominator).2
  linear_combination a * eliminated

theorem triangle_endpoint_sampling_fails :
    triangleContactHeat (1 / 2) = 3 / 98 ∧
    triangleContactHeat 4 = 3 / 98 ∧
    triangleContactHeat 1 = 3 / 80 ∧ (3 : ℝ) / 98 < 3 / 80 := by
  norm_num [triangleContactHeat]

section TriangleCircuit

open Matrix Max.ContactHeatRC

private def triangle : Contacts (Fin 3) (Fin 3) where
  tail := ![0,1,0]
  head := ![1,2,2]

private noncomputable def rates (a : ℝ) : Fin 3 → ℝ := ![a,1,2]

private noncomputable def lap (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a+2,-a,-2; -a,a+1,-1; -2,-1,3]

private noncomputable def witness (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (triangleContactHeat a/9) • !![9*a+22,-9*a-26,4; -9*a-26,9*a+31,-5; 4,-5,1]

private theorem connected : triangle.Connected := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact .refl | (apply Relation.ReflTransGen.single
                           first | exact ⟨0, Or.inl ⟨rfl,rfl⟩⟩ | exact ⟨0, Or.inr ⟨rfl,rfl⟩⟩
                                 | exact ⟨1, Or.inl ⟨rfl,rfl⟩⟩ | exact ⟨1, Or.inr ⟨rfl,rfl⟩⟩
                                 | exact ⟨2, Or.inl ⟨rfl,rfl⟩⟩ | exact ⟨2, Or.inr ⟨rfl,rfl⟩⟩)

private theorem lap_eq (a : ℝ) : triangle.laplacian (rates a) = lap a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [Contacts.laplacian_entries, Contacts.incidence, lap, rates,
      triangle, Fin.sum_univ_three, Matrix.cons_val_two]
  ring

private theorem triangle_form (a : ℝ) (ha : 0 < a) :
    ExactForm (triangle.laplacian (rates a)) (fun _ => 1) (witness a)
      (rates a 0) (triangle.incidence 0) := by
  have h₁ : 3*a+2 ≠ 0 := by linarith
  have h₂ : a+3 ≠ 0 := by linarith
  have hs : (witness a)ᵀ = witness a := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply exactForm_of_lower_rows (triangle.laplacian_transpose _) hs
  rw [lap_eq]
  intro i j _
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [dotProduct, Fin.sum_univ_three, witness, lap,
      triangleContactHeat, rates, Contacts.incidence, Matrix.cons_val_two] <;>
    field_simp <;> ring

/-- The triangle endpoint counterexample concerns integrated power along the concrete RC system. -/
theorem triangle_marked_heat (a : ℝ) (ha : 0 < a) (v : ℝ → Fin 3 → ℝ)
    (initial : v 0 = ![1,1,-2])
    (ode : Follows (fun _ => 1) (!![a+2,-a,-2; -a,a+1,-1; -2,-1,3]) v) :
    Tendsto (fun t : ℝ => ∫ s in 0..t, a*(v s 0-v s 1)^2) atTop (𝓝 (triangleContactHeat a)) := by
  have hg : Follows (fun _ => 1) (triangle.laplacian (rates a)) v := by rw [lap_eq]; exact ode
  have hr (e : Fin 3) : 0 < rates a e := by fin_cases e <;> norm_num [rates, ha]
  have h := triangle.marked_heat_limit connected (c := fun _ => 1) (fun _ => by norm_num)
    hr 0 (triangle_form a ha) hg
  rw [initial] at h
  have hc : centered (fun _ => 1) (![1,1,-2] : Fin 3 → ℝ) = ![1,1,-2] := by
    funext i
    fin_cases i <;> norm_num [centered, mean, Fin.sum_univ_three, Matrix.cons_val_two]
  have eval : potential (fun _ => 1) (witness a) (centered (fun _ => 1) ![1,1,-2]) =
      triangleContactHeat a := by
    rw [hc]
    change ((diagonal (fun _ : Fin 3 => (1:ℝ)) *ᵥ ![1,1,-2]) ⬝ᵥ _) = _
    simp (config := { decide := true }) [witness, Matrix.mulVec, dotProduct, Matrix.diagonal,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [eval] at h
  exact h

end TriangleCircuit

end Max.ContactHeatPath
