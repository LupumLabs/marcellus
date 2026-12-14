import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The weighted two-fluid–Maxwell reference and observed wave clusters

Time is in inverse positive ion gyrofrequencies, length in ion inertial lengths.
A spatial Fourier derivative is `i k`, and the time generator precedes multiplication
by `i` to obtain signed frequency. All densities, species velocities, magnetic
components and electric components are retained.
-/

namespace Mhd.TwoFluidWaveValidity

noncomputable section
open scoped BigOperators ComplexConjugate
open Complex (I)

abbrev Axis := Fin 3
abbrev Vector := Axis → ℂ
abbrev RealVector := Axis → ℝ
abbrev State := (ℂ × ℂ) × (Vector × Vector) × (Vector × Vector)
abbrev Coordinate := Fin 2 ⊕ (Fin 4 × Axis)

theorem coordinate_count : Fintype.card Coordinate = 14 := by decide

def state (ni ne : ℂ) (ui ue b E : Vector) : State := ((ni,ne),(ui,ue),(b,E))

abbrev ni (x : State) := x.1.1
abbrev ne (x : State) := x.1.2
abbrev ui (x : State) := x.2.1.1
abbrev ue (x : State) := x.2.1.2
abbrev magnetic (x : State) := x.2.2.1
abbrev electric (x : State) := x.2.2.2

/-- Positive normalized pressure slopes, electron/ion mass ratio, and Alfvén/light-speed ratio. -/
structure Parameters where
  ai : ℝ
  ae : ℝ
  massRatio : ℝ
  alpha : ℝ
  ai_pos : 0 < ai
  ae_pos : 0 < ae
  mass_pos : 0 < massRatio
  alpha_pos : 0 < alpha

def component (x : State) : Coordinate → ℂ
  | .inl d => ![ni x, ne x] d
  | .inr (v,i) => ![ui x, ue x, magnetic x, electric x] v i

def weight (p : Parameters) : Coordinate → ℝ
  | .inl d => ![p.ai, p.ae] d
  | .inr (v,_) => ![1, p.massRatio, 1, p.alpha ^ 2] v

theorem weight_pos (p : Parameters) (a : Coordinate) : 0 < weight p a := by
  rcases a with d | ⟨v,i⟩
  · fin_cases d
    · exact p.ai_pos
    · exact p.ae_pos
  · fin_cases v
    · exact zero_lt_one
    · exact p.mass_pos
    · exact zero_lt_one
    · exact sq_pos_of_pos p.alpha_pos

def dot (k : RealVector) (u : Vector) : ℂ := ∑ i, (k i : ℂ) * u i

def gradient (k : RealVector) (n : ℂ) : Vector := fun i ↦ (k i : ℂ) * n

def cross (k : RealVector) (u : Vector) : Vector :=
  ![(k 1 : ℂ) * u 2 - k 2 * u 1, (k 2 : ℂ) * u 0 - k 0 * u 2,
    (k 0 : ℂ) * u 1 - k 1 * u 0]

/-- The full time derivatives in raw physical coordinates. -/
def generator (p : Parameters) (k g : RealVector) (x : State) : State :=
  state (-I * dot k (ui x)) (-I * dot k (ue x))
    (electric x - cross g (ui x) - I • gradient k (p.ai * ni x))
    ((p.massRatio : ℂ)⁻¹ • (-electric x + cross g (ue x) - I • gradient k (p.ae * ne x)))
    ((-I) • cross k (electric x))
    (((p.alpha : ℂ) ^ 2)⁻¹ • (I • cross k (magnetic x) - ui x + ue x))

/-- Magnetic divergence and the signed electric Gauss residual. -/
def constraints (p : Parameters) (k : RealVector) (x : State) : ℂ × ℂ :=
  (dot k (magnetic x), I * (p.alpha : ℂ) ^ 2 * dot k (electric x) - ni x + ne x)

private theorem dot_add (k : RealVector) (u v : Vector) : dot k (u + v) = dot k u + dot k v := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_sub (k : RealVector) (u v : Vector) : dot k (u - v) = dot k u - dot k v := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private theorem dot_smul (k : RealVector) (r : ℂ) (u : Vector) : dot k (r • u) = r * dot k u := by
  simp [dot, Finset.mul_sum, mul_left_comm]

private theorem dot_cross_self (k : RealVector) (v : Vector) : dot k (cross k v) = 0 := by
  simp [dot, cross, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- The generator has zero rate for both constraints on every state, including
states whose initial constraint residual is nonzero. -/
theorem constraints_generator (p : Parameters) (k g : RealVector) (x : State) :
    constraints p k (generator p k g x) = 0 := by
  have hα := Complex.ofReal_ne_zero.mpr p.alpha_pos.ne'
  simp only [constraints, generator, state, ni, ne, ui, ue, magnetic, electric, dot_smul,
    dot_add, dot_sub, dot_cross_self, mul_zero, zero_sub]
  apply Prod.ext
  · rfl
  · change _ = (0 : ℂ)
    field_simp
    ring

def constraintMap (p : Parameters) (k : RealVector) : State →ₗ[ℂ] ℂ × ℂ where
  toFun := constraints p k
  map_add' x y := by
    change (dot k (magnetic x + magnetic y), I * (p.alpha : ℂ)^2 * dot k (electric x + electric y) -
      (ni x + ni y) + (ne x + ne y)) = _
    rw [dot_add, dot_add]
    apply Prod.ext
    · rfl
    · change _ = (_ - _ + _) + (_ - _ + _)
      ring
  map_smul' r x := by
    change (dot k (r • magnetic x), I * (p.alpha : ℂ)^2 * dot k (r • electric x) - r * ni x +
      r * ne x) = _
    rw [dot_smul, dot_smul]
    apply Prod.ext
    · rfl
    · change _ = r * (_ - _ + _)
      ring

/-- A nonzero signed frequency cannot carry an ambient divergence residual. -/
theorem eigenmode_constraints (p : Parameters) (k g : RealVector) {z : State} {s : ℂ}
    (hs : s ≠ 0) (eigen : generator p k g z = s • z) : constraints p k z = 0 := by
  have h : constraintMap p k (generator p k g z) = 0 := constraints_generator p k g z
  rw [eigen, map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left hs

private def herm (u v : Vector) : ℂ := ∑ i, conj (u i) * v i

/-- The weighted sesquilinear form, conjugate-linear in its first argument. -/
def weightedPair (p : Parameters) (x y : State) : ℂ :=
  (p.ai : ℂ) * conj (ni x) * ni y + (p.ae : ℂ) * conj (ne x) * ne y +
    herm (ui x) (ui y) + (p.massRatio : ℂ) * herm (ue x) (ue y) +
    herm (magnetic x) (magnetic y) + (p.alpha : ℂ)^2 * herm (electric x) (electric y)

theorem weightedPair_coordinates (p : Parameters) (x y : State) :
    weightedPair p x y = ∑ a, (weight p a : ℂ) * conj (component x a) * component y a := by
  simp [weightedPair, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    weight, component, Matrix.cons_val, herm, Finset.mul_sum, mul_assoc]
  abel

def energySq (p : Parameters) (x : State) : ℝ := ∑ a, weight p a * Complex.normSq (component x a)

theorem pair_self (p : Parameters) (x : State) : weightedPair p x x = (energySq p x : ℂ) := by
  simp only [weightedPair_coordinates, energySq, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, mul_assoc]

theorem energySq_nonneg (p : Parameters) (x : State) : 0 ≤ energySq p x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (weight_pos p i).le (Complex.normSq_nonneg _)

theorem energySq_zero_iff (p : Parameters) (x : State) : energySq p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have row (i : Coordinate) : component x i = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (weight_pos p j).le (Complex.normSq_nonneg (component x j))).mp h i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (weight_pos p i).ne')
    exact Prod.ext (Prod.ext (row (.inl 0)) (row (.inl 1)))
      (Prod.ext (Prod.ext (funext fun i ↦ row (.inr (0,i))) (funext fun i ↦ row (.inr (1,i))))
        (Prod.ext (funext fun i ↦ row (.inr (2,i))) (funext fun i ↦ row (.inr (3,i)))))
  · rintro rfl
    have h (i : Coordinate) : component (0 : State) i = 0 := by
      rcases i with d | ⟨v,i⟩
      · fin_cases d <;> rfl
      · fin_cases v <;> rfl
    simp [energySq, h]

private theorem herm_add_left (u v w : Vector) : herm (u+v) w = herm u w + herm v w := by
  simp [herm, add_mul, Finset.sum_add_distrib]

private theorem herm_sub_left (u v w : Vector) : herm (u-v) w = herm u w - herm v w := by
  simp [herm, sub_mul, Finset.sum_sub_distrib]

private theorem herm_neg_left (u v : Vector) : herm (-u) v = -herm u v := by simp [herm]

private theorem herm_smul_left (a : ℂ) (u v : Vector) : herm (a • u) v = conj a * herm u v := by
  simp [herm, Finset.mul_sum, mul_assoc]

private theorem herm_add_right (u v w : Vector) : herm u (v+w) = herm u v + herm u w := by
  simp [herm, mul_add, Finset.sum_add_distrib]

private theorem herm_sub_right (u v w : Vector) : herm u (v-w) = herm u v - herm u w := by
  simp [herm, mul_sub, Finset.sum_sub_distrib]

private theorem herm_neg_right (u v : Vector) : herm u (-v) = -herm u v := by simp [herm]

private theorem herm_smul_right (a : ℂ) (u v : Vector) : herm u (a • v) = a * herm u v := by
  simp [herm, Finset.mul_sum, mul_left_comm]

private theorem herm_gradient_left (k : RealVector) (n : ℂ) (u : Vector) :
    herm (gradient k n) u = conj n * dot k u := by
  simp [herm, gradient, dot, Finset.mul_sum, mul_left_comm, mul_assoc]

private theorem herm_gradient_right (k : RealVector) (n : ℂ) (u : Vector) :
    herm u (gradient k n) = conj (dot k u) * n := by
  simp [herm, gradient, dot, Finset.sum_mul, mul_left_comm, mul_assoc]

private theorem herm_cross (g : RealVector) (u v : Vector) :
    herm (cross g u) v = -herm u (cross g v) := by
  simp [herm, cross, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- Full weighted skew-adjointness, including the displacement current,
both species' pressure work and the two oppositely signed gyromotions. -/
theorem generator_skew (p : Parameters) (k g : RealVector) (x y : State) :
    weightedPair p (generator p k g x) y + weightedPair p x (generator p k g y) = 0 := by
  have hα := Complex.ofReal_ne_zero.mpr p.alpha_pos.ne'
  have hr := Complex.ofReal_ne_zero.mpr p.mass_pos.ne'
  simp only [weightedPair, generator, state, ni, ne, ui, ue, magnetic, electric,
    herm_smul_left, herm_smul_right, herm_add_left, herm_sub_left, herm_neg_left,
    herm_add_right, herm_sub_right, herm_neg_right, herm_gradient_left, herm_gradient_right, herm_cross,
    map_inv₀, map_pow, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  field_simp
  ring

private def readCoord (i : Coordinate) : State →ₗ[ℂ] ℂ where
  toFun x := component x i
  map_add' x y := by
    rcases i with d | ⟨v,i⟩
    · fin_cases d <;> rfl
    · fin_cases v <;> rfl
  map_smul' r x := by
    rcases i with d | ⟨v,i⟩
    · fin_cases d <;> rfl
    · fin_cases v <;> rfl

private theorem component_smul (a : ℂ) (x : State) (i : Coordinate) :
    component (a • x) i = a * component x i := map_smul (readCoord i) a x

private theorem pair_smul_left (p : Parameters) (a : ℂ) (x y : State) :
    weightedPair p (a • x) y = conj a * weightedPair p x y := by
  simp only [weightedPair_coordinates, component_smul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem pair_smul_right (p : Parameters) (a : ℂ) (x y : State) :
    weightedPair p x (a • y) = a * weightedPair p x y := by
  simp only [weightedPair_coordinates, component_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem pair_add_right (p : Parameters) (w x y : State) :
    weightedPair p w (x+y) = weightedPair p w x + weightedPair p w y := by
  have ha (i : Coordinate) : component (x+y) i = component x i + component y i := map_add (readCoord i) x y
  simp only [weightedPair_coordinates, ha, mul_add, Finset.sum_add_distrib]

private theorem pair_separates (p : Parameters) {x y : State}
    (h : ∀ w, weightedPair p w x = weightedPair p w y) : x = y := by
  have ha := pair_add_right p (x-y) (x-y) y
  rw [sub_add_cancel] at ha
  have hz : weightedPair p (x-y) (x-y) = 0 := by linear_combination h (x-y) - ha
  rw [pair_self, Complex.ofReal_eq_zero] at hz
  exact sub_eq_zero.mp ((energySq_zero_iff p _).mp hz)

/-- The linear operator on all fourteen raw coordinates. -/
def generatorLinear (p : Parameters) (k g : RealVector) : State →ₗ[ℂ] State where
  toFun := generator p k g
  map_add' x y := by
    apply pair_separates p
    intro w
    rw [pair_add_right]
    have ha := generator_skew p k g w (x+y)
    rw [pair_add_right] at ha
    linear_combination ha - generator_skew p k g w x - generator_skew p k g w y
  map_smul' a x := by
    apply pair_separates p
    intro w
    change _ = weightedPair p w (a • _)
    rw [pair_smul_right]
    have ha := generator_skew p k g w (a • x)
    rw [pair_smul_right] at ha
    linear_combination ha - a * generator_skew p k g w x

/-- The same physical generator restricted to the Gauss and divergence kernel. -/
def physicalGenerator (p : Parameters) (k g : RealVector) :
    (constraintMap p k).ker →ₗ[ℂ] (constraintMap p k).ker :=
  (generatorLinear p k g).restrict fun x _ ↦ constraints_generator p k g x


/-- For the signed Fourier time convention the frequency operator is `i L`.
It is self-adjoint in the positive physical metric. -/
theorem frequency_selfAdjoint (p : Parameters) (k g : RealVector) (x y : State) :
    weightedPair p (I • generator p k g x) y = weightedPair p x (I • generator p k g y) := by
  rw [pair_smul_left, pair_smul_right, Complex.conj_I]
  linear_combination -I * generator_skew p k g x y

/-- Every eigenfrequency of the full positive-energy model is real. -/
theorem eigenfrequency_real (p : Parameters) (k g : RealVector) {x : State} (hx : x ≠ 0)
    {ω : ℂ} (eigen : I • generator p k g x = ω • x) : ω.im = 0 := by
  have h := frequency_selfAdjoint p k g x x
  rw [eigen, pair_smul_left, pair_smul_right, pair_self] at h
  have hn := Complex.ofReal_ne_zero.mpr (fun e ↦ hx ((energySq_zero_iff p x).mp e))
  have hr := mul_right_cancel₀ hn h
  have hi := congrArg Complex.im hr
  simp only [Complex.conj_im] at hi
  linarith

/-- Both physical constraints are independent at nonzero wavevector. -/
theorem constraint_surjective (p : Parameters) {k : RealVector} (hk : k ≠ 0) :
    Function.Surjective (constraintMap p k) := by
  obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! hn
    exact hk (funext hn)
  intro y
  let b : Vector := fun i ↦ if i = j then y.1 / (k j : ℂ) else 0
  refine ⟨state (-y.2) 0 0 0 b 0, ?_⟩
  have hb : dot k b = y.1 := by
    simp [dot, b, mul_ite]
    field_simp [Complex.ofReal_ne_zero.mpr hj]
  change (dot k b, I * (p.alpha : ℂ)^2 * dot k 0 - -y.2 + 0) = y
  rw [hb]
  simp [dot]

theorem physical_dimension (p : Parameters) {k : RealVector} (hk : k ≠ 0) :
    Module.finrank ℂ (constraintMap p k).ker = 12 := by
  have h := (constraintMap p k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraint_surjective p hk), finrank_top] at h
  norm_num [State, Vector, Module.finrank_prod, Module.finrank_pi] at h
  omega

def IsSolution (p : Parameters) (k g : RealVector) (x : ℝ → State) : Prop :=
  ∀ t, HasDerivAt x (generator p k g (x t)) t

/-- The Gauss and magnetic residuals keep their initial values along an exact run. -/
theorem solution_constraints (p : Parameters) (k g : RealVector) (x : ℝ → State)
    (hx : IsSolution p k g x) (s t : ℝ) : constraints p k (x t) = constraints p k (x s) := by
  let C := (constraintMap p k).toContinuousLinearMap.restrictScalars ℝ
  have hd (t : ℝ) : HasDerivAt (fun r ↦ constraints p k (x r)) 0 t := by
    have h : HasDerivAt (fun r ↦ constraints p k (x r)) (constraints p k (generator p k g (x t))) t :=
      C.hasFDerivAt.comp_hasDerivAt t (hx t)
    simpa only [constraints_generator] using h
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s

private theorem pair_hasDerivAt (p : Parameters) (x y : ℝ → State) {v w : State} {t : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s ↦ weightedPair p (x s) (y s))
      (weightedPair p v (y t) + weightedPair p (x t) w) t := by
  have each (i : Coordinate) :
      HasDerivAt (fun s ↦ (weight p i : ℂ) * conj (component (x s) i) * component (y s) i)
        ((weight p i : ℂ) * conj (component v i) * component (y t) i +
          (weight p i : ℂ) * conj (component (x t) i) * component w i) t := by
    let C := (readCoord i).toContinuousLinearMap.restrictScalars ℝ
    have h₁ : HasDerivAt (fun s ↦ component (x s) i) (component v i) t :=
      C.hasFDerivAt.comp_hasDerivAt t hx
    have h₂ : HasDerivAt (fun s ↦ component (y s) i) (component w i) t :=
      C.hasFDerivAt.comp_hasDerivAt t hy
    have hc : HasDerivAt (fun s ↦ conj (component (x s) i)) (conj (component v i)) t :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h₁
    exact (hc.const_mul (weight p i : ℂ)).mul h₂
  simpa only [weightedPair_coordinates, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ each i)

/-- The native quadratic energy is conserved for every differentiable physical-time solution. -/
theorem solution_energy (p : Parameters) (k g : RealVector) (x : ℝ → State)
    (hx : IsSolution p k g x) (s t : ℝ) : energySq p (x t) = energySq p (x s) := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ weightedPair p (x r) (x r)) 0 t := by
    simpa only [generator_skew] using pair_hasDerivAt p x x (hx t) (hx t)
  have eq := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s
  simpa only [pair_self, Complex.ofReal_inj] using eq


/-- A Fourier wavevector transverse to the axial guide. -/
def perpendicular (q : ℝ) : RealVector := ![q,0,0]
def axialGuide : RealVector := ![0,0,1]

private def perpDen (p : Parameters) (q : ℝ) : ℝ :=
  p.ai + p.ae + p.alpha^2 * q^2 * p.ai * p.ae

private theorem perpDen_pos (p : Parameters) (q : ℝ) : 0 < perpDen p q := by
  have hi := p.ai_pos
  have he := p.ae_pos
  unfold perpDen
  positivity

/-- A four-parameter family of stationary physical states for an axial guide
and a perpendicular wavevector. -/
def stationaryState (p : Parameters) (q : ℝ) (uY uZ bY bZ : ℂ) : State :=
  let nI := (-bZ - I * (p.alpha : ℂ)^2 * q * p.ae * uY) / (perpDen p q : ℂ)
  let nE := (-bZ - p.ai * nI) / p.ae
  state nI nE ![0,uY,uZ] ![0,uY + I * q * bZ,uZ - I * q * bY] ![0,bY,bZ]
    ![-uY + I * p.ai * q * nI,0,0]

private theorem state_ext {x y : State} (h : ∀ i, component x i = component y i) : x = y :=
  Prod.ext (Prod.ext (h (.inl 0)) (h (.inl 1)))
    (Prod.ext (Prod.ext (funext fun i ↦ h (.inr (0,i))) (funext fun i ↦ h (.inr (1,i))))
      (Prod.ext (funext fun i ↦ h (.inr (2,i))) (funext fun i ↦ h (.inr (3,i)))))

/-- All reconstructed coordinates satisfy the original time generator; no
frequency division is used at the stationary degeneracy. -/
theorem stationaryState_generator (p : Parameters) (q : ℝ) (uY uZ bY bZ : ℂ) :
    generator p (perpendicular q) axialGuide (stationaryState p q uY uZ bY bZ) = 0 := by
  have hae := Complex.ofReal_ne_zero.mpr p.ae_pos.ne'
  let nI := ni (stationaryState p q uY uZ bY bZ)
  let nE := ne (stationaryState p q uY uZ bY bZ)
  have pressure : (p.ae : ℂ) * nE = -bZ - p.ai * nI := by
    change (p.ae : ℂ) * ((-bZ - p.ai * nI) / p.ae) = _
    field_simp
  have form : stationaryState p q uY uZ bY bZ =
      state nI nE ![0,uY,uZ] ![0,uY + I * q * bZ,uZ - I * q * bY] ![0,bY,bZ]
        ![-uY + I * p.ai * q * nI,0,0] := rfl
  rw [form]
  apply state_ext
  rintro (d | ⟨v,i⟩)
  · fin_cases d <;> simp [component, generator, state, ni, ne, ui, ue, dot, perpendicular,
      Fin.sum_univ_three, Matrix.cons_val]
  · fin_cases v <;> fin_cases i <;>
      simp [component, generator, state, ni, ne, ui, ue, magnetic, electric, cross, gradient,
        perpendicular, axialGuide, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail, pressure,
        p.mass_pos.ne', p.alpha_pos.ne'] <;> ring

theorem stationaryState_constraints (p : Parameters) (q : ℝ) (uY uZ bY bZ : ℂ) :
    constraints p (perpendicular q) (stationaryState p q uY uZ bY bZ) = 0 := by
  have hD := Complex.ofReal_ne_zero.mpr (perpDen_pos p q).ne'
  have hae := Complex.ofReal_ne_zero.mpr p.ae_pos.ne'
  simp [constraints, stationaryState, state, ni, ne, magnetic, electric, dot, perpendicular,
    Fin.sum_univ_three, Matrix.cons_val]
  field_simp
  push_cast [perpDen]
  ring_nf
  rw [Complex.I_sq]
  have hI : I^3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hI]
  ring

/-- A nonphysical stationary magnetic-divergence degree of freedom in the
same nonzero-wavevector generator. Zero-frequency admission must test Gauss
and magnetic divergence independently. -/
theorem ambient_stationary_control (p : Parameters) :
    let x := state 0 0 0 0 ![1,0,0] 0
    generator p (perpendicular 1) axialGuide x = 0 ∧ constraints p (perpendicular 1) x = (1,0) := by
  intro x
  constructor
  · apply state_ext
    rintro (d | ⟨v,i⟩)
    · fin_cases d <;> simp [x, component, generator, state, ni, ne, ui, ue, dot]
    · fin_cases v <;> fin_cases i <;> simp [x, component, generator, state, ni, ne, ui, ue,
        magnetic, electric, cross, gradient, perpendicular, axialGuide, Matrix.cons_val,
        Matrix.vecHead, Matrix.vecTail]
  · simp [x, constraints, state, ni, ne, magnetic, electric, dot, perpendicular, Fin.sum_univ_three,
      Matrix.cons_val]

/-- Two stationary preparations with the same leading magnetic component.
Their difference has magnetic size |ε| and exactly unit observed ion velocity.
At ε=0 a magnetic-only observation has an exact blind direction. -/
theorem stationary_visibility_control (p : Parameters) (q ε : ℝ) :
    let x := stationaryState p q 0 0 1 0
    let y := stationaryState p q 0 1 1 ε
    magnetic x 1 = 1 ∧ magnetic y 1 = 1 ∧
      (∑ i, Complex.normSq ((magnetic y - magnetic x) i)) = ε^2 ∧
      (∑ i, Complex.normSq ((ui y - ui x) i)) = 1 ∧
      ((∀ s t : ℂ, magnetic (s • x + t • y) = 0 → s = 0 ∧ t = 0) ↔ ε ≠ 0) := by
  intro x y
  have hB (s t : ℂ) : magnetic (s • x + t • y) = ![0,s+t,t*(ε : ℂ)] := by
    funext i
    fin_cases i <;> simp [x, y, magnetic, stationaryState, state, Matrix.cons_val]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp [x, y, stationaryState, state, magnetic, Fin.sum_univ_three, Matrix.cons_val, pow_two]
  · simp [x, y, stationaryState, state, ui, Fin.sum_univ_three, Matrix.cons_val]
  · constructor
    · intro hin hzero
      have h := hin 1 (-1) (by rw [hB, hzero]; funext i; fin_cases i <;> norm_num [Matrix.cons_val])
      exact one_ne_zero h.1
    · intro hε s t heq
      rw [hB] at heq
      have hsum : s+t = 0 := congrFun heq 1
      have hmul : t*(ε:ℂ) = 0 := congrFun heq 2
      have ht := (mul_eq_zero.mp hmul).resolve_right (Complex.ofReal_ne_zero.mpr hε)
      exact ⟨by simpa [ht] using hsum, ht⟩


/-! The following two-mode control is synthetic. It isolates the logical
roles of signed frequencies, observed lines and the finite-time response. -/
namespace ClusterControl

abbrev Signal := ℂ × ℂ

def axis (j : Fin 2) : Signal := ![((1 : ℂ),0),(0,1)] j

def turn (x : Signal) : Signal := ((3*x.1 - 4*x.2)/5, (4*x.1 + 3*x.2)/5)

def unturn (x : Signal) : Signal := ((3*x.1 + 4*x.2)/5, (-4*x.1 + 3*x.2)/5)

def pair (x y : Signal) : ℂ := conj x.1 * y.1 + conj x.2 * y.2

def sizeSq (x : Signal) : ℝ := Complex.normSq x.1 + Complex.normSq x.2

theorem common_span (x : Signal) : turn (unturn x) = x ∧ unturn (turn x) = x := by
  constructor <;> apply Prod.ext <;> simp [turn, unturn] <;> ring

theorem turn_unitary (x y : Signal) : pair (turn x) (turn y) = pair x y := by
  norm_num [pair, turn, map_ofNat]
  ring

private theorem turn_smul (c : ℂ) (x : Signal) : turn (c • x) = c • turn x := by
  apply Prod.ext <;> simp [turn] <;> ring

def frequencies (ω d : ℝ) (j : Fin 2) : ℝ := ![ω,ω+d] j

def firstMatrix (ω d : ℝ) (x : Signal) : Signal := (ω * x.1, (ω+d : ℝ) * x.2)

def secondMatrix (ω d : ℝ) (x : Signal) : Signal := turn (firstMatrix ω d (unturn x))

def projector (u x : Signal) : Signal := pair u x • u

/-- The two displayed orthonormal bases have the listed signed eigenfrequencies
for every gap. Each pairing of these particular basis vectors has squared
projector error at least 9/25 on the first vector. -/
theorem displayed_basis_projector_errors (ω d : ℝ) :
    (∀ j, firstMatrix ω d (axis j) = (frequencies ω d j : ℂ) • axis j ∧
      secondMatrix ω d (turn (axis j)) = (frequencies ω d j : ℂ) • turn (axis j)) ∧
    (∀ i j, sizeSq (axis i) = 1 ∧ sizeSq (turn (axis j)) = 1 ∧
      (9:ℝ)/25 ≤ sizeSq (projector (axis i) (axis i) - projector (turn (axis j)) (axis i))) := by
  constructor
  · intro j
    have h : firstMatrix ω d (axis j) = (frequencies ω d j : ℂ) • axis j := by
      fin_cases j <;> apply Prod.ext <;> simp [axis, frequencies, firstMatrix]
    exact ⟨h, by rw [secondMatrix, (common_span _).2, h, turn_smul]⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [axis, turn, sizeSq, projector, pair, Matrix.cons_val, Complex.normSq_apply,
        Complex.div_re, Complex.div_im]


/-- The reference sign convention is exp(-i ω t). -/
def phase (ω t : ℝ) : ℂ := Complex.exp (((-ω*t : ℝ) : ℂ) * I)

def firstResponse (ω d t : ℝ) (x : Signal) : Signal :=
  phase ω t • (x.1, phase d t * x.2)

def secondResponse (ω d t : ℝ) (x : Signal) : Signal := turn (firstResponse ω d t (unturn x))

private theorem phase_add (ω d t : ℝ) : phase (ω+d) t = phase ω t * phase d t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem responses_on_eigenlines (ω d t : ℝ) (j : Fin 2) :
    firstResponse ω d t (axis j) = phase (frequencies ω d j) t • axis j ∧
    secondResponse ω d t (turn (axis j)) = phase (frequencies ω d j) t • turn (axis j) := by
  have h : firstResponse ω d t (axis j) = phase (frequencies ω d j) t • axis j := by
    fin_cases j <;> apply Prod.ext <;>
      simp [firstResponse, frequencies, axis, phase_add]
  exact ⟨h, by rw [secondResponse, (common_span _).2, h, turn_smul]⟩

theorem common_initial_observation (ω d : ℝ) (x : Signal) :
    firstResponse ω d 0 x = x ∧ secondResponse ω d 0 x = x := by
  have h (y : Signal) : firstResponse ω d 0 y = y := by simp [firstResponse, phase]
  exact ⟨h x, by rw [secondResponse, h, (common_span x).1]⟩

private theorem pair_self_size (x : Signal) : pair x x = (sizeSq x : ℂ) := by
  simp [sizeSq, pair, Complex.normSq_eq_conj_mul_self]

private def reflected (x : Signal) : Signal := ((4*x.1-3*x.2)/5, (-3*x.1-4*x.2)/5)

private theorem reflected_size (x : Signal) : sizeSq (reflected x) = sizeSq x := by
  apply Complex.ofReal_injective
  rw [← pair_self_size, ← pair_self_size]
  norm_num [pair, reflected, map_ofNat]
  ring

private theorem size_smul (c : ℂ) (x : Signal) : sizeSq (c • x) = Complex.normSq c * sizeSq x := by
  simp [sizeSq, mul_add]

/-- A unit observation on an eigenline with its own complex eigenvalue. -/
def IsUnitEigenvector (A : Signal → Signal) (ξ : ℂ) (u : Signal) : Prop :=
  sizeSq u = 1 ∧ A u = ξ • u

private theorem first_smul (ω d : ℝ) (c : ℂ) (x : Signal) :
    firstMatrix ω d (c • x) = c • firstMatrix ω d x := by
  apply Prod.ext <;> simp [firstMatrix] <;> ring

private theorem turned_size (x : Signal) : sizeSq (turn x) = sizeSq x := by
  apply Complex.ofReal_injective
  rw [← pair_self_size, ← pair_self_size, turn_unitary]

private theorem turned_eigenvector (ω d : ℝ) (ξ : ℂ) (x : Signal) :
    IsUnitEigenvector (secondMatrix ω d) ξ (turn x) ↔ IsUnitEigenvector (firstMatrix ω d) ξ x := by
  have inj : Function.Injective turn := Function.LeftInverse.injective (g := unturn) (fun y ↦ (common_span y).2)
  simp only [IsUnitEigenvector, turned_size, secondMatrix, (common_span x).2, ← turn_smul, inj.eq_iff]

/-- At a nonzero gap each normalized eigenvector is a unit scalar multiple
of the displayed axis at its eigenvalue, and conversely. -/
theorem first_eigenlines (ω d : ℝ) (hd : d ≠ 0) (ξ : ℂ) (x : Signal) :
    IsUnitEigenvector (firstMatrix ω d) ξ x ↔
      ∃ i c, ξ = (frequencies ω d i : ℂ) ∧ Complex.normSq c = 1 ∧ x = c • axis i := by
  constructor
  · rcases x with ⟨u,v⟩
    rintro ⟨hunit, heig⟩
    have hu : (ω:ℂ)*u = ξ*u := congrArg Prod.fst heig
    have hv : (↑(ω+d):ℂ)*v = ξ*v := congrArg Prod.snd heig
    by_cases h : u = 0
    · have h' : v ≠ 0 := by rintro rfl; simp [sizeSq, h] at hunit
      refine ⟨1,v,(mul_right_cancel₀ h' hv).symm, ?_, ?_⟩
      · simpa [sizeSq, h] using hunit
      · simp [axis, h]
    · have hEigval := mul_right_cancel₀ h hu
      have hv0 : v = 0 := by
        by_contra h'
        have eq := Complex.ofReal_injective (hEigval.trans (mul_right_cancel₀ h' hv).symm)
        exact hd (by linarith)
      refine ⟨0,u,hEigval.symm, ?_, ?_⟩
      · simpa [sizeSq, hv0] using hunit
      · simp [axis, hv0]
  · rintro ⟨i,c,rfl,hc,rfl⟩
    obtain ⟨size, _⟩ := (displayed_basis_projector_errors ω d).2 i i
    refine ⟨by rw [size_smul, hc, size, one_mul], ?_⟩
    rw [first_smul, ((displayed_basis_projector_errors ω d).1 i).1, smul_comm]

/-- The rotated system has precisely the rotations of the same two simple
eigenlines at a nonzero gap. -/
theorem second_eigenlines (ω d : ℝ) (hd : d ≠ 0) (ξ : ℂ) (x : Signal) :
    IsUnitEigenvector (secondMatrix ω d) ξ x ↔
      ∃ i c, ξ = (frequencies ω d i : ℂ) ∧ Complex.normSq c = 1 ∧ x = c • turn (axis i) := by
  constructor
  · intro h
    have hx := (turned_eigenvector ω d ξ (unturn x)).1 (by rwa [(common_span x).1])
    obtain ⟨i,c,hEigval,hc,hu⟩ := (first_eigenlines ω d hd ξ _).1 hx
    exact ⟨i,c,hEigval,hc, by rw [← turn_smul, ← hu, (common_span x).1]⟩
  · rintro ⟨i,c,hEigval,hc,rfl⟩
    rw [← turn_smul, turned_eigenvector]
    exact (first_eigenlines ω d hd ξ _).2 ⟨i,c,hEigval,hc,rfl⟩

private theorem projector_unit_phase (c : ℂ) (hc : Complex.normSq c = 1) (u x : Signal) :
    projector (c • u) x = projector u x := by
  have hpair : pair (c • u) x = conj c * pair u x := by simp [pair]; ring
  have hnorm : conj c * c = 1 := by rw [← Complex.normSq_eq_conj_mul_self, hc, Complex.ofReal_one]
  simp only [projector, hpair, smul_smul]
  rw [show conj c * pair u x * c = pair u x * (conj c*c) by ring, hnorm, mul_one]

private theorem projector_input_smul (c : ℂ) (u x : Signal) : projector u (c • x) = c • projector u x := by
  have hpair : pair u (c • x) = c * pair u x := by simp [pair]; ring
  rw [projector, hpair, mul_smul]
  rfl

/-- Across the two systems, every pair of normalized eigenvectors at a
nonzero gap has squared projector error at least 9/25 on its first unit
vector. The eigenvalues may be paired in either order. -/
theorem identical_spectrum_separated_lines (ω d : ℝ) (hd : d ≠ 0) {ξ μ : ℂ} {u v : Signal}
    (hu : IsUnitEigenvector (firstMatrix ω d) ξ u) (hv : IsUnitEigenvector (secondMatrix ω d) μ v) :
    (9:ℝ)/25 ≤ sizeSq (projector u u - projector v u) := by
  obtain ⟨i,c,_,hc,rfl⟩ := (first_eigenlines ω d hd ξ u).1 hu
  obtain ⟨j,e,_,he,rfl⟩ := (second_eigenlines ω d hd μ v).1 hv
  simpa only [projector_unit_phase c hc, projector_unit_phase e he, projector_input_smul,
    ← smul_sub, size_smul, hc, one_mul] using ((displayed_basis_projector_errors ω d).2 i j).2.2

/-- At exact degeneracy both matrices are the same scalar operator. A
common unit eigenline therefore has zero projector discrepancy. -/
theorem zero_gap_control (ω : ℝ) :
    (∀ x, firstMatrix ω 0 x = (ω:ℂ) • x ∧ secondMatrix ω 0 x = (ω:ℂ) • x) ∧
    ∃ u v, IsUnitEigenvector (firstMatrix ω 0) (ω:ℂ) u ∧ IsUnitEigenvector (secondMatrix ω 0) (ω:ℂ) v ∧
      sizeSq (projector u u - projector v u) = 0 := by
  have first (x : Signal) : firstMatrix ω 0 x = (ω:ℂ) • x := by apply Prod.ext <;> simp [firstMatrix]
  have second (x : Signal) : secondMatrix ω 0 x = (ω:ℂ) • x := by
    rw [secondMatrix, first, turn_smul, (common_span x).1]
  have unit : sizeSq (axis 0) = 1 := ((displayed_basis_projector_errors ω 0).2 0 0).1
  exact ⟨fun x ↦ ⟨first x, second x⟩, axis 0, axis 0, ⟨unit, first _⟩, ⟨unit, second _⟩, by simp [sizeSq]⟩


private theorem phase_sq (ω t : ℝ) : Complex.normSq (phase ω t) = 1 := by
  rw [← Complex.sq_norm]
  simp [phase, Complex.norm_exp]

/-- Squared error on every common initial observation, for every time horizon.
The observed spans and signed frequencies agree exactly. -/
theorem response_error (ω d t : ℝ) (x : Signal) :
    sizeSq (firstResponse ω d t x - secondResponse ω d t x) =
      (16/25 : ℝ) * Complex.normSq (1 - phase d t) * sizeSq x := by
  have h : firstResponse ω d t x - secondResponse ω d t x =
      (phase ω t * (1 - phase d t) * ((4/5:ℝ) : ℂ)) • reflected x := by
    apply Prod.ext <;> simp [firstResponse, secondResponse, turn, unturn, reflected] <;> ring
  rw [h, size_smul, reflected_size]
  have hc : Complex.normSq ((4/5:ℝ):ℂ) = 16/25 := by norm_num
  rw [map_mul, map_mul, phase_sq, hc, one_mul]
  ring

/-- At the half-beat time π/d the response error has norm 8/5 on every unit
observation for any positive gap, including arbitrarily small ones. -/
theorem half_beat_failure (ω d : ℝ) (hd : 0 < d) (x : Signal) :
    sizeSq (firstResponse ω d (Real.pi/d) x - secondResponse ω d (Real.pi/d) x) =
      (64/25 : ℝ) * sizeSq x := by
  have h : phase d (Real.pi/d) = -1 := by
    have ht : -d * (Real.pi/d) = -Real.pi := by field_simp
    rw [phase, ht, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [response_error, h]
  norm_num [Complex.normSq_apply]


end ClusterControl

/-- info: 'Mhd.TwoFluidWaveValidity.constraints_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constraints_generator

/-- info: 'Mhd.TwoFluidWaveValidity.generator_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generator_skew

/-- info: 'Mhd.TwoFluidWaveValidity.energySq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energySq_zero_iff

/-- info: 'Mhd.TwoFluidWaveValidity.physicalGenerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physicalGenerator

/-- info: 'Mhd.TwoFluidWaveValidity.frequency_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frequency_selfAdjoint

/-- info: 'Mhd.TwoFluidWaveValidity.eigenfrequency_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eigenfrequency_real

/-- info: 'Mhd.TwoFluidWaveValidity.physical_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physical_dimension

/-- info: 'Mhd.TwoFluidWaveValidity.eigenmode_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eigenmode_constraints

/-- info: 'Mhd.TwoFluidWaveValidity.solution_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solution_constraints

/-- info: 'Mhd.TwoFluidWaveValidity.solution_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solution_energy

/-- info: 'Mhd.TwoFluidWaveValidity.stationaryState_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationaryState_generator

/-- info: 'Mhd.TwoFluidWaveValidity.stationaryState_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationaryState_constraints

/-- info: 'Mhd.TwoFluidWaveValidity.ambient_stationary_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ambient_stationary_control

/-- info: 'Mhd.TwoFluidWaveValidity.stationary_visibility_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stationary_visibility_control

/-- info: 'Mhd.TwoFluidWaveValidity.ClusterControl.displayed_basis_projector_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClusterControl.displayed_basis_projector_errors

/-- info: 'Mhd.TwoFluidWaveValidity.ClusterControl.first_eigenlines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClusterControl.first_eigenlines

/-- info: 'Mhd.TwoFluidWaveValidity.ClusterControl.second_eigenlines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClusterControl.second_eigenlines

/-- info: 'Mhd.TwoFluidWaveValidity.ClusterControl.zero_gap_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClusterControl.zero_gap_control

/-- info: 'Mhd.TwoFluidWaveValidity.ClusterControl.identical_spectrum_separated_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClusterControl.identical_spectrum_separated_lines

/-- info: 'Mhd.TwoFluidWaveValidity.ClusterControl.response_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClusterControl.response_error

/-- info: 'Mhd.TwoFluidWaveValidity.ClusterControl.half_beat_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClusterControl.half_beat_failure

end

end Mhd.TwoFluidWaveValidity
