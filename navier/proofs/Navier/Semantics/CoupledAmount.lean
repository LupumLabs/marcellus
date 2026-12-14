import Navier.Semantics.HybridModel
import Navier.Semantics.AmountComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coupled amount comparison at fixed positions

Field cells and grain stocks have distinct indices but share the amount unit.
The secant operator retains bath feedback and the saturation kink. Its
off-diagonal dominance is a checked premise, not field-only contraction.
These exact-real results do not certify native words or a checker execution.
-/

namespace Navier.Semantics.CoupledAmount

open Finset
open AmountComparison
open scoped NNReal

noncomputable section

abbrev Index (cells : ℕ) (Grain : Type*) := Fin cells ⊕ Grain
abbrev State (cells : ℕ) (Grain : Type*) := Index cells Grain → ℝ

/-- Fixed deposition and sampling use the same normalized columns. -/
structure Model (cells : ℕ) (Grain : Type*) [Fintype Grain] where
  transport : HybridModel.Coefficients
  weight : Fin cells → Grain → ℝ
  weight_nonneg : ∀ j i, 0 ≤ weight j i
  weight_sum : ∀ i, ∑ j, weight j i = 1
  inverseVolume : {v : ℝ // 0 < v}
  saturation : ℝ
  conductance : Grain → ℝ → ℝ

variable {cells : ℕ} {Grain : Type*} [Fintype Grain]

def Model.sample (m : Model cells Grain) (x : State cells Grain) (i : Grain) : ℝ :=
  m.inverseVolume * ∑ j, m.weight j i * x (.inl j)

def Model.rate (m : Model cells Grain) (x : State cells Grain) (i : Grain) : ℝ :=
  m.conductance i (x (.inr i)) * max (m.saturation - m.sample x i) 0

def Model.rhs (m : Model cells Grain) (x : State cells Grain) : State cells Grain
  | .inl j => HybridModel.generator cells m.transport (fun l => x (.inl l)) j +
      ∑ i, m.weight j i * m.rate x i
  | .inr i => -m.rate x i

theorem Model.rhs_mass (m : Model cells Grain) (x : State cells Grain) :
    ∑ p, m.rhs x p = 0 := by
  simp only [Fintype.sum_sum_type, Model.rhs, sum_add_distrib, sum_neg_distrib]
  have mass := HybridModel.generator_mass cells m.transport (fun l => x (.inl l))
  rw [HybridModel.mass_apply] at mass
  rw [mass, zero_add, sum_comm]
  simp_rw [← sum_mul, m.weight_sum, one_mul]
  ring

/-- A stock tube supplies the constitutive assumptions needed for comparison. -/
structure Tube (m : Model cells Grain) where
  stocks : Grain → Set ℝ
  bound : Grain → ℝ≥0
  nonneg : ∀ i s, s ∈ stocks i → 0 ≤ m.conductance i s
  bounded : ∀ i s, s ∈ stocks i → m.conductance i s ≤ bound i
  monotone : ∀ i, MonotoneOn (m.conductance i) (stocks i)
  dominance : ∀ j l, j ≠ l →
    (∑ i, m.weight j i * (bound i : ℝ) * m.inverseVolume * m.weight l i) ≤
      HybridModel.generator cells m.transport (Pi.single l 1) j

def Tube.Contains {m : Model cells Grain} (tube : Tube m) (x : State cells Grain) : Prop :=
  ∀ i, x (.inr i) ∈ tube.stocks i

private def secant (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then 0 else (f x - f y) / (x - y)

private theorem secant_mul (f : ℝ → ℝ) (x y : ℝ) :
    secant f x y * (x - y) = f x - f y := by
  by_cases same : x = y
  · simp [secant, same]
  · simp [secant, same, sub_ne_zero.mpr same]

private theorem secant_nonneg {f : ℝ → ℝ} {domain : Set ℝ}
    (mono : MonotoneOn f domain) {x y : ℝ} (hx : x ∈ domain) (hy : y ∈ domain) :
    0 ≤ secant f x y := by
  by_cases same : x = y
  · simp [secant, same]
  · rw [secant, if_neg same]
    rcases le_total y x with order | order
    · exact div_nonneg (sub_nonneg.mpr (mono hy hx order)) (sub_nonneg.mpr order)
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (mono hx hy order)) (sub_nonpos.mpr order)

private theorem positivePart_secant (x y : ℝ) :
    0 ≤ secant (fun r => max r 0) x y ∧ secant (fun r => max r 0) x y ≤ 1 := by
  have lower := secant_nonneg (domain := Set.univ)
    (f := fun r : ℝ => max r 0) (fun _ _ _ _ h => max_le_max_right 0 h)
    (Set.mem_univ x) (Set.mem_univ y)
  refine ⟨lower, ?_⟩
  by_cases same : x = y
  · simp [secant, same]
  · rw [secant, if_neg same]
    rcases lt_or_gt_of_ne same with order | order
    · apply (div_le_iff_of_neg (sub_neg.mpr order)).2
      rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
        simp [max_eq_left hx, max_eq_left hy, max_eq_right hx, max_eq_right hy] <;> linarith
    · apply (div_le_iff₀ (sub_pos.mpr order)).2
      rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
        simp [max_eq_left hx, max_eq_left hy, max_eq_right hx, max_eq_right hy] <;> linarith

/-- Secants exist across saturation; no derivative at the kink is assumed. -/
theorem Tube.rate_secants {m : Model cells Grain} (tube : Tube m)
    {x y : State cells Grain} (hx : tube.Contains x) (hy : tube.Contains y) :
    ∃ d k : Grain → ℝ, (∀ i, 0 ≤ d i) ∧
      (∀ i, 0 ≤ k i ∧ k i ≤ tube.bound i * m.inverseVolume) ∧
      ∀ i, m.rate x i - m.rate y i =
        d i * (x (.inr i) - y (.inr i)) -
          k i * ∑ j, m.weight j i * (x (.inl j) - y (.inl j)) := by
  let gap (z : State cells Grain) i := m.saturation - m.sample z i
  let slope i := secant (fun r => max r 0) (gap x i) (gap y i)
  let d i := secant (m.conductance i) (x (.inr i)) (y (.inr i)) * max (gap y i) 0
  let k i := m.conductance i (x (.inr i)) * slope i * m.inverseVolume
  refine ⟨d, k, ?_, ?_, ?_⟩
  · intro i
    exact mul_nonneg (secant_nonneg (tube.monotone i) (hx i) (hy i)) (le_max_right _ _)
  · intro i
    have bounds := positivePart_secant (gap x i) (gap y i)
    refine ⟨mul_nonneg (mul_nonneg (tube.nonneg i _ (hx i)) bounds.1)
      m.inverseVolume.property.le, ?_⟩
    have rate_bound : m.conductance i (x (.inr i)) * slope i ≤ tube.bound i :=
      (mul_le_of_le_one_right (tube.nonneg i _ (hx i)) bounds.2).trans (tube.bounded i _ (hx i))
    exact mul_le_mul_of_nonneg_right rate_bound m.inverseVolume.property.le
  · intro i
    have stock := secant_mul (m.conductance i) (x (.inr i)) (y (.inr i))
    have bath := secant_mul (fun r => max r 0) (gap x i) (gap y i)
    have sampled : m.sample x i - m.sample y i =
        m.inverseVolume * ∑ j, m.weight j i * (x (.inl j) - y (.inl j)) := by
      simp [Model.sample, mul_sub, sum_sub_distrib]
    change m.conductance i (x (.inr i)) * max (gap x i) 0 -
      m.conductance i (y (.inr i)) * max (gap y i) 0 = _
    dsimp [d, k, slope]
    have gaps : gap x i - gap y i = -(m.sample x i - m.sample y i) := by dsimp [gap]; ring
    rw [gaps, sampled] at bath
    calc
      _ = (m.conductance i (x (.inr i)) - m.conductance i (y (.inr i))) *
          max (gap y i) 0 + m.conductance i (x (.inr i)) *
          (max (gap x i) 0 - max (gap y i) 0) := by ring
      _ = _ := by rw [← stock, ← bath]; ring

def Model.linearize (m : Model cells Grain) (d k : Grain → ℝ) :
    State cells Grain →L[ℝ] State cells Grain :=
  LinearMap.toContinuousLinearMap {
    toFun q := fun
      | .inl j => HybridModel.generator cells m.transport (fun l => q (.inl l)) j +
          ∑ i, m.weight j i * (d i * q (.inr i) - k i * ∑ l, m.weight l i * q (.inl l))
      | .inr i => -(d i * q (.inr i) - k i * ∑ l, m.weight l i * q (.inl l))
    map_add' a b := by
      ext (j | i) <;>
        simp [HybridModel.generator_apply, mul_add, mul_sub, sum_add_distrib,
          sum_sub_distrib] <;> ring
    map_smul' c q := by
      ext (j | i) <;>
        simp [HybridModel.generator_apply, mul_add, mul_sub,
          mul_sum, mul_assoc, mul_left_comm, mul_comm] }

theorem Model.linearize_mass (m : Model cells Grain) (d k : Grain → ℝ)
    (q : State cells Grain) : ∑ p, m.linearize d k q p = 0 := by
  simp only [Fintype.sum_sum_type, Model.linearize, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, sum_add_distrib, sum_neg_distrib]
  have mass := HybridModel.generator_mass cells m.transport (fun l => q (.inl l))
  rw [HybridModel.mass_apply] at mass
  rw [mass, zero_add, sum_comm]
  simp_rw [← sum_mul, m.weight_sum, one_mul]
  ring

theorem Model.linearize_secant (m : Model cells Grain) (d k : Grain → ℝ)
    (x y : State cells Grain)
    (rates : ∀ i, m.rate x i - m.rate y i = d i * (x (.inr i) - y (.inr i)) -
      k i * ∑ j, m.weight j i * (x (.inl j) - y (.inl j))) :
    m.rhs x - m.rhs y = m.linearize d k (x - y) := by
  ext (j | i)
  · simp only [Pi.sub_apply, Model.rhs, Model.linearize,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (fun l => x (.inl l) - y (.inl l)) =
      (fun l => x (.inl l)) - (fun l => y (.inl l)) from rfl, map_sub]
    simp only [Pi.sub_apply]
    rw [← sub_add_sub_comm, ← sum_sub_distrib]
    simp only [← mul_sub, rates]
  · change -m.rate x i - -m.rate y i = -(_)
    dsimp only [Pi.sub_apply]
    linarith [rates i]

variable [DecidableEq Grain]

theorem Model.linearize_field_field (m : Model cells Grain) (d k : Grain → ℝ)
    (j l : Fin cells) :
    m.linearize d k (Pi.single (.inl l) 1) (.inl j) =
      HybridModel.generator cells m.transport (Pi.single l 1) j -
        ∑ i, m.weight j i * k i * m.weight l i := by
  have basis : (fun p => if p = l then (1 : ℝ) else 0) = Pi.single l 1 := by
    ext p; simp [Pi.single_apply]
  simp [Model.linearize, Pi.single_apply, mul_assoc, basis, sub_eq_add_neg]

theorem Model.linearize_field_stock (m : Model cells Grain) (d k : Grain → ℝ)
    (j : Fin cells) (i : Grain) :
    m.linearize d k (Pi.single (.inr i) 1) (.inl j) = m.weight j i * d i := by
  simp [Model.linearize, Pi.single_apply, mul_ite]
  change HybridModel.generator cells m.transport 0 j = 0
  simp

theorem Model.linearize_stock_field (m : Model cells Grain) (d k : Grain → ℝ)
    (i : Grain) (j : Fin cells) :
    m.linearize d k (Pi.single (.inl j) 1) (.inr i) = k i * m.weight j i := by
  simp [Model.linearize, Pi.single_apply]

theorem Model.linearize_stock_stock (m : Model cells Grain) (d k : Grain → ℝ)
    (i l : Grain) :
    m.linearize d k (Pi.single (.inr l) 1) (.inr i) = if i = l then -d i else 0 := by
  by_cases same : i = l <;> simp [Model.linearize, same]

theorem Tube.linearize_metzler {m : Model cells Grain} (tube : Tube m)
    {d k : Grain → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ tube.bound i * m.inverseVolume) :
    Minerva.Petri.Metzler (m.linearize d k) := by
  intro p q different
  cases p with
  | inl j =>
    cases q with
    | inl l =>
      rw [m.linearize_field_field]
      apply sub_nonneg.mpr
      calc
        _ ≤ ∑ i, m.weight j i * (tube.bound i : ℝ) * m.inverseVolume * m.weight l i := by
          apply sum_le_sum
          intro i _
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hk i).2 (m.weight_nonneg j i)) (m.weight_nonneg l i)
        _ ≤ _ := tube.dominance j l (fun equal => different (congrArg Sum.inl equal))
    | inr i =>
      rw [m.linearize_field_stock]
      exact mul_nonneg (m.weight_nonneg j i) (hd i)
  | inr i =>
    cases q with
    | inl j =>
      rw [m.linearize_stock_field]
      exact mul_nonneg (hk i).1 (m.weight_nonneg j i)
    | inr l =>
      rw [m.linearize_stock_stock, if_neg (fun equal => different (congrArg Sum.inr equal))]

/-- The nonlinear rate difference has a conservative Metzler secant operator. -/
theorem Tube.secant_operator {m : Model cells Grain} (tube : Tube m)
    {x y : State cells Grain} (hx : tube.Contains x) (hy : tube.Contains y) :
    ∃ operator : State cells Grain →L[ℝ] State cells Grain,
      Minerva.Petri.Metzler operator ∧ (∀ q, ∑ p, operator q p = 0) ∧
        m.rhs x - m.rhs y = operator (x - y) := by
  obtain ⟨d, k, hd, hk, rates⟩ := tube.rate_secants hx hy
  exact ⟨m.linearize d k, tube.linearize_metzler hd hk, m.linearize_mass d k,
    m.linearize_secant d k x y rates⟩

theorem Tube.directional_bound {m : Model cells Grain} (tube : Tube m)
    {x y : State cells Grain} (hx : tube.Contains x) (hy : tube.Contains y)
    (residual : State cells Grain) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ →
      amount (x - y + h • (m.rhs x - m.rhs y + residual)) ≤
        amount (x - y) + h * amount residual := by
  obtain ⟨operator, metzler, mass, secant⟩ := tube.secant_operator hx hy
  obtain ⟨δ, positive, contracts⟩ := euler_contracts operator metzler mass
  refine ⟨δ, positive, ?_⟩
  intro h hh small
  rw [secant, smul_add, ← add_assoc]
  exact (amount_add _ _).trans (by
    rw [amount_smul, abs_of_nonneg hh]
    exact add_le_add (contracts h hh small _) le_rfl)

/-- The two trajectories sample their own evolving baths. The budget derivative
majorizes the reconstruction defect; its initial value retains inherited error. -/
theorem Tube.error_bound {m : Model cells Grain} (tube : Tube m)
    {x y residual : ℝ → State cells Grain} {B D : ℝ → ℝ} {a b : ℝ}
    (cx : ∀ p, ContinuousOn (fun t => x t p) (Set.Icc a b))
    (cy : ∀ p, ContinuousOn (fun t => y t p) (Set.Icc a b))
    (dx : ∀ t ∈ Set.Ico a b, ∀ p, HasDerivWithinAt (fun z => x z p)
      (m.rhs (x t) p + residual t p) (Set.Ici t) t)
    (dy : ∀ t ∈ Set.Ico a b, ∀ p, HasDerivWithinAt (fun z => y z p)
      (m.rhs (y t) p) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico a b, tube.Contains (x t) ∧ tube.Contains (y t))
    (defect : ∀ t ∈ Set.Ico a b, amount (residual t) ≤ D t)
    (initial : amount (x a - y a) ≤ B a)
    (budget_continuous : ContinuousOn B (Set.Icc a b))
    (budget_derivative : ∀ t ∈ Set.Ico a b, HasDerivWithinAt B (D t) (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, amount (x t - y t) ≤ B t := by
  apply trajectory_bound (e := fun t => x t - y t)
    (v := fun t => m.rhs (x t) - m.rhs (y t) + residual t)
    (fun p => (cx p).sub (cy p)) ?_ ?_ initial budget_continuous budget_derivative
  · intro t ht p
    convert (dx t ht p).sub (dy t ht p) using 1 <;> try rfl
    dsimp
    ring
  · intro t ht
    obtain ⟨δ, positive, bound⟩ := tube.directional_bound (inside t ht).1 (inside t ht).2
      (residual t)
    refine ⟨δ, positive, fun h hh small => (bound h hh small).trans ?_⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (defect t ht) hh)

theorem Tube.nonexpansive {m : Model cells Grain} (tube : Tube m)
    {x y : ℝ → State cells Grain} {a b : ℝ}
    (cx : ∀ p, ContinuousOn (fun t => x t p) (Set.Icc a b))
    (cy : ∀ p, ContinuousOn (fun t => y t p) (Set.Icc a b))
    (dx : ∀ t ∈ Set.Ico a b, ∀ p,
      HasDerivWithinAt (fun z => x z p) (m.rhs (x t) p) (Set.Ici t) t)
    (dy : ∀ t ∈ Set.Ico a b, ∀ p,
      HasDerivWithinAt (fun z => y z p) (m.rhs (y t) p) (Set.Ici t) t)
    (inside : ∀ t ∈ Set.Ico a b, tube.Contains (x t) ∧ tube.Contains (y t)) :
    ∀ t ∈ Set.Icc a b, amount (x t - y t) ≤ amount (x a - y a) := by
  apply tube.error_bound (residual := fun _ => 0) (D := fun _ => 0) cx cy ?_ dy inside
    (by simp [amount]) le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
  simpa using dx

/-- Removing a grain changes the stock index type, so its coordinate cannot survive. -/
def Model.reset (m : Model cells Grain) (removed : Grain) (x : State cells Grain) :
    (Fin cells ⊕ {i : Grain // i ≠ removed}) → ℝ
  | .inl j => x (.inl j) + m.weight j removed * x (.inr removed)
  | .inr i => x (.inr i.val)

theorem Model.reset_mass (m : Model cells Grain) (removed : Grain) (x : State cells Grain) :
    ∑ p, m.reset removed x p = ∑ p, x p := by
  simp only [Fintype.sum_sum_type, Model.reset, sum_add_distrib]
  rw [← sum_mul, m.weight_sum, one_mul,
    Fintype.sum_eq_add_sum_subtype_ne (fun i => x (.inr i)) removed]
  ring

theorem Model.reset_contracts (m : Model cells Grain) (removed : Grain)
    (x y : State cells Grain) :
    amount (m.reset removed x - m.reset removed y) ≤ amount (x - y) := by
  have field : (∑ j, |x (.inl j) + m.weight j removed * x (.inr removed) -
      (y (.inl j) + m.weight j removed * y (.inr removed))|) ≤
      (∑ j, |x (.inl j) - y (.inl j)|) + |x (.inr removed) - y (.inr removed)| := by
    calc
      _ ≤ ∑ j, (|x (.inl j) - y (.inl j)| +
          m.weight j removed * |x (.inr removed) - y (.inr removed)|) := by
        apply sum_le_sum
        intro j _
        have expand : x (.inl j) + m.weight j removed * x (.inr removed) -
            (y (.inl j) + m.weight j removed * y (.inr removed)) =
            (x (.inl j) - y (.inl j)) +
              m.weight j removed * (x (.inr removed) - y (.inr removed)) := by ring
        rw [expand]
        simpa only [abs_mul, abs_of_nonneg (m.weight_nonneg j removed)] using abs_add_le
          (x (.inl j) - y (.inl j)) (m.weight j removed * (x (.inr removed) - y (.inr removed)))
      _ = _ := by rw [sum_add_distrib, ← sum_mul, m.weight_sum, one_mul]
  simp only [amount, Fintype.sum_sum_type, Pi.sub_apply, Model.reset]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => |x (.inr i) - y (.inr i)|) removed]
  linarith

/-- The rounded destination residual is charged once, including every cell. -/
theorem Model.reset_error_bound (m : Model cells Grain) (removed : Grain)
    (x y : State cells Grain)
    (actual : (Fin cells ⊕ {i : Grain // i ≠ removed}) → ℝ) :
    amount (actual - m.reset removed y) ≤
      amount (x - y) + amount (actual - m.reset removed x) := by
  have split : actual - m.reset removed y =
      (m.reset removed x - m.reset removed y) + (actual - m.reset removed x) := by abel
  rw [split]
  exact (amount_add _ _).trans (add_le_add (m.reset_contracts removed x y) le_rfl)

/-- The stagnant diffusion-limited law discharges the stock secant assumptions. -/
def Model.diffusionLimitedTube (m : Model cells Grain) (coefficient upper : Grain → ℝ≥0)
    (law : ∀ i s, m.conductance i s = coefficient i * s ^ (1 / 3 : ℝ))
    (dominance : ∀ j l, j ≠ l →
      (∑ i, m.weight j i * ((coefficient i : ℝ) * (upper i : ℝ) ^ (1 / 3 : ℝ)) *
        m.inverseVolume * m.weight l i) ≤
      HybridModel.generator cells m.transport (Pi.single l 1) j) : Tube m where
  stocks i := Set.Icc 0 (upper i : ℝ)
  bound i := ⟨coefficient i * (upper i : ℝ) ^ (1 / 3 : ℝ), by positivity⟩
  nonneg i s hs := by rw [law]; exact mul_nonneg (coefficient i).property (Real.rpow_nonneg hs.1 _)
  bounded i s hs := by
    rw [law]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 (by norm_num))
      (coefficient i).property
  monotone i := by
    intro s hs t _ order
    rw [law, law]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 order (by norm_num))
      (coefficient i).property
  dominance := dominance

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.Model.rhs_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.rhs_mass

/-- info: 'Navier.Semantics.CoupledAmount.Tube.rate_secants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.rate_secants

/-- info: 'Navier.Semantics.CoupledAmount.Model.linearize_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.linearize_mass

/-- info: 'Navier.Semantics.CoupledAmount.Tube.linearize_metzler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.linearize_metzler

/-- info: 'Navier.Semantics.CoupledAmount.Tube.secant_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.secant_operator

/-- info: 'Navier.Semantics.CoupledAmount.Tube.directional_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.directional_bound

/-- info: 'Navier.Semantics.CoupledAmount.Tube.error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.error_bound

/-- info: 'Navier.Semantics.CoupledAmount.Tube.nonexpansive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Tube.nonexpansive

/-- info: 'Navier.Semantics.CoupledAmount.Model.reset_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.reset_mass

/-- info: 'Navier.Semantics.CoupledAmount.Model.reset_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.reset_contracts

/-- info: 'Navier.Semantics.CoupledAmount.Model.reset_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.reset_error_bound

/-- info: 'Navier.Semantics.CoupledAmount.Model.diffusionLimitedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.diffusionLimitedTube
