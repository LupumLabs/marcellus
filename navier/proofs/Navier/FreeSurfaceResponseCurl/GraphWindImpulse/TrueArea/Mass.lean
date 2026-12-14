import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Report
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Active physical mass blocks and an absolute inverse bound on the impulse energy. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseDetail (Sector)
open Projection
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev ActiveShape (order : Order) (s : Sector) := {i : Fin 8 // i.val < order s}

abbrev MassBlock (order : Order) (s : Sector) (R : Type) :=
  Matrix (ActiveShape order s) (ActiveShape order s) R

/-- The phase and wave orthogonality in the physical mass pairing leaves one
active Gram block per mode, sector and phase. The mass includes density and
reference depth. -/
def massBlock (p : RationalParameters) (order : Order) (s : Sector) (m : Fin 3) :
    MassBlock order s ℚ :=
  fun i j => p.density * p.depth * gramEntry p.depth p.fundamental s m i j

/-- The columns solve the physical mass system against unit covectors. -/
structure CheckedInverse (p : RationalParameters) (order : Order) where
  columns : (s : Sector) → Fin 3 → MassBlock order s ℚ
  checks : ∀ s m, massBlock p order s m * columns s m = 1

/-- A normalized Gram solve must use the unit covector divided by ρh
to supply a column of the physical inverse. -/
def checkedInverseOfGram (p : RationalParameters) (order : Order)
    (columns : (s : Sector) → Fin 3 → MassBlock order s ℚ)
    (rows : ∀ (s : Sector) (m : Fin 3) (i j : ActiveShape order s), (∑ k : ActiveShape order s,
      gramEntry p.depth p.fundamental s m i k * columns s m k j) =
        if i = j then (p.density * p.depth)⁻¹ else 0) : CheckedInverse p order where
  columns := columns
  checks := by
    intro s m
    ext i j
    simp only [Matrix.mul_apply, massBlock]
    have factor :
        (∑ k : ActiveShape order s, (p.density * p.depth * gramEntry p.depth p.fundamental s m i k) * columns s m k j) =
          (p.density * p.depth) * ∑ k : ActiveShape order s, gramEntry p.depth p.fundamental s m i k * columns s m k j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [factor, rows, Matrix.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ (mul_ne_zero p.density_pos.ne' p.depth_pos.ne')
    · exact mul_zero _

def massBlockReal (p : RationalParameters) (order : Order) (s : Sector) (m : Fin 3) :
    MassBlock order s ℝ :=
  (Rat.castHom ℝ).mapMatrix (massBlock p order s m)

def CheckedInverse.realColumns {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (s : Sector) (m : Fin 3) :
    MassBlock order s ℝ :=
  (Rat.castHom ℝ).mapMatrix (inverse.columns s m)

theorem CheckedInverse.real_checks {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (s : Sector) (m : Fin 3) :
    massBlockReal p order s m * inverse.realColumns s m = 1 := by
  rw [massBlockReal, CheckedInverse.realColumns, ← map_mul, inverse.checks, map_one]

private def blockRate (u : RealRate) (s : Sector) (m : Fin 3) (ph : Fin 2) (order : Order) :
    ActiveShape order s → ℝ := fun i => u s m ph i

private def blockLoad {α : Type} (load : BasisIndex → α) (s : Sector) (m : Fin 3) (ph : Fin 2)
    (order : Order) : ActiveShape order s → α := fun i => load (s.index, m, ph, i)

private theorem sum_active (order : Order) (s : Sector) (f : Fin 8 → ℝ) :
    (∑ i : ActiveShape order s, f i) = ∑ i, if i.val < order s then f i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _).symm

private theorem rowMass_as_block (p : RationalParameters) (order : Order) (u : RealRate)
    (s : Sector) (m : Fin 3) (ph : Fin 2) (i : ActiveShape order s) :
    rowMass p.density p.depth p.fundamental order u (s.index, m, ph, i) =
      (massBlockReal p order s m *ᵥ blockRate u s m ph order) i := by
  simp only [rowMass, basisSector_index, Matrix.mulVec, dotProduct, massBlockReal,
    RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom, massBlock, Rat.cast_mul, blockRate]
  rw [sum_active order s (fun j =>
    (p.density : ℝ) * p.depth * (gramEntry p.depth p.fundamental s m i j : ℝ) * u s m ph j),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem restrictRows (p : RationalParameters) (order : Order) (load : BasisIndex → ℝ)
    (u : RealRate) (fits : FitsImpulse p.density p.depth p.fundamental order load u)
    (s : Sector) (m : Fin 3) (ph : Fin 2) :
    massBlockReal p order s m *ᵥ blockRate u s m ph order = blockLoad load s m ph order := by
  funext i
  rw [← rowMass_as_block]
  exact fits _ (by simpa only [activeIndex, basisSector_index] using i.property)

theorem CheckedInverse.recovers {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (load : BasisIndex → ℝ)
    (u : RealRate) (fits : FitsImpulse p.density p.depth p.fundamental order load u)
    (s : Sector) (m : Fin 3) (ph : Fin 2) :
    blockRate u s m ph order = inverse.realColumns s m *ᵥ blockLoad load s m ph order := by
  rw [← restrictRows p order load u fits, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (inverse.real_checks s m), Matrix.one_mulVec]

/-- Exact inverse columns also construct a solution for a real covector. -/
def CheckedInverse.solve {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (load : BasisIndex → ℝ) : RealRate :=
  fun s m ph i => if hi : i.val < order s then
    (inverse.realColumns s m *ᵥ blockLoad load s m ph order) ⟨i, hi⟩
  else 0

theorem CheckedInverse.solves {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (load : BasisIndex → ℝ) :
    FitsImpulse p.density p.depth p.fundamental order load (inverse.solve load) := by
  rintro ⟨t, m, ph, i⟩ hi
  let s := basisSector t
  have hs : s.index = t := sectorIndex_basisSector t
  let j : ActiveShape order s := ⟨i, hi⟩
  have rate : blockRate (inverse.solve load) s m ph order =
      inverse.realColumns s m *ᵥ blockLoad load s m ph order := by
    funext a
    simp [blockRate, CheckedInverse.solve, a.property]
  have row := rowMass_as_block p order (inverse.solve load) s m ph j
  rw [rate, Matrix.mulVec_mulVec, inverse.real_checks, Matrix.one_mulVec] at row
  simpa only [hs, j, blockLoad] using row

private theorem impulseAction_as_blocks (order : Order) (load : BasisIndex → ℝ) (u : RealRate) :
    impulseAction order load u = ∑ t : Fin 2, ∑ m : Fin 3, ∑ ph : Fin 2,
      blockRate u (basisSector t) m ph order ⬝ᵥ blockLoad load (basisSector t) m ph order := by
  simp only [impulseAction, Fintype.sum_prod_type, dotProduct, basisWeight, blockRate, blockLoad,
    sectorIndex_basisSector]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  rw [sum_active order (basisSector t) (fun i => u (basisSector t) m ph i * load (t, m, ph, i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem massPair_as_blocks (p : RationalParameters) (order : Order) (u v : RealRate) :
    massPair p.parameters (activeVelocity p.parameters order u) (activeVelocity p.parameters order v) =
      ∑ t : Fin 2, ∑ m : Fin 3, ∑ ph : Fin 2, blockRate u (basisSector t) m ph order ⬝ᵥ
        (massBlockReal p order (basisSector t) m *ᵥ blockRate v (basisSector t) m ph order) := by
  rw [massPair_active p.parameters p.density p.depth p.fundamental rfl rfl rfl,
    impulseAction_as_blocks]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  congr 1
  funext i
  exact rowMass_as_block p order v (basisSector t) m ph i

theorem massBlockReal_isHermitian (p : RationalParameters) (order : Order) (s : Sector) (m : Fin 3) :
    (massBlockReal p order s m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, massBlockReal, RingHom.mapMatrix_apply,
    Matrix.map_apply, Rat.coe_castHom, massBlock]
  cases s <;> simp only [gramEntry] <;> rw [mul_comm (Stretching.shapeQ _ j) (Stretching.shapeQ _ i)]
  rw [mul_comm (Stretching.shapeQ _ j).derivative (Stretching.shapeQ _ i).derivative]

private def singleBlock (order : Order) (s : Sector) (m : Fin 3) (ph : Fin 2)
    (x : ActiveShape order s → ℝ) : RealRate :=
  fun t n a i => if t = s ∧ n = m ∧ a = ph then Function.extend Subtype.val x 0 i else 0

private theorem singleBlock_self (order : Order) (s : Sector) (m : Fin 3) (ph : Fin 2)
    (x : ActiveShape order s → ℝ) :
    blockRate (singleBlock order s m ph x) s m ph order = x := by
  funext i
  simp only [blockRate, singleBlock, and_self, if_true]
  exact Subtype.val_injective.extend_apply _ _ _

private theorem singleBlock_other {order : Order} {s t : Sector} {m n : Fin 3} {ph a : Fin 2}
    (x : ActiveShape order s → ℝ) (different : ¬ (t = s ∧ n = m ∧ a = ph)) :
    blockRate (singleBlock order s m ph x) t n a order = 0 := by
  funext i
  simp [blockRate, singleBlock, different]

theorem massBlockReal_posDef {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (s : Sector) (m : Fin 3) :
    (massBlockReal p order s m).PosDef := by
  let ph : Fin 2 := 0
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (massBlockReal_isHermitian p order s m)
  intro x hx
  let u := singleBlock order s m ph x
  let load := rowMass p.density p.depth p.fundamental order u
  have nonzero : massBlockReal p order s m *ᵥ x ≠ 0 := by
    intro h
    apply hx
    have check := congrArg (fun v : ActiveShape order s → ℝ => inverse.realColumns s m *ᵥ v) h
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp (inverse.real_checks s m),
      Matrix.one_mulVec, Matrix.mulVec_zero] at check
    exact check
  have nonzeroLoad : ∃ k, activeIndex order k ∧ load k ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : ActiveShape order s, (massBlockReal p order s m *ᵥ x) i ≠ 0 := by
      by_contra! h
      exact nonzero (funext h)
    refine ⟨(s.index, m, ph, i), by simpa only [activeIndex, basisSector_index] using i.property, ?_⟩
    simpa only [load, rowMass_as_block, u, singleBlock_self] using hi
  have energy := impulse_self_energy_pos p.parameters p.density p.depth p.fundamental rfl rfl rfl
    order load u (fun _ _ => rfl) nonzeroLoad
  rw [← massPair_active p.parameters p.density p.depth p.fundamental rfl rfl rfl, massPair_as_blocks] at energy
  have isolate : (∑ t : Fin 2, ∑ n : Fin 3, ∑ a : Fin 2, blockRate u (basisSector t) n a order ⬝ᵥ
      (massBlockReal p order (basisSector t) n *ᵥ blockRate u (basisSector t) n a order)) =
      x ⬝ᵥ (massBlockReal p order s m *ᵥ x) := by
    dsimp only [u]
    rw [Finset.sum_eq_single s.index]
    · rw [basisSector_index, Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single ph]
        · rw [singleBlock_self]
        · intro a _ h
          rw [singleBlock_other x (fun eq => h eq.2.2), zero_dotProduct]
        · simp
      · intro n _ h
        exact Finset.sum_eq_zero fun a _ => by
          rw [singleBlock_other x (fun eq => h eq.2.1), zero_dotProduct]
      · simp
    · intro t _ h
      exact Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun a _ => by
        rw [singleBlock_other x (fun eq => h (by simpa using congrArg Sector.index eq.1)),
          zero_dotProduct]
    · simp
  rw [isolate] at energy
  simpa only [star_trivial] using (div_pos_iff_of_pos_right (show (0 : ℝ) < 2 by norm_num)).mp energy

theorem rowMass_sub (p : RationalParameters) (order : Order) (u v : RealRate) (k : BasisIndex) :
    rowMass p.density p.depth p.fundamental order (u - v) k =
      rowMass p.density p.depth p.fundamental order u k -
      rowMass p.density p.depth p.fundamental order v k := by
  rcases k with ⟨s, m, ph, i⟩
  simp only [rowMass, Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem fitsImpulse_sub (p : RationalParameters) (order : Order) (u v : RealRate)
    (a b : BasisIndex → ℝ)
    (hu : FitsImpulse p.density p.depth p.fundamental order a u)
    (hv : FitsImpulse p.density p.depth p.fundamental order b v) :
    FitsImpulse p.density p.depth p.fundamental order (a - b) (u - v) := by
  intro k hk
  rw [rowMass_sub p, hu k hk, hv k hk]
  rfl

/-- The squared physical mass norm bound uses each entry of the checked inverse. -/
def massAllowance {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (cap : BasisIndex → ℚ) : ℚ :=
  ∑ t : Fin 2, ∑ m : Fin 3, ∑ ph : Fin 2, ∑ i, ∑ j,
    blockLoad cap (basisSector t) m ph order i * |inverse.columns (basisSector t) m i j| *
      blockLoad cap (basisSector t) m ph order j

theorem massAllowance_nonneg {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (cap : BasisIndex → ℚ)
    (nonnegative : ∀ k, 0 ≤ cap k) :
    0 ≤ massAllowance inverse cap :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (nonnegative _) (abs_nonneg _)) (nonnegative _)

private theorem dot_inverse_le {ι : Type} [Fintype ι] (inverse : Matrix ι ι ℝ)
    (e c : ι → ℝ) (bound : ∀ i, |e i| ≤ c i) :
    (inverse *ᵥ e) ⬝ᵥ e ≤ ∑ i, ∑ j, c i * |inverse i j| * c j := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc
    inverse i j * e j * e i ≤ |inverse i j * e j * e i| := le_abs_self _
    _ = |e i| * |inverse i j| * |e j| := by simp only [abs_mul]; ring
    _ ≤ c i * |inverse i j| * c j :=
      mul_le_mul (mul_le_mul_of_nonneg_right (bound i) (abs_nonneg _)) (bound j)
        (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (bound i)) (abs_nonneg _))

/-- The physical squared mass norm is the error covector paired with its
inverse-mass image. -/
theorem impulse_mass_eq_inverse {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (load : BasisIndex → ℝ) (u : RealRate)
    (fits : FitsImpulse p.density p.depth p.fundamental order load u) :
    massPair p.parameters (activeVelocity p.parameters order u) (activeVelocity p.parameters order u) =
      ∑ t : Fin 2, ∑ m : Fin 3, ∑ ph : Fin 2,
        blockLoad load (basisSector t) m ph order ⬝ᵥ
          (inverse.realColumns (basisSector t) m *ᵥ blockLoad load (basisSector t) m ph order) := by
  rw [weak_impulse p.parameters p.density p.depth p.fundamental rfl rfl rfl order load u fits u,
    impulseAction_as_blocks]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  rw [inverse.recovers load u fits, dotProduct_comm]

theorem impulse_mass_le {p : RationalParameters} {order : Order}
    (inverse : CheckedInverse p order) (load : BasisIndex → ℝ) (cap : BasisIndex → ℚ) (u : RealRate)
    (fits : FitsImpulse p.density p.depth p.fundamental order load u)
    (bound : ∀ k, activeIndex order k → |load k| ≤ (cap k : ℝ)) :
    massPair p.parameters (activeVelocity p.parameters order u) (activeVelocity p.parameters order u) ≤
      (massAllowance inverse cap : ℝ) := by
  rw [impulse_mass_eq_inverse inverse load u fits]
  simp only [massAllowance, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun ph _ => ?_
  rw [dotProduct_comm]
  exact dot_inverse_le _ _ _ fun i => bound _ (by
    simpa only [activeIndex, blockLoad, basisSector_index] using i.property)

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
