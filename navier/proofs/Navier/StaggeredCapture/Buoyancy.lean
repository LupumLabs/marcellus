import Navier.StaggeredCapture.Hydrostatic

/-! Signed buoyancy work, including the pressure-balanced reference used in
Flow. The cancellation with scalar transport is specific to potential forces. -/

namespace Navier.StaggeredCapture

open Finset NavierStaggeredCapture

set_option autoImplicit false
noncomputable section

variable {A C : Type}

def lift (b lo hi neutral : ℝ) : ℝ := b * ((lo + hi) / 2 - neutral)

theorem buoyancy_spec (b lo hi neutral : ℝ) :
    stencil.buoyancy copyReal addReal subReal mulReal (1/2 * b) lo hi neutral =
      Aeneas.Std.Result.ok (lift b lo hi neutral) := by
  change Aeneas.Std.Result.ok (1/2 * b * ((lo - neutral) + (hi - neutral))) = _
  congr 1
  unfold lift
  ring

namespace Mesh

variable (m : Mesh A C) (b : A → ℝ) (c : C → ℝ) (neutral : A → ℝ)

def buoyancy (a : A) (i : C) := lift (b a) (c (m.prev a i)) (c i) (neutral a)

/-- `add_buoyancy_work_in` accumulates the two raw scalar products, then
subtracts twice the reference times the velocity sum, then scales. -/
def axisLedger (u : A → C → ℝ) (weight : ℝ) (a : A) (rows : Finset C) : ℝ :=
  let raw := ∑ i ∈ rows, (c (m.prev a i) * u a i + c i * u a i)
  let offset := (∑ i ∈ rows, u a i) * neutral a
  weight * (1/2 * (raw - offset - offset) * b a)

/-- No cancellation assumption or full-axis sum is needed on a worker.
The identity concerns the operands of the exact arithmetic ledger. -/
theorem axis_ledger (u : A → C → ℝ) (weight : ℝ) (a : A) (rows : Finset C) :
    m.axisLedger b c neutral u weight a rows =
      ∑ i ∈ rows, weight * m.buoyancy b c neutral a i * u a i := by
  simp only [axisLedger, sum_mul, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold buoyancy lift
  ring

end Mesh

theorem work_add [Fintype A] [Fintype C] (u f g : A → C → ℝ) :
    work u (fun a i => f a i + g a i) = work u f + work u g := by
  simp only [work, pairing, mul_add, sum_add_distrib]

/-- Walled axes drop the uniform part. On periodic axes the uniform part
is folded into the drive; the ledger charges the whole scalar average. -/
def drive (m : Mesh A C) (walled : A → Bool) (b f : A → ℝ)
    (c : C → ℝ) (neutral : ℝ) (a : A) (i : C) : ℝ :=
  m.buoyancy b c (fun _ => neutral) a i +
    if walled a then 0 else b a * neutral + f a

theorem drive_split (m : Mesh A C) (walled : A → Bool) (b f : A → ℝ)
    (c : C → ℝ) (neutral : ℝ) (a : A) (i : C) :
    drive m walled b f c neutral a i =
      m.buoyancy b c (fun j => if walled j then neutral else 0) a i +
      (if walled a then 0 else f a) := by
  unfold drive Mesh.buoyancy lift
  by_cases h : walled a = true <;> simp [h]
  ring

theorem driven_work [Fintype A] [DecidableEq A] (n : A → ℕ) [∀ a, NeZero (n a)]
    (g : A → ℝ) (spacing : ∀ a, g a ≠ 0) (walled : A → Bool) (b f : A → ℝ)
    (c : Cell n → ℝ) (neutral : ℝ) (u : A → Cell n → ℝ)
    (closed : (box n g walled).Closed u) (sol : (cartesian n g).Solenoidal u) :
    work u (drive (cartesian n g) walled b f c neutral) =
      work u ((cartesian n g).buoyancy b c (fun _ => 0)) + work u (fun a _ => f a) := by
  have zero := drop_uniform n g walled (fun a => b a * neutral + f a) spacing u closed sol
  rw [← work_add]
  conv_lhs => rw [← add_zero (work u (drive _ _ _ _ _ _)), ← zero, ← work_add]
  congr 1
  funext a i
  unfold drive Mesh.buoyancy lift
  cases walled a <;> simp <;> ring

namespace Walls

variable [Fintype A] [Fintype C] {m : Mesh A C} (w : Walls m)

/-- Discrete exchange: the power of a conservative buoyancy is the rate
of the scalar moment under centred advection. -/
theorem buoyancy_exchange (u : A → C → ℝ) (closed : w.Closed u)
    (c z : C → ℝ) (b : A → ℝ) (slope : w.Slope z b) :
    work u (m.buoyancy b c (fun _ => 0)) = pairing z (m.transport id u c) := by
  rw [Mesh.transport_work]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  unfold Mesh.buoyancy Mesh.incoming lift flux
  cases hit : w.cut a i with
  | true => simp [closed a i hit]
  | false =>
    rw [← slope a i hit]
    unfold Mesh.gradient difference
    simp only [id_eq]
    ring

/-- Subtracting the moment from kinetic energy cancels the scalar driving
term. Diffusion and wall sources still change the moment. -/
theorem coupled_balance [DecidableEq A] (ends : Ends A) (sides : A → Side × Side)
    (nu k : ℝ) (u : A → C → ℝ) (closed : w.Closed u) (sol : m.Solenoidal u)
    (p c z : C → ℝ) (b : A → ℝ) (slope : w.Slope z b) (other : A → C → ℝ) :
    let forcing := fun a i => m.buoyancy b c (fun _ => 0) a i + other a i
    work u (w.momentum ends nu u p forcing) - pairing z (w.scalarRate sides k u c) =
      w.wallPower ends nu u - w.dissipation ends nu u + work u other -
        pairing z (m.diffusion (w.scalarLinks sides) k c) := by
  have moment : pairing z (w.scalarRate sides k u c) =
      pairing z (m.transport id u c) + pairing z (m.diffusion (w.scalarLinks sides) k c) := by
    simp only [pairing, scalarRate, mul_add, sum_add_distrib]
  dsimp only
  rw [energy_balance w ends nu u closed sol, work_add, buoyancy_exchange w u closed c z b slope,
    moment]
  ring

end Walls
end
end Navier.StaggeredCapture
