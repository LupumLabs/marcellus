import Mhd.Bridges.CoupledArithmetic

/-! Exact midpoint work and oriented flux for the staggered fixed-guide step. -/

namespace Mhd.CoupledStep

open Mhd.NativeCt hiding dot
open Mhd.HallAdjoint.Periodic (Wraps cartesian)
open Mhd.HallAdjoint (dot hallCross)
open Mhd.Generated.CoupledArithmetic (balance)
open Mhd.CoupledArithmetic (realOps)

set_option autoImplicit false
noncomputable section

variable {S : Type} (w : Wraps S)
abbrev Vec (S : Type) := FieldOf ℝ S

/-- The edge argument contains the signed time integral of all three voltage terms. -/
theorem divergence (b e : Vec S) : div w (b + curl w e) = div w b := by
  have swap {s t : Equiv.Perm S} (h : Commute s t) (v : S) : s (t v) = t (s v) :=
    DFunLike.congr_fun h.eq v
  funext v
  simp only [div, curl, Field.x, Field.y, Field.z, Field.ofComponents, Pi.add_apply,
    Pi.sub_apply, Prod.fst_add, Prod.snd_add, d, swap w.xy, swap w.xz, swap w.yz]
  ring

private theorem cut [Fintype S] (s t : Equiv.Perm S) (a f g : S → ℝ) :
    (∑ v, (a v + (d s f v - d t g v))) = ∑ v, a v := by
  simp only [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp,
    sub_self, add_zero]

/-- Every individual Cartesian cross-section retains its flux, even for a single-cell axis. -/
theorem flux {x y z : ℕ} (b e : Vec (Fin x × Fin y × Fin z)) :
    let r := b + curl (cartesian x y z) e
    (∀ i, (∑ q : Fin y × Fin z, r.x (i, q)) = ∑ q : Fin y × Fin z, b.x (i, q)) ∧
    (∀ j, (∑ q : Fin x × Fin z, r.y (q.1,j,q.2)) = ∑ q : Fin x × Fin z, b.y (q.1,j,q.2)) ∧
    (∀ k, (∑ q : Fin x × Fin y, r.z (q.1,q.2,k)) = ∑ q : Fin x × Fin y, b.z (q.1,q.2,k)) := by
  exact ⟨fun i ↦ cut ((finRotate y).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (finRotate z))
      (fun q ↦ b.x (i,q)) (fun q ↦ e.z (i,q)) (fun q ↦ e.y (i,q)),
    fun j ↦ cut ((Equiv.refl _).prodCongr (finRotate z)) ((finRotate x).prodCongr (Equiv.refl _))
      (fun q ↦ b.y (q.1,j,q.2)) (fun q ↦ e.x (q.1,j,q.2)) (fun q ↦ e.z (q.1,j,q.2)),
    fun k ↦ cut ((finRotate x).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (finRotate y))
      (fun q ↦ b.z (q.1,q.2,k)) (fun q ↦ e.y (q.1,q.2,k)) (fun q ↦ e.x (q.1,q.2,k))⟩

variable [Fintype S]

def work (a b : Vec S) := ∑ q, dot (a q) (b q)

private theorem shift (s : Equiv.Perm S) (a b : S → ℝ) :
    (∑ v, a v * b (s.symm v)) = ∑ v, a (s v) * b v := by
  simpa only [Equiv.symm_apply_apply] using (Equiv.sum_comp s (fun v ↦ a v * b (s.symm v))).symm

private theorem adjoint (s : Equiv.Perm S) (a b : S → ℝ) :
    (∑ v, a v * sumBackward s b v) = ∑ v, sumForward s a v * b v := by
  simp only [sumBackward, sumForward, mul_add, add_mul, Finset.sum_add_distrib, shift s a b]

/-- The signs of the two gathers are fixed by the native face and edge orientations. -/
theorem exchange (h g : TripleOf ℝ) (u j : Vec S) :
    work j (motion w h g u) + work (lorentz w h g j) u = 0 := by
  have expand (a b : Vec S) :
      work a b = (∑ v, a.x v * b.x v) + (∑ v, a.y v * b.y v) + ∑ v, a.z v * b.z v := by
    simp only [work, dot, Field.x, Field.y, Field.z, Finset.sum_add_distrib]
  have left (k : ℝ) (a b : S → ℝ) : (∑ v, a v * scale k b v) = k * ∑ v, a v * b v := by
    simp only [scale, Finset.mul_sum, mul_left_comm]
  have right (k : ℝ) (a b : S → ℝ) : (∑ v, scale k a v * b v) = k * ∑ v, a v * b v := by
    simp only [scale, Finset.mul_sum, mul_assoc]
  simp only [expand, motion, motionComponent, lorentz, lorentzComponent,
    Field.x_ofComponents, Field.y_ofComponents, Field.z_ofComponents, left, right,
    Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, adjoint]
  ring

def mid (a b : Vec S) : Vec S := fun q ↦
  ((a.x q + b.x q) / 2, (a.y q + b.y q) / 2, (a.z q + b.z q) / 2)

def energy (weight : TripleOf ℝ) (v : Vec S) := work (axisScale weight v) v / 2

theorem midpoint_delta (weight : TripleOf ℝ) (a b : Vec S) :
    energy weight b - energy weight a = work (axisScale weight (mid a b)) (b - a) := by
  simp only [energy, work, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  simp only [axisScale, Field.ofComponents, dot, scale, Field.x, Field.y, Field.z, mid,
    Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The two tested midpoint equations use a common exchange scale. Hall work is
zero pointwise at the gather, and incompressibility kills the pressure work. -/
theorem midpoint_balance (h guide mass metric : TripleOf ℝ) (u v b c gathered field : Vec S)
    (p k : S → ℝ) (factor viscous resistive : ℝ)
    (incompressible : velocityDivergence w h (mid u v) = 0)
    (momentum : work (axisScale mass (mid u v)) (v - u) =
      factor * work (lorentz w h guide (current w h (mid b c))) (mid u v) +
      (∑ q, p q * velocityDivergence w h (mid u v) q) - viscous)
    (induction : work (axisScale metric (mid b c)) (c - b) =
      factor * work (current w h (mid b c)) (motion w h guide (mid u v)) -
      (∑ q, dot (gathered q) (hallCross (k q) (gathered q) (field q))) - resistive) :
    balance realOps (energy mass v - energy mass u) (energy metric c - energy metric b)
      viscous resistive = .ok 0 := by
  rw [midpoint_delta, midpoint_delta, momentum, induction, incompressible]
  simp only [balance, realOps, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    Mhd.HallAdjoint.dot_hall_left, Aeneas.Std.Result.ok.injEq]
  rw [eq_neg_of_add_eq_zero_left (exchange w h guide (mid u v) (current w h (mid b c)))]
  ring

end
end Mhd.CoupledStep
