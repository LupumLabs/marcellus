import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTrap

/-! # A spatial coordinate on the zero set with unrestricted signed time

Vary the fixed height in the section's base point. All other changes
are absorbed by the three unknowns of the section. Local uniqueness
then compares the lifted root with *any* nearby physical root at the
same height.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCoord

open Electrostatics SignSpread EventModel Set Filter Topology
open JointWeakDeleteSpine JointMixedSliceMap JointMixedEnds

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {v : View} {u : Space} {k : Axis}

def graph (p : Fin n → Space) (q Q : Fin n → ℝ) :=
  {w : Point | Equilibrium p (load q Q w.1) w.2}

def height (k : Axis) (w : Point) := coord k w.2

theorem continuous (k : Axis) : Continuous (height k) := (coord k).continuous.comp continuous_snd

theorem measured (k : Axis) (v : View) (u : Space) :
    height k (atPoint k v u) = v.1.2 k := by
  simp [height,atPoint,plane,coord]

private def shift (k : Axis) (v : View) (w z : Point) : View :=
  ((v.1.1,v.1.2 + (height k z - height k w) • EuclideanSpace.single k (1:ℝ)),v.2)

private def move (k : Axis) (v : View) (u : Space) (w z : Point) :=
  u + (z.2-w.2) + ((z.1-w.1)/v.2 - (height k z - height k w)) • EuclideanSpace.single k (1:ℝ)

private theorem recover (k : Axis) (v : View) (nz : v.2 ≠ 0) (u : Space) (z : Point) :
    let w := atPoint k v u
    atPoint k (shift k v w z) (move k v u w z) = z := by
  let w := atPoint k v u
  have read : (move k v u w z) k = u k + (z.1-w.1)/v.2 := by
    simp [move,height,apply_coord]
  have erase : plane k (EuclideanSpace.single k (1:ℝ)) = 0 := by simp [plane,coord]
  apply Prod.ext
  · change v.1.1 + v.2 * (move k v u w z) k = z.1
    rw [read,mul_add,mul_div_cancel₀ _ nz]
    change v.1.1 + (v.2 * u k + (z.1 - (v.1.1+v.2*u k))) = _
    ring
  change v.1.2 + (height k z - height k w) • EuclideanSpace.single k (1:ℝ) +
    plane k (move k v u w z) = z.2
  rw [move,map_add, map_add, map_smul,erase,smul_zero,add_zero]
  change v.1.2 + (height k z - height k w) • EuclideanSpace.single k (1:ℝ) +
    (plane k u + ((z.2-w.2) - (coord k (z.2-w.2)) • EuclideanSpace.single k (1:ℝ))) = z.2
  rw [map_sub]
  unfold height w
  simp only [atPoint]
  abel

theorem local_height (nz : v.2 ≠ 0) (root : atPoint k v u ∈ graph p q Q)
    (bij : Function.Bijective (fderiv ℝ (model p q Q k v) u)) :
    Coordinate (graph p q Q) (atPoint k v u) (height k) := by
  let w := atPoint k v u
  obtain ⟨f,_,_,_,unique⟩ := JetPersistence.persistence_unique_at
    (smooth k root.1 q Q) root.2 bij
  let g := fun z => (shift k v w z,move k v u w z)
  have cg : Continuous g := by
    unfold g shift move height
    fun_prop
  have lim : Tendsto g (𝓝 w) (𝓝 (v,u)) := by
    have eq : g w = (v,u) := by simp [g,move,shift]
    exact eq ▸ (cg.continuousAt (x := w))
  have near : ∀ᶠ z in 𝓝 w, z ∈ graph p q Q → atPoint k (g z).1 (f (g z).1) = z := by
    filter_upwards [lim.eventually unique] with z good mem
    have e : atPoint k (g z).1 (g z).2 = z := recover k v nz u z
    have zero : model p q Q k (g z).1 (g z).2 = 0 := by
      rw [model,e]
      exact mem.2
    rw [good.mp zero,e]
  refine ⟨continuous k,_,near,?_⟩
  intro a ha b hb eq
  have same : (g a).1 = (g b).1 := by simp only [g,shift,eq]
  exact (ha.2 ha.1).symm.trans (by rw [same]; exact hb.2 hb.1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCoord
