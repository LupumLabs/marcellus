import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOrder

/-! # A single graph over the axial projection

Fix the whole witness before choosing any observation. On the closed
annulus, every position with field parallel to the bearing is recovered
from its axial projection with Lipschitz constant two. The same graph
contains all equilibria and all target magnitudes, of either sign.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionGraph

open Electrostatics RaySurface RayAngle JointTailPlane JointTailChord
open RayPruneSectionWide Set
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- One physical frame, including the reference observation and the
fixed subset of inner labels. -/
structure Frame (p : Fin n → Space) (q : Fin n → ℝ) where
  c : Space
  s : Finset (Fin n)
  x : Space
  e : Space
  a : Plane
  L : ℕ
  K : ℕ
  lay : RaySplit.Layout p x c s
  here : Wide p q c s (bits L K) (dist x c)
  test : Chart p q x e a L K

variable (f : Frame p q) {y z : Space} {u v t : ℝ}

def region := {y : Space | Wide p q f.c f.s (bits f.L f.K) (dist y f.c)}

def line := JointTailSection.fiber p q (region f) f.a

def axial (y : Space) := ⟪f.e,y⟫

def domain := axial f '' line f

def location : ℝ → Space := Function.invFunOn (axial f) (line f)

def height (u : ℝ) := field p q (location f u) 0

theorem off (hy : y ∈ region f) : ∀ i, y ≠ p i :=
  fun i => RayPruneSectionRadii.off hy.rp (RayPruneSectionWide.split hy i)
    (Metric.mem_sphere.mpr rfl)

theorem ray (hy : y ∈ line f) : field p q y = field p q y 0 • dir f.a := by
  obtain ⟨_,r,h⟩ := hy
  change r • dir f.a = field p q y at h
  rw [← h,PiLp.smul_apply,smul_eq_mul,show dir f.a 0 = 1 from rfl,mul_one]

theorem chord (hy : y ∈ line f) (hz : z ∈ line f) :
    dist y z ≤ 2 * dist (axial f y) (axial f z) := by
  rw [dist_comm (axial f y),Real.dist_eq]
  exact RayPruneSectionOrder.lower f.test f.lay f.here hy.1 hz.1
    (t := field p q z 0 - field p q y 0) (by rw [sub_smul,← ray f hy,← ray f hz])

theorem unique : InjOn (axial f) (line f) := by
  intro y hy z hz h
  have b := chord f hy hz
  rw [h,dist_self,mul_zero] at b
  exact dist_le_zero.mp b

theorem recover (hy : y ∈ line f) : location f (axial f y) = y :=
  (unique f).leftInvOn_invFunOn hy

theorem point (hu : u ∈ domain f) : location f u ∈ line f ∧ axial f (location f u) = u := by
  obtain ⟨y,hy,rfl⟩ := hu
  rw [recover f hy]
  exact ⟨hy,rfl⟩

theorem lipschitz (hu : u ∈ domain f) (hv : v ∈ domain f) :
    dist (location f u) (location f v) ≤ 2 * dist u v := by
  have h := chord f (point f hu).1 (point f hv).1
  rwa [(point f hu).2,(point f hv).2] at h

theorem exact_height (hu : u ∈ domain f) :
    field p q (location f u) = height f u • dir f.a := ray f (point f hu).1

theorem correspondence (t : ℝ) :
    BijOn (axial f) {y ∈ region f | field p q y = t • dir f.a}
      {u ∈ domain f | height f u = t} := by
  have sub : {y ∈ region f | field p q y = t • dir f.a} ⊆ line f :=
    fun _ h => ⟨h.1,t,h.2.symm⟩
  refine ⟨?_,(unique f).mono sub,?_⟩
  · intro y hy
    refine ⟨mem_image_of_mem _ (sub hy),?_⟩
    rw [height,recover f (sub hy),hy.2,PiLp.smul_apply,smul_eq_mul,
      show dir f.a 0 = 1 from rfl,mul_one]
  rintro u ⟨hu,eq⟩
  exact ⟨location f u,⟨(point f hu).1.1,by rw [exact_height f hu,eq]⟩,(point f hu).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionGraph
