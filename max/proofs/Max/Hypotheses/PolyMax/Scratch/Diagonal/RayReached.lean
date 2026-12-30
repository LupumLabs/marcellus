import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBudget

/-! # Charging only reachable critical positions

The physical set of terminal positions reached from the fixed sample is
Borel. No quantification over a possibly nonmeasurable choice of paths is
needed. The weighted integral over this set already dominates the sample
deficit for every normalized distribution on directions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayReached

open Electrostatics Level RaySurface RayAtlas RayAngle RayIntegral RayBudget
open RayDirection Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {x : Space} {a : Plane} {w : Plane → ℝ≥0∞}

/-- Membership refers to an actual regular component from one initial equilibrium. -/
def ends (s : Sample p q 0 z) :=
  {x ∈ Domain p q | Accessible (dir (bearing p q x)) s x}

theorem sub (s : Sample p q 0 z) : ends s ⊆ Domain p q := fun _ h => h.1

theorem iff (s : Sample p q 0 z) :
    x ∈ ends s ↔ x ∈ Domain p q ∧
      ∃ j, ((1:unitInterval),x) ∈ closure (RayTrace.route p q (z j) (field p q x)) := by
  constructor
  · rintro ⟨hx,_,_,j,t,ht,h⟩
    exact ⟨hx,j,RayScale.normalized s j ht.1 h⟩
  rintro ⟨hx,j,lim⟩
  exact ⟨hx,RayScale.extend s j hx.1 _ hx.2 (recover hx.2.ne') lim⟩

theorem field_measurable (p : Fin n → Space) (q : Fin n → ℝ) :
    Measurable (field p q) := by
  unfold field weight
  fun_prop

theorem measurable (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) : MeasurableSet (ends s) := by
  let f (x : Space) := (field p q x,(1:unitInterval),x)
  have mf : Measurable f :=
    (field_measurable p q).prodMk (measurable_const.prodMk measurable_id)
  have eq : ends s = Domain p q ∩
      ⋃ j, f ⁻¹' {u : Space × RayTube.Point | u.2 ∈ closure (RayTrace.route p q (z j) u.1)} := by
    ext x
    simp only [mem_inter_iff,mem_iUnion,mem_preimage,mem_setOf_eq,iff]
    rfl
  rw [eq]
  exact (domain_measurable hp hq).inter
    (MeasurableSet.iUnion fun j => (RayTrace.measurable (s.reg j)).preimage mf)

theorem fiber (s : Sample p q 0 z) :
    x ∈ ends s ∧ bearing p q x = a ↔ Accessible (dir a) s x := by
  constructor
  · rintro ⟨⟨_,h⟩,rfl⟩
    exact h
  intro h
  have on := position.mp (on_ray h)
  have eq : bearing p q x = a := on.2
  exact ⟨⟨on.1,eq.symm ▸ h⟩,eq⟩

theorem charts (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (s : Sample p q 0 z) : Nonempty (Atlas (ends s)) := by
  obtain ⟨A⟩ := exists_atlas hp hq i
  exact ⟨trim A (sub s) (measurable hp hq s)⟩

theorem charge (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (s : Sample p q 0 z) (A : Atlas (ends s))
    (hw : Measurable w) (unit : ∫⁻ a, w a = 1) :
    (m : ℝ≥0∞) ≤ n + 2 * area A (bearing p q) w :=
  RayBudget.charge A (sub s) (lower hp hq i s fun _ _ h => ((fiber s).mpr h).1) hw unit

theorem actual (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (s : Sample p q 0 z) (A : Atlas (ends s)) :
    (m : ℝ≥0∞) ≤ n + 2 * area A (bearing p q) window :=
  charge hp hq i s A RayBudget.measurable RayBudget.unit

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayReached
