import Max.Hypotheses.PolyMax.Scratch.SignSpread.Physical
import Max.Hypotheses.Electrostatics.JetPersistence
import Mathlib.Topology.UnitInterval

/-! # Regular transport through a sign change

The test follows a root across the entire interval on which one
strength varies to its negative. Other strengths and all sites stay
fixed. The root may travel arbitrarily far. It must remain off every
site and regular even at zero strength. Local implicit uniqueness
and connectedness make the endpoint assignment injective.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Transport

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem smooth (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (Function.uncurry (field p)) (q,x) := by
  change ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × Space => field p z.1 z.2) (q,x)
  apply ContDiffAt.sum
  intro i _
  have str : ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × Space => z.1 i) (q,x) :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiffAt_fst
  exact (str.div ((contDiffAt_snd.dist ℝ contDiffAt_const (away i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i)))).smul (contDiffAt_snd.sub contDiffAt_const)

/-- Uniqueness for two families over a connected parameter space. -/
theorem rigid {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {w : T → Fin n → ℝ} (cw : Continuous w) {f g : T → Space}
    (cf : Continuous f) (cg : Continuous g) (reg : ∀ t, Nondegenerate p (w t) (f t))
    (root : ∀ t, Equilibrium p (w t) (g t)) {a : T} (same : f a = g a) : f = g := by
  have h : IsOpen {t | f t = g t} := by
    rw [isOpen_iff_mem_nhds]
    intro t eq
    change f t = g t at eq
    obtain ⟨φ,_,_,_,uniq⟩ := JetPersistence.persistence_unique_at
      (F := field p) (smooth (w t) (reg t).1.1) (reg t).1.2 (reg t).2
    have left := ((cw.prodMk cf).continuousAt (x := t)).eventually uniq
    rw [eq] at uniq
    have right := ((cw.prodMk cg).continuousAt (x := t)).eventually uniq
    filter_upwards [left,right] with s l r
    exact ((l.mp (reg s).1.2).symm.trans (r.mp (root s).2))
  have pair : IsClopen {t | f t = g t} := ⟨isClosed_eq cf cg,h⟩
  have all := (isClopen_iff.mp pair).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨a,same⟩)
  funext t
  exact show t ∈ {t | f t = g t} from all.symm ▸ Set.mem_univ t

def move (q : Fin n → ℝ) (i : Fin n) (t : unitInterval) :=
  Function.update q i ((1-2*(t : ℝ)) * q i)

theorem start (q : Fin n → ℝ) (i : Fin n) : move q i 0 = q := by
  simp [move]

theorem finish (q : Fin n → ℝ) (i : Fin n) :
    move q i 1 = Function.update q i (-q i) := by
  unfold move
  congr 1
  norm_num

theorem continuous (q : Fin n → ℝ) (i : Fin n) : Continuous (move q i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [move,Function.update_self]
    fun_prop
  simp only [move,Function.update_of_ne h]
  exact continuous_const

def Carries (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Prop :=
  ∃ f : unitInterval → Space, Continuous f ∧ f 0 = x ∧
    ∀ t, Nondegenerate p (move q i t) (f t)

theorem injection {i : Fin n} {S : Set Space} (h : ∀ x ∈ S, Carries p q i x) :
    ∃ f : S → Space, Function.Injective f ∧
      ∀ x, Nondegenerate p (Function.update q i (-q i)) (f x) := by
  choose g cont base reg using fun x : S => h x.val x.property
  refine ⟨fun x => g x 1,?_,fun x => ?_⟩
  · intro x y eq
    have same := rigid (continuous q i) (cont x) (cont y) (reg x)
      (fun t => (reg y t).1) (a := 1) eq
    exact Subtype.ext ((base x).symm.trans ((congrFun same 0).trans (base y)))
  rw [← finish]
  exact reg x 1

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Transport
