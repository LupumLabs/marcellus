import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeEnd

/-! # Distinct roots on a single array after simultaneous transfers

Keep the regular part of the actual zero graph for times in [0,1].
A certified compact connection between two regular ends fills a
component of that set. Other components may have singularities.
This proof imposes no single-donor restriction on the terminal array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchThrough

open Electrostatics SignSpread.EventModel Set Filter Topology
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine
open JointMixedSliceMap JointMixedEnds JointOrderCoord
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y z w : Space}
  {T : Finset Space} {k : Axis} {i j : Fin n}

def corridor (p : Fin n → Space) (q Q : Fin n → ℝ) :=
  {v : Point | v.1 ∈ Icc (0:ℝ) 1 ∧ v ∈ graph p q Q ∧ ∃ f, Coordinate (graph p q Q) v f}

def Reach (p : Fin n → Space) (q Q : Fin n → ℝ) (x z : Space) :=
  Nondegenerate p Q z ∧ ∃ K ⊆ corridor p q Q, IsCompact K ∧ IsConnected K ∧
    ((0:ℝ),x) ∈ K ∧ ((1:ℝ),z) ∈ K

theorem charts (p : Fin n → Space) (q Q : Fin n → ℝ) :
    ∀ v ∈ corridor p q Q, ∃ f, Coordinate (corridor p q Q) v f := by
  rintro v ⟨_,_,f,ct,U,hu,inj⟩
  refine ⟨f,ct,U,hu,inj.mono ?_⟩
  exact fun _ h => ⟨h.1.2.1,h.2⟩

theorem clock {t : ℝ} (reg : Nondegenerate p (load q Q t) x) :
    Coordinate (corridor p q Q) (t,x) Prod.fst := by
  obtain ⟨ct,U,hu,inj⟩ := JointMixedCoordinates.regular reg
  refine ⟨ct,U,hu,inj.mono ?_⟩
  exact fun _ h => ⟨⟨h.1.1,Or.inl h.1.2.1⟩,h.2⟩

theorem start (r : Ready p q) (Q : Fin n → ℝ) (eq : Equilibrium p q x) :
    Tip (corridor p q Q) (0,x) :=
  ⟨Prod.fst,clock (by simpa [load] using r.prepared.initial x eq),fun _ h => h.1.1⟩

theorem finish (q : Fin n → ℝ) (reg : Nondegenerate p Q z) : Tip (corridor p q Q) (1,z) := by
  obtain ⟨ct,U,hu,inj⟩ := clock (q := q) (Q := Q) (t := 1) (x := z) (by simpa [load] using reg)
  exact ⟨fun v => -v.1,⟨ct.neg,U,hu,fun _ a _ b e => inj a b (neg_injective e)⟩,
    fun _ h => neg_le_neg h.1.2⟩

theorem tips (r : Ready p q) (h : Reach p q Q x z) :
    let K := connectedComponentIn (corridor p q Q) (0,x)
    ((0:ℝ),x) ∈ K ∧ ((1:ℝ),z) ∈ K ∧ Tip (corridor p q Q) (0,x) ∧
      ∀ v ∈ K, Tip (corridor p q Q) v → v = (0,x) ∨ v = (1,z) := by
  obtain ⟨reg,K,sub,cp,cn,a,b⟩ := h
  have eq : Equilibrium p (load q Q 0) x := (sub a).2.1
  have init := start r Q (x := x) (by simpa [load] using eq)
  obtain ⟨e,only,_⟩ := pair (charts p q Q) (fun e => zero_ne_one (congrArg Prod.fst e))
    init (finish q reg) sub cp cn a b
  exact e ▸ And.intro a ⟨b,init,only⟩

theorem distinct (r : Ready p q) (h : Reach p q Q x z) (g : Reach p q Q y z) : x = y := by
  obtain ⟨_,hz,_,only⟩ := tips r h
  obtain ⟨hy,hw,t,_⟩ := tips r g
  have eq := (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hz).symm
  have e := (only _ (eq ▸ hy) t).resolve_right fun e => zero_ne_one (congrArg Prod.fst e)
  exact (congrArg Prod.snd e).symm

theorem unique (r : Ready p q) (h : Reach p q Q x z) (g : Reach p q Q x w) : z = w := by
  have e := ((tips r h).2.2.2 _ (tips r g).2.1 (finish q g.1)).resolve_left
    fun e => one_ne_zero (congrArg Prod.fst e)
  exact (congrArg Prod.snd e).symm

theorem inventory (r : Ready p q) (h : ∀ x ∈ T, ∃ z, Reach p q Q x z) :
    ∃ f : T → Space, Function.Injective f ∧ (∀ x, Nondegenerate p Q (f x)) ∧
      ∀ x z, Reach p q Q x.val z ↔ z = f x := by
  choose f ok using fun x : T => h x.val x.property
  refine ⟨f,?_,fun x => (ok x).1,fun x z => ⟨fun g => unique r g (ok x),
    fun e => e.symm ▸ ok x⟩⟩
  exact fun x y e => Subtype.ext (distinct r (ok x) (e.symm ▸ ok y))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchThrough
