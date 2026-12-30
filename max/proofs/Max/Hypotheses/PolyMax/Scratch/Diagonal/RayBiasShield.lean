import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasTrap

/-! # Uniform trapping over compact families of directions

The hemisphere radius may depend on direction. Compactness supplies
one charge neighborhood giving the prescribed spatial tolerance in
all directions of the family, without any critical-point separation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasShield

open Electrostatics SignSpread.FoldParameter Level RayBiasCurve RayBiasTrap
open RayDirection Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {d : Space} {r R : ℝ} {D : Set Space}

theorem joint {x : Space} (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ContinuousAt (fun z : (Fin n → ℝ) × Space => field p z.1 z.2) (q,x) := by
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  apply ContDiffAt.sum
  intro i _
  have num : ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × Space => z.1 i) (q,x) :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiffAt_fst
  exact (num.div ((contDiffAt_snd.dist ℝ contDiffAt_const (off i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))).smul (contDiffAt_snd.sub contDiffAt_const)

theorem variation {y : X} (off : ∀ i, y.2 ≠ p i) (q : Fin n → ℝ) (d : Space) :
    ContinuousAt (fun a : ((Fin n → ℝ) × Space) × X => force p a.1.1 a.1.2 a.2)
      ((q,d),y) := by
  have a : ContinuousAt (fun a : ((Fin n → ℝ) × Space) × X => (a.1.1,a.2.2))
      ((q,d),y) := continuousAt_fst.fst.prodMk continuousAt_snd.snd
  have b : ContinuousAt (fun a : ((Fin n → ℝ) × Space) × X => a.2.1 • a.1.2)
      ((q,d),y) := continuousAt_snd.fst.smul continuousAt_fst.snd
  exact ((joint off q).comp
    (f := fun a : ((Fin n → ℝ) × Space) × X => (a.1.1,a.2.2)) a).sub b

theorem stay (wall : blocked p q d r) (off : ∀ y ∈ shell r, ∀ i, y.2 ≠ p i) :
    ∀ᶠ t in 𝓝 (q,d), blocked p t.1 t.2 r := by
  have compact : IsCompact (shell r) :=
    (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_fst)
  let P (t : (Fin n → ℝ) × Space) (y : X) := force p t.1 t.2 y ≠ 0
  have h (y) (hy : y ∈ shell r) :
      ∀ᶠ a : ((Fin n → ℝ) × Space) × X in 𝓝 ((q,d),y), P a.1 a.2 :=
    (variation (off y hy) q d).eventually_ne (wall y hy)
  exact compact.eventually_forall_of_forall_eventually (P := P) h

def Reject (p : Fin n → Space) (q : Fin n → ℝ) (d : Space) :=
  ∀ᶠ y in 𝓝 (0 : X), force p q d y = 0 → 0 ≤ y.1 → y = 0

def Protected (p : Fin n → Space) (q : Fin n → ℝ) (d : Space) (R : ℝ) :=
  ∃ r, 0 < r ∧ r < 1 ∧ r < R ∧ blocked p q d r

theorem protect (off : ∀ i, (0:Space) ≠ p i) (base : Reject p q d) (pos : 0 < R) :
    ∀ᶠ t in 𝓝 (q,d), Protected p t.1 t.2 R := by
  have away : ∀ᶠ y in 𝓝 (0:X), ∀ i, y.2 ≠ p i :=
    eventually_all.mpr fun i => continuousAt_snd.eventually_ne (off i)
  obtain ⟨k,hk,h⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and base away)
  obtain ⟨r,rp,ro⟩ := exists_between (show 0 < min k (min 1 R) by positivity)
  obtain ⟨small,short,tight⟩ := (lt_min_iff.mp ro).imp_right lt_min_iff.mp
  have near (y) (hy : y ∈ shell r) : dist y 0 < k := (mem_sphere.mp hy.1).trans_lt small
  have wall : blocked p q d r := by
    intro y hy eq
    have zero := (h (near y hy)).1 eq hy.2
    have edge := mem_sphere.mp hy.1
    rw [zero,dist_self] at edge
    exact rp.ne edge
  filter_upwards [stay wall (fun y hy => (h (near y hy)).2)] with t ht
  exact ⟨r,rp,short,tight,ht⟩

theorem cap (off : ∀ i, (0:Space) ≠ p i) (compact : IsCompact D)
    (base : ∀ d ∈ D, Reject p q d) (pos : 0 < R) :
    ∀ᶠ u in 𝓝 q, ∀ d ∈ D, Protected p u d R :=
  compact.eventually_forall_of_forall_eventually (fun d hd => protect off (base d hd) pos)

theorem inside (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (j : Fin m) (start : z j = 0) (live : d ≠ 0) (safe : Protected p q d R) :
    ∃ x, Accessible d s x ∧ ‖x‖ < R := by
  obtain ⟨_,pos,short,le,wall⟩ := safe
  obtain ⟨x,hit,small⟩ := reach hp hq s j start live pos short wall
  exact ⟨x,hit,small.trans_lt le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasShield
