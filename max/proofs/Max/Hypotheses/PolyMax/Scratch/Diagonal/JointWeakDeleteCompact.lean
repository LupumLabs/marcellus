import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteEarliest

/-! # Compact control for the entire physical merge away from the endpoint

Before the donor reaches zero, all equilibria lie in a fixed compact
set disjoint from every pole. This is local in time and includes roots
born during the merge. A local test at every root then holds over the
whole nearby fiber.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCompact

open Electrostatics SignSpread Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteEnds

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {t : unitInterval} {y : Space} {c : ℝ}

theorem clearance (r : Ready p q) (d : Directed q i j) (lt : c < 1)
    (hy : y ∈ closure (zone p q (merge q i j) c)) (k : Fin n) : y ≠ p k := by
  rintro rfl
  apply outside r.prepared.inj _ hy
  have strict := mul_lt_of_lt_one_left (abs_pos.mpr (r.prepared.active i)) lt
  by_cases ki : k = i
  · subst k
    rw [tip,zero q d.ne,zero_sub,abs_neg]
    exact sub_pos.mpr strict
  by_cases kj : k = j
  · subst k
    rw [tip,at_target q d.ne,add_sub_cancel_left]
    exact sub_pos.mpr (strict.trans_le d.le)
  exact spectator ki kj (r.prepared.active k) c

theorem capture (r : Ready p q) (d : Directed q i j) (lt : t.val < c)
    (eq : Equilibrium p (w q (merge q i j) t) y) :
    y ∈ zone p q (merge q i j) c := by
  have F := eq.2
  rw [w,JointWeakDeleteSpine.field_load,JointWeakDeleteTrace.travel] at F
  refine ⟨eq.1,sub_neg.mpr ?_⟩
  have h := congrArg norm (eq_neg_of_add_eq_zero_left F)
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1] at h
  exact h.trans_lt (mul_lt_mul_of_pos_right lt
    (norm_pos_iff.mpr (live r.prepared.inj d.ne (r.prepared.active i) eq.1)))

theorem transfer (r : Ready p q) (d : Directed q i j) (last : t < 1)
    {P : unitInterval × Space → Prop}
    (local_test : ∀ z, Equilibrium p (w q (merge q i j) t) z →
      ∀ᶠ a : unitInterval × Space in 𝓝 (t,z),
        Equilibrium p (w q (merge q i j) a.1) a.2 → P a) :
    ∀ᶠ s in 𝓝 t, ∀ z, Equilibrium p (w q (merge q i j) s) z → P (s,z) := by
  obtain ⟨c,lo,hi⟩ := exists_between (show t.val < 1 from last)
  let Q := merge q i j
  have uniform : ∀ᶠ s in 𝓝 t, ∀ z ∈ closure (zone p q Q c),
      Equilibrium p (w q Q s) z → P (s,z) := by
    apply (bounded p r.net (net q i j) c).eventually_forall_of_forall_eventually
    intro z hz
    by_cases h : Equilibrium p (w q Q t) z
    · exact local_test z h
    have off := clearance r d hi hz
    have nz : field p (w q Q t) z ≠ 0 := fun e => h ⟨off,e⟩
    have ct : Continuous (fun a : unitInterval × Space => (w q Q a.1,a.2)) :=
      ((cont q Q).comp continuous_fst).prodMk continuous_snd
    have far := (Transport.smooth (w q Q t) off).continuousAt.eventually_ne nz
    have base : Tendsto (fun a : unitInterval × Space => (w q Q a.1,a.2))
        (𝓝 (t,z)) (𝓝 (w q Q t,z)) := ct.continuousAt
    filter_upwards [base.eventually far] with a away root
    exact (away root.2).elim
  filter_upwards [uniform,continuous_subtype_val.continuousAt.eventually (gt_mem_nhds lo)]
    with s test small z hz
  exact test z (subset_closure (capture r d small hz)) hz

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCompact
