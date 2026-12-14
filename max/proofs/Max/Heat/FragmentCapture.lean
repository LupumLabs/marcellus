import Max.Generated.FragmentSource
import Max.Heat.HarmonicLiftFragmentExact

/-!
# Refinement of the four-height prefix planner

The triangular scan returns two adjacent bounds. All offsets in the
decision use addition, including the island tests at small heights.
-/

namespace Max.FragmentCapture

open Aeneas Aeneas.Std Result WP MaxFragmentSource.fragment
open TreeLies FragmentPlan

set_option autoImplicit false

def suffix : FragmentQuery → List Bool
  | .Ancestor => []
  | .Sibling => [true]
  | .HalfSibling => [true,false]

private theorem unroll (m d b : U64) :
    plan_fragment_loop m d b = (do
      let v ← plan_fragment_loop.body m d b
      match v with
      | .done r => ok r
      | .cont (d', b') => plan_fragment_loop m d' b') := by
  rw [plan_fragment_loop, loop.eq_1]
  simp only
  cases plan_fragment_loop.body m d b with
  | ok flow => cases flow <;> rfl
  | _ => rfl

private theorem scan (m d b : U64) (small : m.val ≤ U32.max) (pos : 0 < d.val)
    (le : d.val ≤ m.val) (eq : b.val = capacity d.val) (lt : b.val < m.val) :
    ∃ x y, plan_fragment_loop m d b = ok (x,y) ∧ 0 < x.val ∧ x.val ≤ m.val ∧
      y.val = capacity x.val ∧ y.val < m.val ∧ m.val ≤ capacity (x.val+1) := by
  obtain ⟨i, add, iv⟩ := spec_imp_exists (U64.add_spec (x := b) (y := d) (by scalar_tac))
  rw [unroll]
  simp only [plan_fragment_loop.body, add, bind_tc_ok, UScalar.lt_equiv]
  split
  · obtain ⟨j, inc, jv⟩ := spec_imp_exists (U64.add_spec (x := d) (y := 1#u64) (by scalar_tac))
    change j.val = d.val + 1 at jv
    simp only [inc, bind_tc_ok]
    exact scan m j i small (by omega) (by omega) (by rw [iv,eq,jv,capacity]) (by omega)
  exact ⟨d,b,rfl,pos,le,eq,lt,by rw [capacity, ← eq]; omega⟩
termination_by m.val - b.val
decreasing_by omega

/-- Every malformed input returns the explicit absence of a plan. -/
theorem invalid (m r s a : U32) (bad : ¬ (s.val < a.val ∧ a.val < r.val ∧ r.val ≤ m.val)) :
    plan_fragment m r s a = ok none := by
  simp only [plan_fragment, ge_iff_le, gt_iff_lt, UScalar.le_equiv, UScalar.lt_equiv]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  exact False.elim (bad ⟨by omega, by omega, by omega⟩)

private theorem choice {m r s a e k : ℕ} {q : FragmentQuery}
    (ar : a < r) (pos : 2 ≤ e) (prev : capacity (e-1) < m)
    (plan : Plan m r s a e k (suffix q))
    (fallback : k = r+e → m+2 ≤ r+e → ¬ saves m r s a e) :
    Plan m r s a e k (suffix q) ∧ k = budget m r s a e := by
  refine ⟨plan,?_⟩
  have step : capacity (e-1) = capacity (e-2)+(e-2) := by
    conv => lhs; rw [show e-1 = e-2+1 by omega, capacity]
  unfold budget
  split
  · rename_i yes
    by_cases gap : m+2 ≤ r+e
    · have ne : k ≠ r+e := fun h => fallback h gap yes
      generalize suffix q = p at plan
      cases plan <;> omega
    generalize suffix q = p at plan
    cases plan <;> omega
  rename_i no
  simp only [saves] at no
  generalize suffix q = p at plan
  cases plan <;> split at no <;> omega

set_option maxHeartbeats 1600000 in
/-- Every strict tuple returns a valid plan with the closed-form budget.
The two adjacent capacity inequalities characterize the least overhead. -/
theorem valid (m r s a : U32) (sa : s.val < a.val) (ar : a.val < r.val) (rm : r.val ≤ m.val) :
    ∃ (k : U64) (q : FragmentQuery) (e : ℕ), plan_fragment m r s a = ok (some (k,q)) ∧
      capacity (e-1) < m.val ∧ m.val ≤ capacity e ∧
      Plan m.val r.val s.val a.val e k.val (suffix q) ∧
      k.val = budget m.val r.val s.val a.val e := by
  let widen := core.convert.num.FromU64U32.from
  have val (x : U32) : (widen x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
  obtain ⟨d,b,run,pos,le,eq,lt,room⟩ := scan (widen m) 1#u64 0#u64
    (by rw [val]; scalar_tac) (by decide) (by rw [val]; change 1 ≤ _; omega) rfl
    (by rw [val]; change 0 < _; omega)
  rw [val] at le lt room
  obtain ⟨e,inc,ev⟩ := spec_imp_exists (U64.add_spec (x := d) (y := 1#u64) (by scalar_tac))
  change e.val = d.val + 1 at ev
  have bound (x : U32) : (widen x).val ≤ U32.max := by rw [val]; scalar_tac
  have mb := bound m
  have rb := bound r
  have ab := bound a
  have sb := bound s
  obtain ⟨u,upper,uv⟩ := spec_imp_exists (U64.add_spec (x := widen r) (y := e) (by scalar_tac))
  obtain ⟨i,one,iv⟩ := spec_imp_exists (U64.add_spec (x := widen m) (y := 1#u64) (by scalar_tac))
  obtain ⟨l,lower,lv⟩ := spec_imp_exists (U64.add_spec (x := widen r) (y := d) (by scalar_tac))
  obtain ⟨j,ae,jv⟩ := spec_imp_exists (U64.add_spec (x := widen a) (y := e) (by scalar_tac))
  obtain ⟨t,two,tv⟩ := spec_imp_exists (U64.add_spec (x := widen m) (y := 2#u64) (by scalar_tac))
  obtain ⟨f,four,fv⟩ := spec_imp_exists (U64.add_spec (x := widen m) (y := 4#u64) (by scalar_tac))
  obtain ⟨g,three,gv⟩ := spec_imp_exists (U64.add_spec (x := widen m) (y := 3#u64) (by scalar_tac))
  obtain ⟨h,be,hv⟩ := spec_imp_exists (U64.add_spec (x := b) (y := e) (by scalar_tac))
  obtain ⟨x,se,xv⟩ := spec_imp_exists (U64.add_spec (x := widen s) (y := e) (by scalar_tac))
  obtain ⟨y,s2,yv⟩ := spec_imp_exists (U64.add_spec (x := widen s) (y := 2#u64) (by scalar_tac))
  obtain ⟨z,a1,zv⟩ := spec_imp_exists (U64.add_spec (x := widen a) (y := 1#u64) (by scalar_tac))
  simp only [plan_fragment, ge_iff_le, gt_iff_lt, UScalar.le_equiv, UScalar.lt_equiv,
    not_le.mpr sa, not_le.mpr ar, not_lt.mpr rm, if_false, lift, bind_tc_ok, ← show
      widen = core.convert.num.FromU64U32.from from rfl, run, Aeneas.Std.uncurry, inc, upper, one, lower, ae,
    two, four, three, be, se, s2, a1, UScalar.eq_equiv, val]
  simp only [val, uv, iv, jv, tv, fv, gv, hv, xv, yv, zv, ev,
    show (1#u64).val = 1 from rfl, show (2#u64).val = 2 from rfl,
    show (3#u64).val = 3 from rfl, show (4#u64).val = 4 from rfl]
  rw [val] at iv lv uv
  change i.val = m.val + 1 at iv
  have prev : capacity (d.val+1-1) < m.val := by simpa [← eq] using lt
  have edge : b.val = capacity (d.val+1-2)+(d.val+1-2) := by
    rw [eq]
    conv => lhs; rw [show d.val = d.val+1-2+1 by omega, capacity]
  split_ifs <;> refine ⟨_,_,d.val+1,rfl,prev,room,?_⟩
  all_goals apply choice ar (by omega) prev
  all_goals
    first
    | intro _ _; simp only [saves, Nat.add_sub_cancel, ← eq]; split <;> omega
    | rw [iv]; exact .low (by omega)
    | rw [uv,ev]; exact .fill (by omega)
    | rw [show l.val = r.val-1+(d.val+1) by omega]
      have beq : capacity (d.val+1-1) = b.val := eq.symm
      simp only [suffix]
      first
      | exact .localize (by omega) (by omega) (by omega) (by omega) (by omega)
      | exact .halve (by omega) (by omega) (by omega) (by omega)
      | exact .peel (by omega) (by omega)

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftFragment

/-- The Rust count is optimal against all probes. Its suffix names a legal
first move whose two continuations each fit in the remaining budget. -/
theorem optimal {Q : Type*} {ask : Q → Word → Prop} (m r s a : U32)
    (model : Represented ask m.val) (sel : Selects ask m.val)
    (sa : s.val < a.val) (ar : a.val < r.val) (rm : r.val ≤ m.val) :
    ∃ (k : U64) (q : FragmentQuery), plan_fragment m r s a = ok (some (k,q)) ∧
      (∀ n u, Wins ask n u (weight m.val r.val s.val a.val) ↔ k.val + u ≤ n) ∧
      HarmonicLiftHalving.First ask m.val (k.val-1) (weight m.val r.val s.val a.val)
        (spine m.val r.val ++ suffix q) := by
  obtain ⟨k,q,e,run,prev,room,plan,cost⟩ := valid m r s a sa ar rm
  refine ⟨k,q,run,?_,?_⟩
  · intro n u
    rw [cost, with_erasures model sel sa ar rm prev room u]
  exact HarmonicLiftFragment.first sel sa ar rm prev room plan (cap _ _ _ _)
    (fun x => (full _ _ _ _ x).mp) (fun x => (heavy sa ar rm x).mp)

open HarmonicLiftRobust HarmonicLiftExterior

/-- A returned plan certifies both the exact physical experiment budget
and the first bounded divider, without a separate validation premise. -/
theorem bounded_ports {m r s a : U32} {k : U64} {q : FragmentQuery}
    (run : plan_fragment m r s a = ok (some (k,q))) :
    (∀ n u, Wins (bounded m.val) n u (weight m.val r.val s.val a.val) ↔ k.val + u ≤ n) ∧
    HarmonicLiftHalving.First (bounded m.val) m.val (k.val-1) (weight m.val r.val s.val a.val)
      (spine m.val r.val ++ suffix q) := by
  by_cases shape : s.val < a.val ∧ a.val < r.val ∧ r.val ≤ m.val
  · obtain ⟨_,_,eq,spec⟩ := optimal m r s a (fun d => divider_drive m.val d.val)
      (bounded_selects _) shape.1 shape.2.1 shape.2.2
    rw [run] at eq
    cases eq
    exact spec
  rw [invalid m r s a shape] at run
  cases run

end Max.FragmentCapture
