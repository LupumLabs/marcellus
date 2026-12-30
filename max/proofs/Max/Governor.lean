import Max.Generated.GovernorSource
import Max.Experiment.Windings

/-! The extracted controller stores the sum and difference of a driven
winding and a shorted winding. Their exact midpoint step is followed
by integer truncation toward zero. -/

namespace Max.Governor

open Aeneas Aeneas.Std Result WP
open MaxGovernorSource
open MaxGovernorSource.governor

set_option autoImplicit false

private theorem truncation (n d : ℤ) (hd : 0 < d) :
    (0 ≤ n.tdiv d ∧ n.tdiv d * d ≤ n) ∨ (n.tdiv d ≤ 0 ∧ n ≤ n.tdiv d * d) := by
  by_cases hn : 0 ≤ n
  · left
    exact ⟨Int.tdiv_nonneg hn hd.le, by simpa [hn] using Int.tdiv_mul_le n hd.ne'⟩
  · right
    have pos : 0 ≤ -n := by omega
    have nonneg := Int.tdiv_nonneg pos hd.le
    have bound := Int.tdiv_mul_le (-n) hd.ne'
    rw [Int.neg_tdiv] at nonneg
    simp only [if_pos pos, Nat.cast_zero, add_zero, Int.neg_tdiv, neg_mul] at bound
    exact ⟨by omega, by omega⟩

/-- The new action reads the two updated modes. -/
structure Transition (s : CoupledGovernor) (e : Impulse) (a : Action)
    (t : CoupledGovernor) : Prop where
  slow : t.slow.val = (3 * s.slow.val + e.val).tdiv 4
  fast : t.fast.val = (s.fast.val + e.val).tdiv 2
  mean : a.val = (t.slow.val + t.fast.val).tdiv 2

theorem initial : at_rest = ok ⟨0#i16, 0#i16⟩ := by rfl

private theorem narrow (x : I32) (h : -32768 ≤ x.val ∧ x.val ≤ 32767) :
    (IScalar.cast .I16 x).val = x.val := by
  have exactCast := IScalar.cast_inBounds_spec .I16 x (by
    simpa [I16.min_eq, I16.max_eq] using h)
  simpa only [lift, spec_ok] using exactCast

private theorem limits (x : I16) : -32768 ≤ x.val ∧ x.val ≤ 32767 := by scalar_tac

private theorem within {lo hi x d : ℤ} (hd : 0 < d) (hl : lo ≤ 0) (hu : 0 ≤ hi)
    (hx : lo * d ≤ x ∧ x ≤ hi * d) : lo ≤ x.tdiv d ∧ x.tdiv d ≤ hi := by
  rcases truncation x d hd with h | h
  · exact ⟨hl.trans h.1, le_of_mul_le_mul_right (h.2.trans hx.2) hd⟩
  · exact ⟨le_of_mul_le_mul_right (hx.1.trans h.2) hd, h.1.trans hu⟩

/-- The widened numerators fit and no narrowing cast wraps. -/
theorem total (s : CoupledGovernor) (e : Impulse) :
    MaxGovernorSource.step s e ⦃ p => Transition s e p.1 p.2 ⦄ := by
  unfold MaxGovernorSource.step CoupledGovernor.Insts.MaxGovernorGovernor.step
  simp only [lift, bind_tc_ok]
  step as ⟨triple, tv⟩
  step as ⟨ns, nsv⟩
  step as ⟨slow, sv⟩
  step as ⟨nf, nfv⟩
  step as ⟨fast, fv⟩
  simp only [tv, nsv, nfv, core.convert.num.FromI32I16.from_val_eq] at sv fv
  have h₁ := limits s.slow
  have h₂ := limits s.fast
  have he := limits e
  have hs : -32768 ≤ slow.val ∧ slow.val ≤ 32767 := by
    rw [sv]
    apply within (by decide) (by decide) (by decide)
    omega
  have hf : -32768 ≤ fast.val ∧ fast.val ≤ 32767 := by
    rw [fv]
    apply within (by decide) (by decide) (by decide)
    omega
  step as ⟨sum, sumv⟩
  step as ⟨mean, mv⟩
  have hm : -32768 ≤ mean.val ∧ mean.val ≤ 32767 := by
    rw [mv, sumv]
    apply within (by decide) (by decide) (by decide)
    omega
  exact ⟨(narrow slow hs).trans sv, (narrow fast hf).trans fv, by
    rw [narrow mean hm, mv, sumv, narrow slow hs, narrow fast hf]⟩

variable {s t : CoupledGovernor} {e : Impulse} {a : Action}

/-- A signed interval containing zero, both modes and the new reading is invariant. -/
theorem Transition.bounds (h : Transition s e a t) {l u : ℤ} (hl : l ≤ 0) (hu : 0 ≤ u)
    (hs : l ≤ s.slow.val ∧ s.slow.val ≤ u) (hf : l ≤ s.fast.val ∧ s.fast.val ≤ u)
    (he : l ≤ e.val ∧ e.val ≤ u) :
    (l ≤ t.slow.val ∧ t.slow.val ≤ u) ∧ (l ≤ t.fast.val ∧ t.fast.val ≤ u) ∧
      (l ≤ a.val ∧ a.val ≤ u) := by
  have slow : l ≤ t.slow.val ∧ t.slow.val ≤ u := by
    rw [h.slow]
    exact within (by decide) hl hu (by omega)
  have fast : l ≤ t.fast.val ∧ t.fast.val ≤ u := by
    rw [h.fast]
    exact within (by decide) hl hu (by omega)
  refine ⟨slow, fast, ?_⟩
  rw [h.mean]
  exact within (by decide) hl hu (by omega)

def peak (s : CoupledGovernor) : ℤ := max |s.slow.val| |s.fast.val|

theorem Transition.decay (h : Transition s (0#i16) a t) : 4 * peak t ≤ 3 * peak s := by
  have hs := h.slow
  have hf := h.fast
  change t.slow.val = (3 * s.slow.val + 0).tdiv 4 at hs
  change t.fast.val = (s.fast.val + 0).tdiv 2 at hf
  have left := truncation (3 * s.slow.val + 0) 4 (by decide)
  have right := truncation (s.fast.val + 0) 2 (by decide)
  unfold peak
  simp only [abs_eq_max_neg]
  omega

/-- Feed exactly n zero samples through the extracted Rust trait method. -/
def coast : ℕ → CoupledGovernor → Result CoupledGovernor
  | 0, s => ok s
  | n + 1, s => do
    let p ← MaxGovernorSource.step s (0#i16)
    coast n p.2

theorem contract (n : ℕ) (s : CoupledGovernor) :
    ∃ t, coast n s = ok t ∧ 4^n * peak t ≤ 3^n * peak s := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨⟨a, u⟩, start, h⟩ := spec_imp_exists (total s (0#i16))
    obtain ⟨t, rest, bound⟩ := ih u
    refine ⟨t, by simp only [coast, start, bind_tc_ok, rest], ?_⟩
    have one : 4 * peak u ≤ 3 * peak s := h.decay
    rw [pow_succ, pow_succ]
    linear_combination 4 * bound + (3:ℤ)^n * one

def rest : CoupledGovernor := ⟨0#i16, 0#i16⟩

/-- Even the most negative input has magnitude at most 32768. -/
theorem settles (s : CoupledGovernor) : coast 37 s = ok rest := by
  obtain ⟨⟨x, y⟩, run, bound⟩ := contract 37 s
  have hs := limits s.slow
  have hf := limits s.fast
  have start : peak s ≤ 32768 := by unfold peak; simp only [abs_eq_max_neg]; omega
  have last : peak ⟨x, y⟩ < 1 := by
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℤ) ≤ 4^37)
    exact bound.trans_lt ((mul_le_mul_of_nonneg_left start (by norm_num)).trans_lt (by norm_num))
  simp only [peak, abs_eq_max_neg] at last
  have hx : x = 0#i16 := IScalar.eq_of_val_eq (by change x.val = 0; omega)
  have hy : y = 0#i16 := IScalar.eq_of_val_eq (by change y.val = 0; omega)
  rw [run, hx, hy]
  rfl

theorem stationary : MaxGovernorSource.step rest (0#i16) = ok (0#i16, rest) := by
  generalize hs : rest = s
  obtain ⟨⟨a, ⟨p, q⟩⟩, run, h⟩ := spec_imp_exists (total s (0#i16))
  subst s
  obtain ⟨hp, hq, ha⟩ := h.bounds (l := 0) (u := 0) le_rfl le_rfl
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have px : p = 0#i16 := IScalar.eq_of_val_eq (le_antisymm hp.2 hp.1)
  have qx : q = 0#i16 := IScalar.eq_of_val_eq (le_antisymm hq.2 hq.1)
  have ax : a = 0#i16 := IScalar.eq_of_val_eq (le_antisymm ha.2 ha.1)
  rw [run, px, qx, ax]
  rfl

private theorem rounded_square (n d : ℤ) (hd : 0 < d) :
    ((n.tdiv d : ℤ) : ℚ)^2 ≤ ((n : ℚ) / d)^2 := by
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  rcases truncation n d hd with ⟨hx, h⟩ | ⟨hx, h⟩
  · exact pow_le_pow_left₀ (by exact_mod_cast hx)
      ((le_div_iff₀ pos).mpr (by exact_mod_cast h)) 2
  · have a : ((n.tdiv d : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hx
    have b : (n : ℚ) / d ≤ ((n.tdiv d : ℤ) : ℚ) :=
      (div_le_iff₀ pos).mpr (by exact_mod_cast h)
    simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr a) (neg_le_neg b) 2

open Max.Experiment.Coupled

/-- Sum and difference coordinates for two equal windings, L = 5 and M = 2. -/
def energy (x y : ℚ) : ℚ := (7*x^2 + 3*y^2)/4

def storageOf (s : CoupledGovernor) : ℚ := energy s.slow.val s.fast.val

def primary (s : CoupledGovernor) : ℚ := ((s.slow.val : ℚ) + s.fast.val)/2

def secondary (s : CoupledGovernor) : ℚ := ((s.slow.val : ℚ) - s.fast.val)/2

/-- The unrounded endpoint is the driven and shorted pair with R = 1 and dt = 2. -/
theorem reference (s : CoupledGovernor) (e : Impulse) :
    ∃ i j p q w z, update 5 5 2 1 1 2 (primary s) (secondary s) e.val 0 0 0 =
      ok ((i,p,w),(j,q,z)) ∧
      p+q = (3*(s.slow.val : ℚ) + e.val)/4 ∧
      p-q = ((s.fast.val : ℚ) + e.val)/2 ∧
      energy (p+q) (p-q) + 2*(i^2+j^2) = storageOf s + 2*(e.val : ℚ)*i := by
  have inductance : (0:ℚ) < 5 := by norm_num
  have det : (2:ℚ)^2 < 5*5 := by norm_num
  have r : (0:ℚ) < 1 := by norm_num
  have dt : (0:ℚ) < 2 := by norm_num
  obtain ⟨i,j,p,q,w,z,run,h⟩ := midpoint inductance inductance det r r dt
    (primary s) (secondary s) e.val 0 0 0
  obtain ⟨i',j',p',q',w',z',same,slow,fast⟩ := modes inductance det r dt
    (primary s) (secondary s) e.val 0 0 0
  rw [run] at same
  simp only [Result.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ := same
  refine ⟨_,_,_,_,_,_,run,?_,?_,?_⟩
  · unfold primary secondary at slow
    linarith only [slow]
  · unfold primary secondary at fast
    linarith only [fast]
  · have balance := h.balance
    unfold field primary secondary at balance
    unfold storageOf energy
    linear_combination balance

/-- Truncating the modes dissipates additional storage. Rounding the reported
action has no effect on the next state. The work uses the circuit midpoint. -/
theorem Transition.balance (h : Transition s e a t) :
    ∃ i j p q w z loss, update 5 5 2 1 1 2 (primary s) (secondary s) e.val 0 0 0 =
      ok ((i,p,w),(j,q,z)) ∧
      loss = energy (p+q) (p-q) - storageOf t ∧ 0 ≤ loss ∧
      storageOf t + 2*(i^2+j^2) + loss = storageOf s + 2*(e.val : ℚ)*i ∧
      ((e.val : ℚ)*i ≤ 0 → storageOf t ≤ storageOf s) := by
  obtain ⟨i,j,p,q,w,z,run,slow,fast,accounting⟩ := reference s e
  have safe : storageOf t ≤ energy (p+q) (p-q) := by
    have hs := rounded_square (3*s.slow.val + e.val) 4 (by decide)
    have hf := rounded_square (s.fast.val + e.val) 2 (by decide)
    push_cast at hs hf
    unfold storageOf energy
    rw [h.slow, h.fast, slow, fast]
    linarith only [hs, hf]
  refine ⟨i,j,p,q,w,z,_,run,rfl,sub_nonneg.mpr safe,?_,?_⟩
  · linarith only [accounting]
  · intro passive
    linarith only [safe, accounting, passive, sq_nonneg i, sq_nonneg j]

end Max.Governor

/-- info: 'Max.Governor.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.initial

/-- info: 'Max.Governor.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.total

/-- info: 'Max.Governor.Transition.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.Transition.bounds

/-- info: 'Max.Governor.Transition.decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.Transition.decay

/-- info: 'Max.Governor.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.contract

/-- info: 'Max.Governor.settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.settles

/-- info: 'Max.Governor.stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.stationary

/-- info: 'Max.Governor.reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.reference

/-- info: 'Max.Governor.Transition.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Governor.Transition.balance
