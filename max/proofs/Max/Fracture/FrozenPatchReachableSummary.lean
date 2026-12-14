import Max.Heat.CurrentCertificate
import Max.Remeshing.RemeshingPhaseCertificate
import Max.Whitney.WhitneyJumpKernelTransport
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde

/-! # Observable state of a frozen parallel patch under a declared material update

Every face sees the same oriented terminal drop. A probe reads current, Ohmic heat
and signed mechanical work without modifying the state. Between probes the declared
zero-drop test multiplies each conductance by `1 - e²/2` while holding its signed
motional voltage `e` fixed. This file treats this specific law as input.

Through update count `h`, the observations are equivalent to the ordinary moments
of the *signed* drive through order `2*h+2`. A finite support gives an exact
stopping criterion. The rank counts independent rational linear measurements.
-/

namespace Max.FrozenPatchReachableSummary

open scoped BigOperators
set_option autoImplicit false

section Model

variable {ι κ : Type*}

def moment [Fintype ι] (e g : ι → ℚ) (k : ℕ) : ℚ := ∑ i, g i * e i ^ k

/-- Conductance update at zero terminal voltage, between successive probes. -/
def step (e g : ι → ℚ) : ι → ℚ := fun i => g i * (1 - e i ^ 2 / 2)

def evolve (e g : ι → ℚ) : ℕ → (ι → ℚ)
  | 0 => g
  | n + 1 => evolve e (step e g) n

theorem evolve_apply (e g : ι → ℚ) (n : ℕ) (i : ι) :
    evolve e g n i = g i * (1 - e i ^ 2 / 2) ^ n := by
  induction n generalizing g with
  | zero => simp [evolve]
  | succ n ih => rw [evolve, ih]; simp only [step, pow_succ]; ring

theorem positive_evolve (e g : ι → ℚ) (hp : ∀ i, 0 < g i) (safe : ∀ i, e i ^ 2 < 2)
    (n : ℕ) (i : ι) : 0 < evolve e g n i := by
  rw [evolve_apply]
  exact mul_pos (hp i) (pow_pos (by linarith only [safe i]) _)

structure Reading where
  current : ℚ
  heat : ℚ
  work : ℚ
  deriving DecidableEq

variable [Fintype ι] [Fintype κ]

def read (e g : ι → ℚ) (v : ℚ) : Reading :=
  ⟨moment e g 0 * v + moment e g 1,
   moment e g 0 * v ^ 2 + 2 * moment e g 1 * v + moment e g 2,
   -moment e g 1 * v - moment e g 2⟩

theorem read_faces (e g : ι → ℚ) (v : ℚ) :
    read e g v = ⟨∑ i, g i * (v + e i), ∑ i, g i * (v + e i) ^ 2,
      ∑ i, -(e i * (g i * (v + e i)))⟩ := by
  unfold read moment
  simp only [pow_zero, mul_one, pow_one, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem moment_step (e g : ι → ℚ) (k : ℕ) :
    moment e (step e g) k = moment e g k - moment e g (k+2) / 2 := by
  simp only [moment, step, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pow_add]
  ring

/-- Three scalar heat readings recover all signed outputs at every common drop. -/
theorem three_heats_iff (e g : ι → ℚ) (f u : κ → ℚ) :
    ((read e g (-1)).heat = (read f u (-1)).heat ∧
     (read e g 0).heat = (read f u 0).heat ∧ (read e g 1).heat = (read f u 1).heat) ↔
      ∀ k ≤ 2, moment e g k = moment f u k := by
  constructor
  · rintro ⟨hm, hz, hp⟩
    simp only [read] at hm hz hp
    intro k hk
    interval_cases k <;> linarith
  · intro h
    simp only [read, h 0 (by decide), h 1 (by decide), h 2 (by decide), and_self]

theorem frozen_iff (e g : ι → ℚ) (f u : κ → ℚ) :
    (∀ v, read e g v = read f u v) ↔ ∀ k ≤ 2, moment e g k = moment f u k := by
  constructor
  · intro h
    exact (three_heats_iff ..).mp ⟨congrArg Reading.heat (h (-1)),
      congrArg Reading.heat (h 0), congrArg Reading.heat (h 1)⟩
  · intro h v
    simp only [read, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

/-- Queries at every time through the stated endpoint include the initial and final time. -/
def Through (e g : ι → ℚ) (f u : κ → ℚ) (h : ℕ) : Prop :=
  ∀ n ≤ h, ∀ v, read e (evolve e g n) v = read f (evolve f u n) v

private theorem through_succ (e g : ι → ℚ) (f u : κ → ℚ) (h : ℕ) :
    Through e g f u (h+1) ↔ (∀ v, read e g v = read f u v) ∧
      Through e (step e g) f (step f u) h := by
  constructor
  · intro hobs
    exact ⟨hobs 0 (by omega), fun n hn => hobs (n+1) (by omega)⟩
  · rintro ⟨hz, hs⟩ (_ | n) hn
    · exact hz
    · exact hs n (by omega)

/-- Finite histories of full terminal experiments have an exact signed-moment normal form,
including histories whose face counts, positive conductances or signed supports differ. -/
theorem through_iff_moments (e g : ι → ℚ) (f u : κ → ℚ) (h : ℕ) :
    Through e g f u h ↔ ∀ k ≤ 2*h+2, moment e g k = moment f u k := by
  induction h generalizing g u with
  | zero => simp [Through, evolve, frozen_iff]
  | succ h ih =>
    rw [through_succ, frozen_iff, ih]
    constructor
    · rintro ⟨base, next⟩ k
      induction k using Nat.strong_induction_on with
      | h k prev =>
        intro hk
        by_cases low : k ≤ 2
        · exact base k low
        · let j := k-2
          have lowj : j < k := by dsimp [j]; omega
          have hj := prev j lowj (by omega)
          have hn := next j (by dsimp [j]; omega)
          rw [moment_step, moment_step, show j+2=k by dsimp [j]; omega, hj] at hn
          linarith
    · intro all
      refine ⟨fun k hk => all k (by omega), fun k hk => ?_⟩
      rw [moment_step, moment_step, all k (by omega), all (k+2) (by omega)]

end Model

section Support

/-- The columns are fixed, distinct *oriented* drive classes after adding the
conductances of faces with the same drive. Rows start at order zero. -/
def momentMatrix {m : ℕ} (e : Fin m → ℚ) (rows : ℕ) : Matrix (Fin rows) (Fin m) ℚ :=
  fun k i => e i ^ (k : ℕ)

theorem momentMatrix_apply {m r : ℕ} (e g : Fin m → ℚ) (k : Fin r) :
    (momentMatrix e r).mulVecLin g k = moment e g k := by
  change (∑ i, e i ^ (k : ℕ) * g i) = ∑ i, g i * e i ^ (k : ℕ)
  simp_rw [mul_comm]

/-- Sharp number of independent rational linear statistics, including an empty patch. -/
theorem momentMatrix_rank {m : ℕ} (e : Fin m → ℚ) (inj : Function.Injective e) (r : ℕ) :
    (momentMatrix e r).rank = min m r := by
  let d := min m r
  let col : Fin d → Fin m := Fin.castLE (min_le_left m r)
  let row : Fin d → Fin r := Fin.castLE (min_le_right m r)
  have ic : Function.Injective col := fun _ _ h => Fin.ext (congrArg (fun j : Fin m => j.val) h)
  have minor : ((momentMatrix e r).submatrix row col) =
      (Matrix.vandermonde (e ∘ col)).transpose := rfl
  have unit : IsUnit (Matrix.vandermonde (e ∘ col)).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero,
      Matrix.det_vandermonde_ne_zero_iff]
    exact inj.comp ic
  have low := (momentMatrix e r).rank_submatrix_le row col
  rw [minor, Matrix.rank_of_isUnit _ unit, Fintype.card_fin] at low
  exact le_antisymm (le_min (Matrix.rank_le_width _) (Matrix.rank_le_height _)) low

theorem moments_surjective {m r : ℕ} (e : Fin m → ℚ) (inj : Function.Injective e)
    (short : r ≤ m) : Function.Surjective (momentMatrix e r).mulVecLin := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  exact (momentMatrix_rank e inj r).trans (min_eq_right short)

/-- Any rational hidden direction is a difference of *strictly positive* admissible
conductances on the very same signed support. -/
theorem positive_difference {m : ℕ} (w : Fin m → ℚ) :
    ∃ g u : Fin m → ℚ, (∀ i, 0 < g i) ∧ (∀ i, 0 < u i) ∧ ∀ i, g i-u i=w i := by
  refine ⟨fun i => |w i|+1+w i, fun i => |w i|+1, ?_, ?_, ?_⟩
  · intro i
    linarith only [neg_le_abs (w i)]
  · intro i
    positivity
  · intro i
    ring

theorem moment_sub {m : ℕ} (e g u : Fin m → ℚ) (k : ℕ) :
    moment e (g-u) k = moment e g k - moment e u k := by
  simp only [moment, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- A sufficiently long prefix determines the labeled class totals, hence every
future probe. Repeated signed drives are first combined on their common class. -/
theorem identify_of_support {m h : ℕ} (e g u : Fin m → ℚ) (inj : Function.Injective e)
    (within : m ≤ 2*h+3) : Through e g e u h ↔ g = u := by
  refine ⟨fun observed => ?_, fun same => by subst u; intro n hn v; rfl⟩
  have agree := (through_iff_moments ..).mp observed
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
  intro j
  change moment e (g-u) (j : ℕ) = 0
  rw [moment_sub, agree j (by have := j.isLt; omega), sub_self]

/-- On every fixed sufficiently large support, two positive patches agree through
the given horizon and differ by exactly one in the next unretained signed moment.
An arbitrary decoder of their complete prefixes receives identical inputs. -/
theorem hidden_next_moment {m h : ℕ} (e : Fin m → ℚ) (inj : Function.Injective e)
    (large : 2*h+3 < m) :
    ∃ g u : Fin m → ℚ, (∀ i, 0 < g i) ∧ (∀ i, 0 < u i) ∧ Through e g e u h ∧
      moment e g (2*h+3) - moment e u (2*h+3) = 1 := by
  let y : Fin (2*h+4) → ℚ := fun j => if (j : ℕ) = 2*h+3 then 1 else 0
  obtain ⟨w, hw⟩ := moments_surjective e inj (show 2*h+4 ≤ m by omega) y
  obtain ⟨g,u,hg,hu,hd⟩ := positive_difference w
  have diff : g-u=w := funext hd
  have target (k : ℕ) (hk : k < 2*h+4) :
      moment e g k - moment e u k = if k=2*h+3 then 1 else 0 := by
    rw [← moment_sub, diff, ← momentMatrix_apply e w (⟨k,hk⟩ : Fin (2*h+4))]
    exact congrFun hw ⟨k,hk⟩
  refine ⟨g,u,hg,hu,(through_iff_moments ..).mpr ?_, ?_⟩
  · intro k hk
    exact sub_eq_zero.mp (by simpa [show k ≠ 2*h+3 by omega] using target k (by omega))
  · simpa using target (2*h+3) (by omega)

/-- The positive histories distinguish exactly the same hidden linear directions
as unconstrained differences. A decoder of a linear capture may itself be arbitrary. -/
theorem positive_receipt_iff {m h : ℕ} {S : Type*} [AddCommGroup S] [Module ℚ S]
    (e : Fin m → ℚ) (save : (Fin m → ℚ) →ₗ[ℚ] S) :
    (∀ g u, (∀ i, 0 < g i) → (∀ i, 0 < u i) → save g=save u → Through e g e u h) ↔
      save.ker ≤ (momentMatrix e (2*h+3)).mulVecLin.ker := by
  constructor
  · intro suff w hw
    obtain ⟨g,u,hg,hu,delta⟩ := positive_difference w
    have diff : g-u=w := funext delta
    have zero : save (g-u)=0 := by rw [diff]; exact hw
    have eq := (through_iff_moments ..).mp (suff g u hg hu
      (sub_eq_zero.mp (by simpa only [map_sub] using zero)))
    apply LinearMap.mem_ker.mpr
    funext j
    rw [momentMatrix_apply, ← diff, moment_sub, eq j (by have := j.isLt; omega)]
    exact sub_self _
  · intro ker g u _ _ same
    have kill := LinearMap.mem_ker.mp (ker (LinearMap.mem_ker.mpr
      (show save (g-u)=0 by rw [map_sub,same,sub_self])))
    apply (through_iff_moments ..).mpr
    intro j hj
    have := congrFun kill (⟨j,by omega⟩ : Fin (2*h+3))
    simpa only [momentMatrix_apply, moment_sub, Pi.zero_apply, sub_eq_zero] using this

/-- Every sufficient linear capture needs this many independent rational coordinates
even with strictly positive admissible inputs. Each coordinate is an exact rational. -/
theorem linear_width_lower {m d h : ℕ} (e : Fin m → ℚ) (inj : Function.Injective e)
    (save : (Fin m → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (suff : ∀ g u, (∀ i, 0 < g i) → (∀ i, 0 < u i) → save g=save u → Through e g e u h) :
    min m (2*h+3) ≤ d := by
  let M := momentMatrix e (2*h+3)
  obtain ⟨resolve,eq⟩ := ExclusionCompleteness.exists_factor_of_ker_le save M.mulVecLin
    ((positive_receipt_iff e save).mp suff)
  calc
    min m (2*h+3) = Module.finrank ℚ M.mulVecLin.range := (momentMatrix_rank e inj _).symm
    _ ≤ Module.finrank ℚ resolve.range := by
      rw [← eq]
      exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ ≤ Module.finrank ℚ (Fin d → ℚ) := resolve.finrank_range_le
    _ = d := Module.finrank_fin_fun ℚ

theorem linear_width_attained {m h : ℕ} (e : Fin m → ℚ) :
    ∃ save : (Fin m → ℚ) →ₗ[ℚ] (Fin (min m (2*h+3)) → ℚ),
      ∀ g u, (∀ i, 0 < g i) → (∀ i, 0 < u i) → save g=save u → Through e g e u h := by
  rcases le_total m (2*h+3) with short | long
  · rw [min_eq_left short]
    refine ⟨LinearMap.id,fun g u _ _ same => ?_⟩
    change g=u at same
    subst u
    intro n hn v
    rfl
  · rw [min_eq_right long]
    exact ⟨(momentMatrix e (2*h+3)).mulVecLin,(positive_receipt_iff ..).mpr le_rfl⟩

end Support

/-- Transport of the first unmatched coefficient. Lower orders may agree on
a finite band starting at the requested order. -/
theorem first_unmatched {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e g : ι → ℚ) (f u : κ → ℚ) (n k : ℕ)
    (lower : ∀ j, k ≤ j → j < k+2*n → moment e g j = moment f u j) :
    moment e (evolve e g n) k - moment f (evolve f u n) k =
      (-1/2 : ℚ)^n * (moment e g (k+2*n) - moment f u (k+2*n)) := by
  induction n generalizing g u with
  | zero => simp [evolve]
  | succ n ih =>
    rw [evolve, evolve, ih (step e g) (step f u) (by
      intro j hj low
      rw [moment_step, moment_step, lower j hj (by omega), lower (j+2) (by omega) (by omega)])]
    rw [moment_step, moment_step, lower (k+2*n) (by omega) (by omega),
      show k+2*(n+1)=k+2*n+2 by omega, pow_succ]
    ring

/-- Every exact heat cut at three voltages contains precisely the finite prefix
information. In particular a strict comparison at its own endpoint detects equality. -/
theorem through_iff_strict_cuts {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e g : ι → ℚ) (f u : κ → ℚ) (h : ℕ) :
    Through e g f u h ↔ ∀ n ≤ h, ∀ v : ℚ, v = -1 ∨ v = 0 ∨ v = 1 → ∀ q : ℚ,
      (q < (read e (evolve e g n) v).heat ↔ q < (read f (evolve f u n) v).heat) := by
  constructor
  · intro same n hn v _ q
    rw [same n hn v]
  · intro cuts n hn
    apply (frozen_iff ..).mpr
    apply (three_heats_iff ..).mp
    have eqAt (v : ℚ) (hv : v = -1 ∨ v = 0 ∨ v = 1) :
        (read e (evolve e g n) v).heat = (read f (evolve f u n) v).heat := by
      exact le_antisymm (le_of_not_gt (fun lt => (lt_irrefl _) ((cuts n hn v hv _).mp lt)))
        (le_of_not_gt (fun lt => (lt_irrefl _) ((cuts n hn v hv _).mpr lt)))
    exact ⟨eqAt _ (Or.inl rfl), eqAt _ (Or.inr (Or.inl rfl)), eqAt _ (Or.inr (Or.inr rfl))⟩

/-- Positive inputs with an identical full prefix have a prescribed signed current
gap at the very next zero-drop probe. -/
theorem first_unseen_current {m h : ℕ} (e : Fin m → ℚ) (inj : Function.Injective e)
    (large : 2*h+3 < m) :
    ∃ g u : Fin m → ℚ, (∀ i, 0 < g i) ∧ (∀ i, 0 < u i) ∧ Through e g e u h ∧
      (read e (evolve e g (h+1)) 0).current - (read e (evolve e u (h+1)) 0).current =
        (-1/2 : ℚ)^(h+1) := by
  obtain ⟨g,u,hg,hu,same,gap⟩ := hidden_next_moment e inj large
  refine ⟨g,u,hg,hu,same,?_⟩
  have lower := (through_iff_moments ..).mp same
  have out := first_unmatched e g e u (h+1) 1 (fun j _ hj => lower j (by omega))
  rw [show 1+2*(h+1)=2*h+3 by omega, gap, mul_one] at out
  simpa only [read, mul_zero, zero_add] using out

/-- A concrete terminal voltage and a rational threshold separate the two positive
patches at the next step. One of the two future heat readings is exactly the threshold. -/
theorem first_unseen_heat_cut {m h : ℕ} (e : Fin m → ℚ) (inj : Function.Injective e)
    (large : 2*h+3 < m) :
    ∃ g u : Fin m → ℚ, (∀ i, 0 < g i) ∧ (∀ i, 0 < u i) ∧ Through e g e u h ∧
      ∃ v q : ℚ, (v = -1 ∨ v = 1) ∧
        (read e (evolve e g (h+1)) v).heat = q ∧ q < (read e (evolve e u (h+1)) v).heat := by
  obtain ⟨g,u,hg,hu,same,gap⟩ := first_unseen_current e inj large
  let a := evolve e g (h+1)
  let b := evolve e u (h+1)
  have nz : moment e a 1 - moment e b 1 ≠ 0 := by
    simpa only [a,b,read,mul_zero,zero_add] using
      (gap.trans_ne (pow_ne_zero _ (by norm_num : (-1/2 : ℚ) ≠ 0)))
  have separate : ∃ v : ℚ, (v = -1 ∨ v = 1) ∧ (read e a v).heat ≠ (read e b v).heat := by
    by_contra! none
    have hm := none (-1) (Or.inl rfl)
    have hp := none 1 (Or.inr rfl)
    simp only [read] at hm hp
    exact nz (by linarith)
  obtain ⟨v,hv,hs⟩ := separate
  rcases lt_or_gt_of_ne hs with lt | gt
  · exact ⟨g,u,hg,hu,same,v,_,hv,rfl,lt⟩
  · exact ⟨u,g,hu,hg,fun n hn w => (same n hn w).symm,v,_,hv,rfl,gt⟩

/-- Exact horizon for predicting the entire future on a fixed support of strictly
positive initial conductances. -/
theorem future_closed_iff {m h : ℕ} (e : Fin m → ℚ) (inj : Function.Injective e) :
    (∀ g u : Fin m → ℚ, (∀ i, 0 < g i) → (∀ i, 0 < u i) → Through e g e u h →
      ∀ t, Through e g e u t) ↔ m ≤ 2*h+3 := by
  constructor
  · intro predict
    by_contra! large
    obtain ⟨g,u,hg,hu,same,v,q,_,edge,above⟩ := first_unseen_heat_cut e inj large
    have reads := predict g u hg hu same (h+1) (h+1) le_rfl v
    rw [← reads, edge] at above
    exact (lt_irrefl q) above
  · intro small g u _ _ same
    have eq := (identify_of_support e g u inj small).mp same
    subst u
    intro t n hn v
    rfl

section Circuit

open CurrentCertificate (Circuit)

/-- Two mirror bundles connect fixed electrodes at `+v` and `-v` through one free
cell. Each path is electrode → cell → electrode with the same signed drive and
conductance on its two faces. The physical patch is either bundle. -/
def parallel {m : ℕ} (e g : Fin m → ℚ) (hp : ∀ i, 0 < g i) (v : ℚ) : Circuit 1 2 (m+m) where
  tail := Fin.addCases (fun _ : Fin m => .electrode 0) (fun _ : Fin m => .cell 0)
  head := Fin.addCases (fun _ : Fin m => .cell 0) (fun _ : Fin m => .electrode 1)
  conductance := Fin.addCases g g
  conductance_pos := Fin.addCases (motive := fun i => (0 : ℚ) < Fin.addCases g g i)
    (fun i => by simpa only [Fin.addCases_left] using hp i)
    (fun i => by simpa only [Fin.addCases_right] using hp i)
  electrodePotential := ![v, -v]
  motionalVoltage := Fin.addCases e e
  portInflow := 0

theorem parallel_replay {m : ℕ} (e g : Fin m → ℚ) (hp : ∀ i, 0 < g i)
    (v : ℚ) (i : Fin m) :
    (parallel e g hp v).replay 0 (Fin.castAdd m i) = g i * (v+e i) ∧
    (parallel e g hp v).replay 0 (Fin.natAdd m i) = g i * (v+e i) := by
  simp only [Circuit.replay, Circuit.gradient, Circuit.offset, parallel,
    Fin.addCases_left, Fin.addCases_right]
  change g i*((0-0)+(e i+(v-0)))=g i*(v+e i) ∧ g i*((0-0)+(e i+(0- -v)))=g i*(v+e i)
  constructor <;> ring

private theorem bridge_incidence {m : ℕ} (e g : Fin m → ℚ) (hp : ∀ i, 0 < g i)
    (v : ℚ) (i : Fin m) :
    (parallel e g hp v).incidence 0 (Fin.castAdd m i) = -1 ∧
    (parallel e g hp v).incidence 0 (Fin.natAdd m i) = 1 := by
  simp only [Circuit.incidence, parallel, Fin.addCases_left, Fin.addCases_right]
  decide +kernel

/-- The electrode settings and zero imposed cell inflow are independent of the hidden
material state. The balanced cell potential is zero. The common current is the
current of either bundle, and each bundle contributes one copy of heat and work. -/
theorem parallel_observations {m : ℕ} (e g : Fin m → ℚ) (hp : ∀ i, 0 < g i) (v : ℚ) :
    let c := parallel e g hp v
    c.Steady 0 ∧ (∑ i : Fin m, c.replay 0 (Fin.castAdd m i)) = (read e g v).current ∧
      c.heat (c.replay 0) = 2*(read e g v).heat ∧
      (∑ i, -(c.motionalVoltage i * c.replay 0 i)) = 2*(read e g v).work := by
  dsimp only
  rw [read_faces]
  have left (i : Fin m) := (parallel_replay e g hp v i).1
  have right (i : Fin m) := (parallel_replay e g hp v i).2
  have toSum (f : Fin (m+m) → ℚ) : CurrentCertificate.finiteSum f = ∑ i, f i := List.sum_ofFn
  refine ⟨?_,by simp only [left],?_,?_⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change CurrentCertificate.finiteSum (fun a => (parallel e g hp v).incidence 0 a *
      (parallel e g hp v).replay 0 a) = 0
    rw [toSum, Fin.sum_univ_add]
    simp only [fun i => (bridge_incidence e g hp v i).1, fun i => (bridge_incidence e g hp v i).2,
      left, right, neg_one_mul, one_mul, Finset.sum_neg_distrib, neg_add_cancel]
  · change CurrentCertificate.finiteSum _ = _
    rw [toSum, Fin.sum_univ_add, two_mul]
    have each (i : Fin m) : (g i*(v+e i))^2/g i = g i*(v+e i)^2 := by
      field_simp [ne_of_gt (hp i)]
    simp only [Circuit.faceHeat, left, right]
    change (∑ i : Fin m, (g i*(v+e i))^2/Fin.addCases g g (Fin.castAdd m i)) +
      (∑ i : Fin m, (g i*(v+e i))^2/Fin.addCases g g (Fin.natAdd m i)) = _
    simp only [Fin.addCases_left, Fin.addCases_right, each]
  · rw [Fin.sum_univ_add, two_mul]
    simp only [left, right]
    change (∑ i : Fin m, -(Fin.addCases e e (Fin.castAdd m i) * (g i*(v+e i)))) +
      (∑ i : Fin m, -(Fin.addCases e e (Fin.natAdd m i) * (g i*(v+e i)))) = _
    simp only [Fin.addCases_left, Fin.addCases_right]

/-- For every horizon there are positive, bounded oriented drives and perpetually
positive conductances that defeat a common threshold decoder at its very next
probe. The actual circuits use identical terminal settings and zero cell inflow. -/
theorem fixed_source_heat_cut (h : ℕ) :
    ∃ (e g u : Fin (2*h+4) → ℚ) (pg : ∀ n i, 0 < evolve e g n i)
        (pu : ∀ n i, 0 < evolve e u n i),
      (∀ i, 0 < e i ∧ e i < 1) ∧ Through e g e u h ∧
      ∃ v q : ℚ, (v = -1 ∨ v = 1) ∧
        let c := parallel e (evolve e g (h+1)) (pg _) v
        let d := parallel e (evolve e u (h+1)) (pu _) v
        c.Steady 0 ∧ d.Steady 0 ∧ c.heat (c.replay 0) = q ∧ q < d.heat (d.replay 0) := by
  let m := 2*h+4
  let e (i : Fin m) : ℚ := ((i : ℚ)+1)/((m : ℚ)+1)
  have denom : (0 : ℚ) < (m : ℚ)+1 := by positivity
  have inj : Function.Injective e := by
    intro i j eq
    have out := (div_left_inj' denom.ne').mp eq
    apply Fin.ext
    exact_mod_cast add_right_cancel out
  have bounded (i : Fin m) : 0 < e i ∧ e i < 1 := by
    constructor
    · exact div_pos (by positivity) denom
    · apply (div_lt_one₀ denom).mpr
      exact_mod_cast (show (i : ℕ)+1 < m+1 by omega)
  have safe (i : Fin m) : e i ^ 2 < 2 := by
    obtain ⟨lo,hi⟩ := bounded i
    nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < 1+e i by linarith)]
  obtain ⟨g,u,hg,hu,same,v,q,hv,eq,above⟩ :=
    first_unseen_heat_cut e inj (h := h) (by dsimp [m]; omega)
  let pg := positive_evolve e g hg safe
  let pu := positive_evolve e u hu safe
  refine ⟨e,g,u,pg,pu,bounded,same,v,2*q,hv,?_⟩
  have gc := parallel_observations e (evolve e g (h+1)) (pg _) v
  have uc := parallel_observations e (evolve e u (h+1)) (pu _) v
  exact ⟨gc.1,uc.1,gc.2.2.1.trans (congrArg (2*·) eq),
    uc.2.2.1.symm ▸ (mul_lt_mul_of_pos_left above (by norm_num))⟩

end Circuit

section Classes

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def classTotals (tag : ι → κ) (g : ι → ℚ) : κ → ℚ :=
  fun a => ∑ i, if tag i = a then g i else 0

theorem class_moment (e : κ → ℚ) (tag : ι → κ) (g : ι → ℚ) (k : ℕ) :
    moment e (classTotals tag g) k = moment (e ∘ tag) g k := by
  simp only [moment, classTotals, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ite_mul]

/-- Different numbers of fine faces may present the same state over a supplied
common drive catalog. Histories through the stopping horizon identify precisely
the per-drive totals, including zero for an absent class. -/
theorem identify_classes {η : Type*} [Fintype η] {m h : ℕ} (e : Fin m → ℚ)
    (inj : Function.Injective e) (bounded : m ≤ 2*h+3)
    (a : ι → Fin m) (b : η → Fin m) (g : ι → ℚ) (u : η → ℚ) :
    Through (e ∘ a) g (e ∘ b) u h ↔ classTotals a g = classTotals b u := by
  rw [← identify_of_support e _ _ inj bounded, through_iff_moments, through_iff_moments]
  simp_rw [class_moment]

end Classes

section Partial

variable {K X Y V S : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y] [AddCommGroup S] [Module K S]

/-- Differences come from two actual, permitted histories with equal saved data. -/
def permittedDifferences (save : X →ₗ[K] S) (allowed : Set X) : Submodule K X :=
  Submodule.span K {d | ∃ x ∈ allowed, ∃ y ∈ allowed, save x = save y ∧ d = x-y}

/-- Readings need only kill the transported span of differences realized inside the guard. -/
theorem permitted_rows_iff (save : X →ₗ[K] S) (move : X →ₗ[K] V) (obs : V →ₗ[K] Y)
    (allowed : Set X) :
    (∀ x ∈ allowed, ∀ y ∈ allowed, save x=save y → obs (move x)=obs (move y)) ↔
      (permittedDifferences save allowed).map move ≤ obs.ker := by
  rw [Submodule.map_le_iff_le_comap, permittedDifferences, Submodule.span_le]
  constructor
  · intro h d hd
    obtain ⟨x,hx,y,hy,same,rfl⟩ := hd
    change obs (move (x-y))=0
    rw [map_sub, map_sub, h x hx y hy same, sub_self]
  · intro h x hx y hy same
    have kill := h (show x-y ∈ {d | ∃ a ∈ allowed, ∃ b ∈ allowed,
        save a=save b ∧ d=a-b} from ⟨x,hx,y,hy,same,rfl⟩)
    change obs (move (x-y))=0 at kill
    rwa [map_sub, map_sub, sub_eq_zero] at kill

/-- A caller sees refusal as well as the signed value of a successful route. -/
noncomputable def partialRead (allowed : Set X) (r : X → Y) (x : X) : Option Y := by
  classical
  exact if x ∈ allowed then some (r x) else none

/-- A decoder for one partial continuation must recover availability and value on
the committed source domain. Its values outside that image are free.
Both sets may contain strict or closed guards. -/
theorem partial_decoder_iff (save : X →ₗ[K] S) (move : X →ₗ[K] V) (obs : V →ₗ[K] Y)
    (committed allowed : Set X) :
    (∃ decode : S → Option Y, ∀ x ∈ committed,
        decode (save x) = partialRead allowed (obs ∘ move) x) ↔
      (∀ x ∈ committed, ∀ y ∈ committed, save x=save y → (x∈allowed ↔ y∈allowed)) ∧
        (permittedDifferences save (committed ∩ allowed)).map move ≤ obs.ker := by
  classical
  rw [← permitted_rows_iff]
  constructor
  · rintro ⟨decode,correct⟩
    have same (x y : X) (cx : x ∈ committed) (cy : y ∈ committed) (h : save x=save y) :
        partialRead allowed (obs ∘ move) x=partialRead allowed (obs ∘ move) y := by
      rw [← correct x cx, ← correct y cy, h]
    constructor
    · intro x cx y cy h
      have eq := same x y cx cy h
      by_cases hx : x ∈ allowed <;> by_cases hy : y ∈ allowed <;> simp_all [partialRead]
    · intro x hx y hy h
      simpa [partialRead, hx.2, hy.2] using same x y hx.1 hy.1 h
  · rintro ⟨guards,rows⟩
    let decode (s : S) : Option Y :=
      if h : ∃ x ∈ committed, save x=s then partialRead allowed (obs ∘ move) h.choose else none
    refine ⟨decode,fun x cx => ?_⟩
    have hit : ∃ z ∈ committed, save z=save x := ⟨x,cx,rfl⟩
    simp only [decode, dif_pos hit]
    have eq := hit.choose_spec.2
    have agree := guards hit.choose hit.choose_spec.1 x cx eq
    by_cases hx : x ∈ allowed
    · simp [partialRead,hx,agree.mpr hx,rows _ ⟨hit.choose_spec.1,agree.mpr hx⟩ _ ⟨cx,hx⟩ eq]
    · have absent : hit.choose ∉ allowed := fun h => hx (agree.mp h)
      simp [partialRead,hx,absent]

end Partial

section Typed

open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (propagate)

variable {I : Type*} {E : I → I → Type*} {X Y : I → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)]
variable (move : ∀ i j, E i j → X i →ₗ[ℝ] X j)
variable (guard : ∀ i j, E i j → Set (X i))

/-- Each guard is pulled back from its actual arrival state on the preceding prefix. -/
def permits {i : I} : {j : I} → Path E i j → Set (X i)
  | _, .nil => Set.univ
  | _, .snoc p a => permits p ∩ (propagate move p) ⁻¹' guard _ _ a
termination_by structural _ p => p

variable {H S : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup S] [Module ℝ S]

/-- A common capture suffices for any later-selected typed continuation exactly when every
route's definedness factors through it and the signed final rows kill the corresponding
reachable differences. The ingress encodes the actual committed source histories. -/
theorem typed_decoders_iff {i : I} (save : H →ₗ[ℝ] S) (ingress : H →ₗ[ℝ] X i)
    (obs : ∀ j, X j →ₗ[ℝ] Y j) (committed : Set H) :
    (∃ decode : ∀ j, Path E i j → S → Option (Y j),
      ∀ j (p : Path E i j), ∀ x ∈ committed, decode j p (save x) =
        partialRead (ingress ⁻¹' permits move guard p) (obs j ∘ propagate move p ∘ ingress) x) ↔
    ∀ j (p : Path E i j),
      (∀ x ∈ committed, ∀ y ∈ committed, save x=save y →
        (ingress x ∈ permits move guard p ↔ ingress y ∈ permits move guard p)) ∧
      (permittedDifferences save (committed ∩ ingress ⁻¹' permits move guard p)).map
        ((propagate move p).comp ingress) ≤ (obs j).ker := by
  constructor
  · rintro ⟨decode,correct⟩ j p
    exact (partial_decoder_iff save ((propagate move p).comp ingress) (obs j) committed _).mp
      ⟨decode j p,correct j p⟩
  · intro valid
    have factors (j : I) (p : Path E i j) :=
      (partial_decoder_iff save ((propagate move p).comp ingress) (obs j) committed _).mpr (valid j p)
    exact ⟨fun j p => (factors j p).choose,fun j p => (factors j p).choose_spec⟩

/-- Constancy on the entire affine fiber in `H` is equivalent to annihilating the
transported capture kernel. For a restricted committed domain, use `typed_decoders_iff`. -/
theorem unguarded_prefix {i j : I} (save : H →ₗ[ℝ] S) (ingress : H →ₗ[ℝ] X i)
    (obs : X j →ₗ[ℝ] Y j) (p : Path E i j) (anchor : H) :
    (∀ x, save x=save anchor → obs (propagate move p (ingress x)) =
      obs (propagate move p (ingress anchor))) ↔
      save.ker.map ((propagate move p).comp ingress) ≤ obs.ker :=
  WhitneyJumpKernelTransport.read_on_fiber save ((propagate move p).comp ingress) obs anchor

end Typed

end Max.FrozenPatchReachableSummary
