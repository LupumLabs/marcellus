import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.FaceFree

/-! # What other multipliers can do: optional atoms, abnormal systems, jump exclusions

A step system is the Stieltjes form of a multiplier system with finitely many state atoms and no
densities, just wide enough for the questions here: cost multiplier `λ₀ ∈ {0, 1}`, initial
value `P₀`, atoms `(τ k, face k, mass k)` with `τ k` interior, and the costate
`P t = P₀ + λ₀ ∫₀ᵗ f + Σ_{τ k < t} mass k • n (face k)`, the measure of `[0, t)`. Validity:
`f` integrable on `[0, h]` (so `P` is left-continuous at the atoms), nonnegative masses on
active faces and `Cone (λ₀ M) v P` at every time. Forward rates and membership of the path in
the polygon are not part of validity.

For the metric `G = I` a normal step system of a path bounds its action by that of every
admissible competitor in the polygon with integrable action (`step_sufficiency`): convexity of
`|v|²`, the cone condition, and summation by parts against the atoms. The comparison certifies a
minimizer only when the path itself is admissible and stays in the polygon.

On the unit square with `A = (0, 0)`, `B = (1, 0)`, `h = 1`, the ride `r t = (t, 0)` is
certified both by `P = (2, 0)` without atoms and by `P = (2, -1_{t > 1/2})` with a unit atom on
the bottom face: atoms are optional, not excluded (C7). The same data carry the nontrivial
abnormal system `λ₀ = 0`, `P = (0, -1)` (C8).

One-sided traces (C9): a costate pinned to a continuous `M` at times arbitrarily close on one
side and below `M` on the other side cannot jump outward there.
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot AC rate)

noncomputable section

/-- A multiplier system in step form; see the module summary. -/
structure StepSystem (p : ℕ) where
  cost : ℝ
  init : Coord
  atoms : ℕ
  time : Fin atoms → ℝ
  face : Fin atoms → Fin p
  mass : Fin atoms → ℝ

namespace StepSystem

variable {p : ℕ}

open Classical in
/-- The costate `P₀ + λ₀ ∫₀ᵗ f + Σ_{τ k < t} mass k • n (face k)`, left-continuous at the atoms
when `f` is integrable. -/
def costate (S : StepSystem p) (n : Fin p → Coord) (f : ℝ → Coord) (t : ℝ) : Coord :=
  S.init + S.cost • primitive f 0 t +
    ∑ k, (if S.time k < t then S.mass k else 0) • n (S.face k)

/-- Validity on `[0, h]` for the path `r`, velocity `v`, momentum `M` and force `f`. The force
is integrable on `[0, h]`, so the primitive is continuous there and the costate is
left-continuous at the atoms. -/
structure Valid (S : StepSystem p) (n : Fin p → Coord) (c : Fin p → ℝ) (h : ℝ)
    (r v M f : ℝ → Coord) : Prop where
  cost_mem : S.cost = 0 ∨ S.cost = 1
  force_int : IntervalIntegrable (fun t => (f t).1) volume 0 h ∧
    IntervalIntegrable (fun t => (f t).2) volume 0 h
  time_mem : ∀ k, S.time k ∈ Ioo 0 h
  mass_nonneg : ∀ k, 0 ≤ S.mass k
  support : ∀ k, dot (n (S.face k)) (r (S.time k)) = c (S.face k)
  cone : ∀ t ∈ Icc 0 h, Cone (S.cost • M t) (v t) (S.costate n f t)

/-- Not the zero multiplier. -/
def Nontrivial (S : StepSystem p) : Prop := S.cost ≠ 0 ∨ S.init ≠ 0 ∨ ∃ k, S.mass k ≠ 0

/-- No state atom carries mass. -/
def AtomFree (S : StepSystem p) : Prop := ∀ k, S.mass k = 0

open Classical in
theorem dot_costate_zero (S : StepSystem p) (n : Fin p → Coord) (t : ℝ) (w : Coord) :
    dot (S.costate n (fun _ => 0) t) w =
      dot S.init w + ∑ k, (if S.time k < t then S.mass k else 0) * dot (n (S.face k)) w := by
  simp only [costate, primitive, Prod.fst_zero, Prod.snd_zero, intervalIntegral.integral_zero]
  rw [show ((0 : ℝ), (0 : ℝ)) = (0 : Coord) from rfl, smul_zero, add_zero, dot_comm,
    dot_add_right, dot_comm]
  congr 1
  rw [show (∑ k, (if S.time k < t then S.mass k else 0) • n (S.face k)) =
      ∑ k, (if S.time k < t then S.mass k else 0) • n (S.face k) from rfl]
  induction (Finset.univ : Finset (Fin S.atoms)) using Finset.induction_on with
  | empty => simp [dot]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, dot_add_right, ih, dot_smul_right,
      dot_comm]

end StepSystem

/-! ## Sufficiency for `G = I` -/

/-- The action density `|v|²` of the identity metric. -/
def kinetic (y : ℝ → Coord) (t : ℝ) : ℝ := (rate y t).1 ^ 2 + (rate y t).2 ^ 2

theorem intervalIntegrable_dot_rate {h : ℝ} {y : ℝ → Coord} (hy : AC y 0 h) (u : Coord) :
    IntervalIntegrable (fun t => dot u (rate y t)) volume 0 h :=
  (hy.first.intervalIntegrable_deriv.const_mul u.1).add
    (hy.second.intervalIntegrable_deriv.const_mul u.2)

theorem integral_dot_rate {h : ℝ} {y : ℝ → Coord} (hy : AC y 0 h) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ h) (u : Coord) :
    ∫ t in a..b, dot u (rate y t) = dot u (y b - y a) := by
  have hsub : uIcc a b ⊆ uIcc 0 h := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb
  have h1 := hy.first.mono hsub
  have h2 := hy.second.mono hsub
  simp only [dot, rate]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable_deriv.const_mul u.1)
    (h2.intervalIntegrable_deriv.const_mul u.2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1.integral_deriv_eq_sub, h2.integral_deriv_eq_sub]
  rfl

/-- The contribution of one atom: integrating `1_{t > τ} g` over `[0, h]` gives `∫_τ^h g`. -/
theorem atom_integral {g : ℝ → ℝ} {τ h : ℝ} (hτ : τ ∈ Icc 0 h)
    (hg : IntervalIntegrable g volume 0 h) (m : ℝ) :
    IntervalIntegrable (fun t => (if τ < t then m else 0) * g t) volume 0 h ∧
      ∫ t in 0..h, (if τ < t then m else 0) * g t = m * ∫ t in τ..h, g t := by
  have hgτ : IntervalIntegrable g volume τ h :=
    hg.mono_set (by
      rw [uIcc_of_le hτ.2, uIcc_of_le (hτ.1.trans hτ.2)]; exact Icc_subset_Icc hτ.1 le_rfl)
  have left_eq : EqOn (fun t => (if τ < t then m else 0) * g t) (fun _ => 0) (Ioc 0 τ) := by
    intro t ht; simp [not_lt.2 ht.2]
  have right_eq : EqOn (fun t => (if τ < t then m else 0) * g t) (fun t => m * g t) (Ioc τ h) := by
    intro t ht; simp [ht.1]
  have i1 : IntervalIntegrable (fun t => (if τ < t then m else 0) * g t) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1]
    exact (integrableOn_zero).congr_fun left_eq.symm measurableSet_Ioc
  have i2 : IntervalIntegrable (fun t => (if τ < t then m else 0) * g t) volume τ h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.2]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.2).1 (hgτ.const_mul m)).congr_fun
      right_eq.symm measurableSet_Ioc
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.2,
    setIntegral_congr_fun measurableSet_Ioc left_eq,
    setIntegral_congr_fun measurableSet_Ioc right_eq,
    ← intervalIntegral.integral_of_le hτ.2, intervalIntegral.integral_const_mul]
  simp

theorem intervalIntegrable_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- Convex sufficiency for `G = I`, as an action comparison: if `r` has a normal step system,
its action is at most that of every admissible competitor in the polygon with integrable
action. Membership of `r` itself in the polygon is not assumed and must be shown separately for
`r` to be a minimizer. -/
theorem step_sufficiency {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ} (hh : 0 ≤ h)
    {A B : Coord} {r y : ℝ → Coord} (hr : Admissible h A B r)
    (hrint : IntervalIntegrable (kinetic r) volume 0 h) (S : StepSystem p)
    (hS : S.Valid n c h r (rate r) (fun t => (2 : ℝ) • rate r t) (fun _ => 0))
    (hcost : S.cost = 1) (hy : Admissible h A B y) (hyK : ∀ t ∈ Icc 0 h, y t ∈ polygon n c)
    (hyint : IntervalIntegrable (kinetic y) volume 0 h) :
    ∫ t in 0..h, kinetic r t ≤ ∫ t in 0..h, kinetic y t := by
  classical
  set P := S.costate n (fun _ => 0) with hPdef
  set w : ℝ → Coord := fun t => rate y t - rate r t with hw
  have hdw : ∀ u : Coord, IntervalIntegrable (fun t => dot u (w t)) volume 0 h := fun u => by
    simp only [hw, dot_sub_right]
    exact (intervalIntegrable_dot_rate hy.ac u).sub (intervalIntegrable_dot_rate hr.ac u)
  have hiw : ∀ u : Coord, ∀ a ∈ Icc 0 h,
      ∫ t in a..h, dot u (w t) = dot u (y h - y a) - dot u (r h - r a) := by
    intro u a ha
    simp only [hw, dot_sub_right]
    have hsub : uIcc a h ⊆ uIcc 0 h := by
      rw [uIcc_of_le ha.2, uIcc_of_le hh]; exact Icc_subset_Icc ha.1 le_rfl
    rw [intervalIntegral.integral_sub ((intervalIntegrable_dot_rate hy.ac u).mono_set hsub)
      ((intervalIntegrable_dot_rate hr.ac u).mono_set hsub),
      integral_dot_rate hy.ac ha.1 ha.2 le_rfl, integral_dot_rate hr.ac ha.1 ha.2 le_rfl,
      dot_sub_right, dot_sub_right]
  have atoms := fun k : Fin S.atoms =>
    atom_integral (Ioo_subset_Icc_self (hS.time_mem k)) (hdw (n (S.face k))) (S.mass k)
  -- The pairing `P · (y' - r')` and its integral.
  have hPw : (fun t => dot (P t) (w t)) = fun t => dot S.init (w t) +
      ∑ k, (if S.time k < t then S.mass k else 0) * dot (n (S.face k)) (w t) := by
    funext t; exact S.dot_costate_zero n t (w t)
  have hsum := intervalIntegrable_sum (Finset.univ : Finset (Fin S.atoms))
    (fun k _ => (atoms k).1)
  have hPw_int : IntervalIntegrable (fun t => dot (P t) (w t)) volume 0 h := by
    rw [hPw]; exact (hdw S.init).add hsum
  have hPw_eq : ∫ t in 0..h, dot (P t) (w t) =
      ∑ k, S.mass k * (c (S.face k) - dot (n (S.face k)) (y (S.time k))) := by
    rw [hPw, intervalIntegral.integral_add (hdw S.init) hsum,
      intervalIntegral.integral_finsetSum (fun k _ => (atoms k).1)]
    have h0 : ∫ t in 0..h, dot S.init (w t) = 0 := by
      rw [show (∫ t in 0..h, dot S.init (w t)) = ∫ t in (0 : ℝ)..h, dot S.init (w t) from rfl,
        hiw S.init 0 ⟨le_rfl, hh⟩, hy.start, hy.finish, hr.start, hr.finish, sub_self]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(atoms k).2, hiw _ _ (Ioo_subset_Icc_self (hS.time_mem k)), hy.finish, hr.finish,
      dot_sub_right, dot_sub_right, hS.support k]
    ring
  have hPw_nonneg : 0 ≤ ∫ t in 0..h, dot (P t) (w t) := by
    rw [hPw_eq]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (hS.mass_nonneg k) ?_
    have := hyK (S.time k) (Ioo_subset_Icc_self (hS.time_mem k)) (S.face k)
    linarith
  -- Pointwise convexity with the cone condition.
  have hpt : (fun t => kinetic r t + dot (P t) (w t)) ≤ᵐ[volume.restrict (Icc 0 h)] kinetic y := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hy.forward] with t hyf ht
    obtain ⟨c1, c2, e1, e2⟩ := hS.cone t ht
    rw [hcost, one_smul] at c1 c2 e1 e2
    obtain ⟨b1, b2⟩ := hyf ht
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at c1 c2 e1 e2
    simp only [kinetic, hw, dot, Prod.fst_sub, Prod.snd_sub]
    nlinarith [mul_nonneg (sub_nonneg.2 c1) b1, mul_nonneg (sub_nonneg.2 c2) b2,
      sq_nonneg ((rate y t).1 - (rate r t).1), sq_nonneg ((rate y t).2 - (rate r t).2)]
  have hmono := intervalIntegral.integral_mono_ae_restrict hh (hrint.add hPw_int) hyint hpt
  rw [intervalIntegral.integral_add hrint hPw_int] at hmono
  linarith

/-! ## The horizontal ride in the unit square -/

/-- The ride `r t = (t, 0)`. -/
def ride (t : ℝ) : Coord := (t, 0)

theorem rate_ride (t : ℝ) : rate ride t = (1, 0) := by
  simp [rate, ride]

theorem ride_admissible : Admissible 1 (0, 0) (1, 0) ride := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl, Eventually.of_forall fun t _ => by simp [rate_ride]⟩
  · exact contDiff_id.contDiffOn.absolutelyContinuousOnInterval
  · exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval

theorem kinetic_ride : kinetic ride = fun _ => 1 := by
  funext t; simp [kinetic, rate_ride]

theorem ride_action : ∫ t in (0 : ℝ)..1, kinetic ride t = 1 := by
  simp [kinetic_ride]

/-- The atom-free certificate `P = (2, 0)`. -/
def smoothSystem : StepSystem 4 := ⟨1, (2, 0), 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- `P = (2, -1_{t > 1/2})`: a unit atom at `t = 1/2` on the bottom face, normal `(0, -1)`. -/
def atomSystem : StepSystem 4 := ⟨1, (2, 0), 1, fun _ => 1 / 2, fun _ => 2, fun _ => 1⟩

/-- The abnormal system `λ₀ = 0`, `P = (0, -1)`, no measure. -/
def abnormalSystem : StepSystem 4 := ⟨0, (0, -1), 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem primitive_zero (t : ℝ) : primitive (fun _ => (0 : Coord)) 0 t = 0 := by
  simp [primitive]

theorem smoothSystem_valid : smoothSystem.Valid squareNormals squareLevels 1 ride (rate ride)
    (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) := by
  refine ⟨Or.inr rfl, ⟨intervalIntegrable_const, intervalIntegrable_const⟩, fun k => k.elim0,
    fun k => k.elim0, fun k => k.elim0, fun t _ => ?_⟩
  simp only [StepSystem.costate, smoothSystem, primitive_zero, rate_ride]
  simp [Cone]

theorem atomSystem_costate (t : ℝ) :
    atomSystem.costate squareNormals (fun _ => 0) t = (2, if 1 / 2 < t then -1 else 0) := by
  simp only [StepSystem.costate, atomSystem, primitive_zero, smul_zero, add_zero]
  split_ifs <;> simp [squareNormals]

theorem atomSystem_valid : atomSystem.Valid squareNormals squareLevels 1 ride (rate ride)
    (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) := by
  refine ⟨Or.inr rfl, ⟨intervalIntegrable_const, intervalIntegrable_const⟩,
    fun _ => ⟨show (0 : ℝ) < 1 / 2 by norm_num,
    show (1 : ℝ) / 2 < 1 by norm_num⟩,
    fun _ => zero_le_one,
    fun _ => by simp [atomSystem, squareNormals, squareLevels, ride, dot], fun t _ => ?_⟩
  rw [atomSystem_costate, rate_ride]
  simp only [Cone, atomSystem, one_smul, Prod.smul_mk, smul_eq_mul]
  split_ifs <;> norm_num

theorem abnormalSystem_valid : abnormalSystem.Valid squareNormals squareLevels 1 ride (rate ride)
    (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) := by
  refine ⟨Or.inl rfl, ⟨intervalIntegrable_const, intervalIntegrable_const⟩, fun k => k.elim0,
    fun k => k.elim0, fun k => k.elim0, fun t _ => ?_⟩
  simp only [StepSystem.costate, abnormalSystem, primitive_zero, rate_ride]
  simp [Cone]

/-- Each normal step system of the ride gives the bound: every admissible path in the unit
square from `(0, 0)` to `(1, 0)` on `[0, 1]` with integrable action costs at least `1`, the
action of the ride (which is admissible and in the square, `optional_atom`). -/
theorem ride_certified (S : StepSystem 4)
    (hS : S.Valid squareNormals squareLevels 1 ride (rate ride) (fun t => (2 : ℝ) • rate ride t)
      (fun _ => 0)) (hcost : S.cost = 1) {y : ℝ → Coord} (hy : Admissible 1 (0, 0) (1, 0) y)
    (hyK : ∀ t ∈ Icc 0 1, y t ∈ polygon squareNormals squareLevels)
    (hyint : IntervalIntegrable (kinetic y) volume 0 1) :
    1 ≤ ∫ t in (0 : ℝ)..1, kinetic y t := by
  have := step_sufficiency zero_le_one ride_admissible (by rw [kinetic_ride]; simp) S hS hcost hy
    hyK hyint
  rwa [ride_action] at this

/-- **C7 refuted: atoms are optional, not excluded.** The ride is admissible, stays in the square
and is a minimizer of action `1`; the atom-free system and the system with a unit atom on the
bottom face at `t = 1/2` are both valid normal systems, each certifying the bound `1`; so not
every valid normal system of a minimizer is atom-free. -/
theorem optional_atom :
    Admissible 1 (0, 0) (1, 0) ride ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ride t ∈ polygon squareNormals squareLevels) ∧
      (∫ t in (0 : ℝ)..1, kinetic ride t) = 1 ∧
      smoothSystem.Valid squareNormals squareLevels 1 ride (rate ride)
        (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) ∧ smoothSystem.AtomFree ∧
      atomSystem.Valid squareNormals squareLevels 1 ride (rate ride)
        (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) ∧ (∀ k, atomSystem.mass k = 1) ∧
      (∀ y : ℝ → Coord, Admissible 1 (0, 0) (1, 0) y →
        (∀ t ∈ Icc 0 1, y t ∈ polygon squareNormals squareLevels) →
        IntervalIntegrable (kinetic y) volume 0 1 → 1 ≤ ∫ t in (0 : ℝ)..1, kinetic y t) ∧
      ¬ ∀ S : StepSystem 4, S.Valid squareNormals squareLevels 1 ride (rate ride)
        (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) → S.cost = 1 → S.AtomFree :=
  ⟨ride_admissible, fun t ht => by rw [polygon_square]; exact ⟨ht, le_rfl, zero_le_one⟩,
    ride_action, smoothSystem_valid, fun k => k.elim0, atomSystem_valid, fun _ => rfl,
    fun _ hy hyK hyint => ride_certified _ atomSystem_valid rfl hy hyK hyint,
    fun H => by
      have := H atomSystem atomSystem_valid rfl ⟨0, by norm_num [atomSystem]⟩
      exact absurd this (show (1 : ℝ) ≠ 0 from one_ne_zero)⟩

/-- **C8 refuted: convexity does not exclude abnormal multipliers.** On the same convex instance
the minimizer has a valid normal system and a valid nontrivial system with `λ₀ = 0`. -/
theorem abnormal_coexists :
    smoothSystem.Valid squareNormals squareLevels 1 ride (rate ride)
        (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) ∧ smoothSystem.cost = 1 ∧
      abnormalSystem.Valid squareNormals squareLevels 1 ride (rate ride)
        (fun t => (2 : ℝ) • rate ride t) (fun _ => 0) ∧ abnormalSystem.cost = 0 ∧
      abnormalSystem.Nontrivial :=
  ⟨smoothSystem_valid, rfl, abnormalSystem_valid, rfl,
    Or.inr (Or.inl fun h => by simpa [abnormalSystem] using congrArg Prod.snd h)⟩

/-! ## One-sided traces (C9) -/

/-- A trace pinned to a continuous `M` at times accumulating on one side equals `M`. -/
theorem trace_eq_of_frequently {P M : ℝ → ℝ} {t₀ L : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 t₀)
    (hM : ContinuousAt M t₀) (hP : Tendsto P l (𝓝 L)) (hfreq : ∃ᶠ s in l, P s = M s) :
    L = M t₀ := by
  by_contra hne
  have hlim : Tendsto (fun s => P s - M s) l (𝓝 (L - M t₀)) := hP.sub (hM.tendsto.mono_left hl)
  have := hlim.eventually_ne (sub_ne_zero.2 hne)
  exact hfreq (this.mono fun s hs he => hs (by rw [he, sub_self]))

/-- A trace of a costate below a continuous `M` on one side is at most `M`. -/
theorem trace_le_of_eventually {P M : ℝ → ℝ} {t₀ L : ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 t₀) (hM : ContinuousAt M t₀) (hP : Tendsto P l (𝓝 L))
    (hle : ∀ᶠ s in l, P s ≤ M s) : L ≤ M t₀ := by
  have hlim : Tendsto (fun s => P s - M s) l (𝓝 (L - M t₀)) := hP.sub (hM.tendsto.mono_left hl)
  have := le_of_tendsto hlim (hle.mono fun s hs => sub_nonpos.2 hs)
  linarith

/-- **Entry side moving.** Pinned on the left, below `M` on the right: an outward (upward)
jump `Lr - Ll ≥ 0` is zero. -/
theorem jump_zero_of_left {P M : ℝ → ℝ} {t₀ Ll Lr : ℝ} (hM : ContinuousAt M t₀)
    (hl : Tendsto P (𝓝[<] t₀) (𝓝 Ll)) (hr : Tendsto P (𝓝[>] t₀) (𝓝 Lr))
    (hfreq : ∃ᶠ s in 𝓝[<] t₀, P s = M s) (hle : ∀ᶠ s in 𝓝[>] t₀, P s ≤ M s)
    (hjump : Ll ≤ Lr) : Lr = Ll := by
  have a := trace_eq_of_frequently nhdsWithin_le_nhds hM hl hfreq
  have b := trace_le_of_eventually nhdsWithin_le_nhds hM hr hle
  linarith

/-- **Exit side moving.** Pinned on the right, below `M` on the left: an outward (downward)
jump `Lr - Ll ≤ 0` is zero. -/
theorem jump_zero_of_right {P M : ℝ → ℝ} {t₀ Ll Lr : ℝ} (hM : ContinuousAt M t₀)
    (hl : Tendsto P (𝓝[<] t₀) (𝓝 Ll)) (hr : Tendsto P (𝓝[>] t₀) (𝓝 Lr))
    (hfreq : ∃ᶠ s in 𝓝[>] t₀, P s = M s) (hle : ∀ᶠ s in 𝓝[<] t₀, P s ≤ M s)
    (hjump : Lr ≤ Ll) : Lr = Ll := by
  have a := trace_eq_of_frequently nhdsWithin_le_nhds hM hr hfreq
  have b := trace_le_of_eventually nhdsWithin_le_nhds hM hl hle
  linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate
