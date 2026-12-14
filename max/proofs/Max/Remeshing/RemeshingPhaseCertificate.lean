import Max.BackwardEuler.RecurrentStepCertificate
import Mathlib.Analysis.Seminorm

/-! # Phase certificates for histories that change coefficient spaces

The edges and their arrival suffixes are the endpoint-indexed paths from
`RecurrentStepCertificate`. Each vertex now has its own real module. A
registered edge acts on its source, then an error enters its destination.
-/

namespace Max.RemeshingPhaseCertificate

set_option autoImplicit false

open RecurrentStepCertificate (Path)
open scoped BigOperators

variable {V : Type*} {Edge : V → V → Type*} {X : V → Type*}
variable {v u w : V}

/-- The domain of the remaining suffix is the coefficient space where an error arrives. -/
abbrev ArrivalDefect (X : V → Type*) (p : Path Edge v w) :=
  (i : Fin p.length) → X (p.suffixAfter i).1

/-- Restrict an arrival history to the path before its final edge. -/
def prefixDefect {p : Path Edge v u} {e : Edge u w} (d : ArrivalDefect X (p.snoc e)) :
    ArrivalDefect X p := fun i =>
  cast (congrArg (fun q => X q.1) (p.suffixAfter_castSucc e i)) (d i.castSucc)

/-- The final edge injects its defect directly into the destination. -/
def lastDefect {p : Path Edge v u} {e : Edge u w} (d : ArrivalDefect X (p.snoc e)) : X w :=
  cast (congrArg (fun q => X q.1) (p.suffixAfter_last e)) (d (Fin.last p.length))

/-- Append a concrete destination-space defect to a typed arrival history. -/
def snocDefect {p : Path Edge v u} {e : Edge u w} (d : ArrivalDefect X p) (z : X w) :
    ArrivalDefect X (p.snoc e) :=
  Fin.lastCases (motive := fun j => X ((p.snoc e).suffixAfter j).1)
    (cast (congrArg (fun q => X q.1) (p.suffixAfter_last e).symm) z)
    (fun i => cast (congrArg (fun q => X q.1) (p.suffixAfter_castSucc e i).symm) (d i))

@[simp] theorem prefixDefect_snocDefect {p : Path Edge v u} {e : Edge u w}
    (d : ArrivalDefect X p) (z : X w) : prefixDefect (snocDefect (e := e) d z) = d := by
  funext i
  simp [prefixDefect, snocDefect]

@[simp] theorem lastDefect_snocDefect {p : Path Edge v u} {e : Edge u w}
    (d : ArrivalDefect X p) (z : X w) : lastDefect (snocDefect (e := e) d z) = z := by
  simp [lastDefect, snocDefect]

variable [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
variable (F : ∀ v w, Edge v w → X v →ₗ[ℝ] X w)

/-- A later edge acts on the left of the chronological path product. -/
def propagate : {w : V} → Path Edge v w → X v →ₗ[ℝ] X w
  | _, .nil => LinearMap.id
  | _, .snoc p e => (F _ _ e).comp (propagate p)
termination_by structural _ p => p

@[simp] theorem propagate_nil (x : X v) :
    propagate F (Path.nil : Path Edge v v) x = x := rfl

@[simp] theorem propagate_snoc (p : Path Edge v u) (e : Edge u w) (x : X v) :
    propagate F (p.snoc e) x = F _ _ e (propagate F p x) := rfl

/-- Propagate first, then add a defect at the arrival. -/
def evolve : {w : V} → (p : Path Edge v w) → ArrivalDefect X p → X v → X w
  | _, .nil, _, x => x
  | _, .snoc p e, d, x => F _ _ e (evolve p (prefixDefect d) x) + lastDefect d
termination_by structural _ p => p

@[simp] theorem evolve_nil (d : ArrivalDefect X (Path.nil : Path Edge v v)) (x : X v) :
    evolve F .nil d x = x := rfl

@[simp] theorem evolve_snocDefect (p : Path Edge v u) (e : Edge u w)
    (d : ArrivalDefect X p) (z : X w) (x : X v) :
    evolve F (p.snoc e) (snocDefect (e := e) d z) x = F u w e (evolve F p d x) + z := by
  rw [evolve, prefixDefect_snocDefect, lastDefect_snocDefect]

private theorem propagate_cast (a b : Σ t, Path Edge t w) (h : a = b) (z : X a.1) :
    propagate F a.2 z = propagate F b.2 (cast (congrArg (fun q => X q.1) h) z) := by
  cases h
  rfl

/-- In the full path, an earlier arrival also traverses the newly appended edge. -/
theorem propagate_suffix_castSucc (p : Path Edge v u) (e : Edge u w)
    (d : ArrivalDefect X (p.snoc e)) (i : Fin p.length) :
    propagate F ((p.snoc e).suffixAfter i.castSucc).2 (d i.castSucc) =
      F _ _ e (propagate F (p.suffixAfter i).2 (prefixDefect d i)) :=
  propagate_cast F _ _ (p.suffixAfter_castSucc e i) _

/-- The final arrival travels through the identity suffix. -/
theorem propagate_suffix_last (p : Path Edge v u) (e : Edge u w)
    (d : ArrivalDefect X (p.snoc e)) :
    propagate F ((p.snoc e).suffixAfter (Fin.last p.length)).2 (d (Fin.last p.length)) =
      lastDefect d :=
  propagate_cast F _ _ (p.suffixAfter_last e) _

/-- Exact variation of constants over a typed history, with one suffix per arrival. -/
theorem evolve_eq_propagate_add_sum (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    evolve F p d x = propagate F p x + ∑ i, propagate F (p.suffixAfter i).2 (d i) := by
  induction p with
  | nil => simp [Path.length, evolve]
  | snoc p e ih =>
    rw [evolve, ih, map_add, map_sum, Fin.sum_univ_castSucc]
    simp only [propagate_snoc, add_assoc, propagate_suffix_castSucc, propagate_suffix_last]

/-- The difference of two evolutions on a shared path is driven by the difference of their arrivals. -/
theorem evolve_sub_evolve (p : Path Edge v w) (a b : ArrivalDefect X p) (x y : X v) :
    evolve F p a x - evolve F p b y = evolve F p (fun i => a i - b i) (x - y) := by
  simp only [evolve_eq_propagate_add_sum, map_sub, Finset.sum_sub_distrib]
  abel

/-- Shared registered loads cancel even when the two trajectories start at different states. -/
theorem same_load_error (p : Path Edge v w) (load d : ArrivalDefect X p) (x y : X v) :
    evolve F p (fun i => load i + d i) x - evolve F p load y = evolve F p d (x - y) := by
  rw [evolve_sub_evolve]
  simp

/-- The triangle inequality is applied in the single terminal space, after each arrival propagates. -/
theorem norm_evolve_le_sum (n : ∀ v, Seminorm ℝ (X v))
    (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    n w (evolve F p d x) ≤
      n w (propagate F p x) + ∑ i, n w (propagate F (p.suffixAfter i).2 (d i)) := by
  rw [evolve_eq_propagate_add_sum]
  exact (map_add_le_add (n w) _ _).trans <| add_le_add le_rfl <|
    Finset.le_sum_of_subadditive (n w) (map_zero _).le (map_add_le_add _) _ _

/-- Use the identity gain for an empty suffix and the endpoint comparison for each nonempty suffix. -/
noncomputable def gain (alpha beta : V → ℝ) {v w : V} (p : Path Edge v w) : ℝ :=
  match p with
  | .nil => 1
  | .snoc _ _ => Real.sqrt (beta v / alpha w)

@[simp] theorem gain_nil (alpha beta : V → ℝ) :
    gain alpha beta (.nil : Path Edge v v) = 1 := rfl

@[simp] theorem gain_snoc (alpha beta : V → ℝ) (p : Path Edge v u) (e : Edge u w) :
    gain alpha beta (p.snoc e) = Real.sqrt (beta v / alpha w) := rfl

/-- The coefficient for the last injected defect is exactly one. -/
@[simp] theorem gain_suffix_last (alpha beta : V → ℝ) (p : Path Edge v u) (e : Edge u w) :
    gain alpha beta ((p.snoc e).suffixAfter (Fin.last p.length)).2 = 1 := by
  rw [p.suffixAfter_last]
  rfl

/-- Uniform radius factor on a finite, nonempty menu of registered phase nodes. -/
noncomputable def familyGain [Fintype V] [Nonempty V] (alpha beta : V → ℝ) : ℝ :=
  max 1 (Real.sqrt ((Finset.univ.sup' Finset.univ_nonempty beta) /
    (Finset.univ.inf' Finset.univ_nonempty alpha)))

/-- Pointwise comparisons of the physical and phase energies on every declared coefficient
space. For masses and phase matrices, `H v x` and `P v x` are their diagonal evaluations. -/
structure Certificate (H P : (v : V) → X v → ℝ) (alpha beta : V → ℝ) : Prop where
  alpha_pos : ∀ v, 0 < alpha v
  beta_pos : ∀ v, 0 < beta v
  lower : ∀ v x, alpha v * H v x ≤ P v x
  upper : ∀ v x, P v x ≤ beta v * H v x
  edge_le : ∀ {v w} (e : Edge v w) (x : X v), P w (F v w e x) ≤ P v x

namespace Certificate

variable {F} {H P : (v : V) → X v → ℝ} {alpha beta : V → ℝ}
variable (c : Certificate F H P alpha beta)
include c

/-- The combined-edge checks imply phase-energy descent on every legal subpath. -/
theorem phase_propagate_le (p : Path Edge v w) (x : X v) :
    P w (propagate F p x) ≤ P v x := by
  induction p with
  | nil => exact le_rfl
  | snoc p e ih => exact (c.edge_le e _).trans ih

/-- The squared physical gain uses the initial upper comparison and the final lower comparison. -/
theorem physical_propagate_le (p : Path Edge v w) (x : X v) :
    H w (propagate F p x) ≤ (beta v / alpha w) * H v x := by
  have h := (c.lower w _).trans ((c.phase_propagate_le p x).trans (c.upper v x))
  calc
    H w (propagate F p x) ≤ (beta v * H v x) / alpha w :=
      (le_div_iff₀ (c.alpha_pos w)).2 (by rwa [mul_comm _ (alpha w)])
    _ = (beta v / alpha w) * H v x := by ring

variable (n : ∀ v, Seminorm ℝ (X v)) (sq_norm : ∀ v x, (n v x) ^ 2 = H v x)
include sq_norm

/-- A seminorm whose square evaluates the registered mass gives the physical norm gain. -/
theorem norm_propagate_le (p : Path Edge v w) (x : X v) :
    n w (propagate F p x) ≤ Real.sqrt (beta v / alpha w) * n v x := by
  apply (sq_le_sq₀ (apply_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _))).1
  rw [mul_pow, Real.sq_sqrt (div_nonneg (c.beta_pos v).le (c.alpha_pos w).le), sq_norm, sq_norm]
  exact c.physical_propagate_le p x

/-- The physical gain on the empty path is the identity factor. -/
theorem norm_propagate_le_gain (p : Path Edge v w) (x : X v) :
    n w (propagate F p x) ≤ gain alpha beta p * n v x := by
  cases p with
  | nil => simp
  | snoc p e => exact c.norm_propagate_le n sq_norm (p.snoc e) x

/-- Each arriving defect is priced in its own mass norm and transported over its own suffix. -/
theorem norm_evolve_le_gains (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    n w (evolve F p d x) ≤ gain alpha beta p * n v x +
      ∑ i, gain alpha beta (p.suffixAfter i).2 * n (p.suffixAfter i).1 (d i) := by
  refine (norm_evolve_le_sum F n p d x).trans <|
    add_le_add (c.norm_propagate_le_gain n sq_norm p x) ?_
  exact Finset.sum_le_sum fun i _ => c.norm_propagate_le_gain n sq_norm (p.suffixAfter i).2 (d i)

/-- Uniform endpoint comparisons give a single radius independent of the length of the history. -/
theorem norm_evolve_le_uniform {L : ℝ} (hL : 0 ≤ L)
    (comparisons : ∀ a b, beta a / alpha b ≤ L ^ 2)
    (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    n w (evolve F p d x) ≤ L * (n v x + ∑ i, n (p.suffixAfter i).1 (d i)) := by
  have bound {a b} (q : Path Edge a b) (z : X a) : n b (propagate F q z) ≤ L * n a z :=
    (c.norm_propagate_le n sq_norm q z).trans <|
      mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 ⟨hL, comparisons a b⟩) (apply_nonneg _ _)
  rw [mul_add, Finset.mul_sum]
  refine (norm_evolve_le_sum F n p d x).trans (add_le_add (bound p x) ?_)
  exact Finset.sum_le_sum fun i _ => bound (p.suffixAfter i).2 (d i)

/-- Family-wide bounds on the node comparisons suffice for all histories and all arrivals. -/
theorem norm_evolve_le_of_bounds {a b : ℝ} (ha : 0 < a)
    (lower : ∀ t, a ≤ alpha t) (upper : ∀ s, beta s ≤ b)
    (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    n w (evolve F p d x) ≤ max 1 (Real.sqrt (b / a)) *
      (n v x + ∑ i, n (p.suffixAfter i).1 (d i)) := by
  have hb := (c.beta_pos v).le.trans (upper v)
  refine c.norm_evolve_le_uniform n sq_norm ((Real.sqrt_nonneg _).trans (le_max_right _ _)) ?_ p d x
  intro s t
  calc
    beta s / alpha t ≤ b / a := div_le_div₀ hb (upper s) ha (lower t)
    _ = Real.sqrt (b / a) ^ 2 := (Real.sq_sqrt (div_nonneg hb ha.le)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _

/-- A finite menu supplies the upper and lower comparisons by taking its extrema. -/
theorem norm_evolve_le_finite [Fintype V] [Nonempty V]
    (p : Path Edge v w) (d : ArrivalDefect X p) (x : X v) :
    n w (evolve F p d x) ≤ familyGain alpha beta *
      (n v x + ∑ i, n (p.suffixAfter i).1 (d i)) :=
  c.norm_evolve_le_of_bounds n sq_norm ((Finset.lt_inf'_iff _).2 fun i _ => c.alpha_pos i)
    (fun i => Finset.inf'_le alpha (Finset.mem_univ i))
    (fun i => Finset.le_sup' beta (Finset.mem_univ i)) p d x

end Certificate

end Max.RemeshingPhaseCertificate

/-- info: 'Max.RemeshingPhaseCertificate.propagate_suffix_last' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPhaseCertificate.propagate_suffix_last

/-- info: 'Max.RemeshingPhaseCertificate.evolve_eq_propagate_add_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPhaseCertificate.evolve_eq_propagate_add_sum

/-- info: 'Max.RemeshingPhaseCertificate.same_load_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPhaseCertificate.same_load_error

/-- info: 'Max.RemeshingPhaseCertificate.Certificate.physical_propagate_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPhaseCertificate.Certificate.physical_propagate_le

/-- info: 'Max.RemeshingPhaseCertificate.Certificate.norm_evolve_le_gains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPhaseCertificate.Certificate.norm_evolve_le_gains

/-- info: 'Max.RemeshingPhaseCertificate.Certificate.norm_evolve_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPhaseCertificate.Certificate.norm_evolve_le_uniform

/-- info: 'Max.RemeshingPhaseCertificate.Certificate.norm_evolve_le_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingPhaseCertificate.Certificate.norm_evolve_le_finite
