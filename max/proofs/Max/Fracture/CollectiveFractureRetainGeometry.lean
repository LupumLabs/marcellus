import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Max.Fracture.CollectiveFractureEnvelope

/-! Geometry of one retained scalar spring and an exact cap-growth example. -/

namespace Max.CollectiveFracture.RetainGeometry

noncomputable section

set_option autoImplicit false

open Set Filter Topology
open scoped Classical

/-- The descendant cost at `y` plus a retained spring from parent `x`. -/
def objective (f : ℝ → ℝ) (k x y : ℝ) : ℝ := f y + k * (x - y) ^ 2 / 2

def Minimizes (f : ℝ → ℝ) (k x y : ℝ) : Prop :=
  ∀ z, objective f k x y ≤ objective f k x z

theorem Minimizes.isLocalMin {f : ℝ → ℝ} {k x y : ℝ} (h : Minimizes f k x y) :
    IsLocalMin (objective f k x) y := Filter.Eventually.of_forall h

/-- Every pair of minimizers at strictly ordered parents is ordered, including tied choices. -/
theorem minimizers_ordered {f : ℝ → ℝ} {k x₁ x₂ y₁ y₂ : ℝ}
    (hk : 0 < k) (hx : x₁ < x₂) (h₁ : Minimizes f k x₁ y₁)
    (h₂ : Minimizes f k x₂ y₂) : y₁ ≤ y₂ := by
  have a := h₁ y₂
  have b := h₂ y₁
  unfold objective at a b
  have h : 0 ≤ (k * (x₂ - x₁)) * (y₂ - y₁) := by nlinarith only [a, b]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (mul_pos hk (sub_pos.mpr hx)))

/-- Between two uses of an input interval, every minimizer lies in that same interval. -/
theorem intermediate_minimizer_mem {f : ℝ → ℝ} {k x₁ x x₂ y₁ y y₂ : ℝ}
    {s : Set ℝ} (hs : s.OrdConnected) (hk : 0 < k) (hl : x₁ < x) (hr : x < x₂)
    (h₁ : Minimizes f k x₁ y₁) (h : Minimizes f k x y) (h₂ : Minimizes f k x₂ y₂)
    (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) : y ∈ s :=
  hs.out hy₁ hy₂ ⟨minimizers_ordered hk hl h₁ h, minimizers_ordered hk hr h h₂⟩

/-- Under attainment the parent coordinates using a given child interval form an interval.
At the endpoints a choice suffices, while in the interior every minimizer qualifies. -/
theorem parent_support_ordConnected {f : ℝ → ℝ} {k : ℝ} {s : Set ℝ}
    (hk : 0 < k) (hs : s.OrdConnected) (attains : ∀ x, ∃ y, Minimizes f k x y) :
    {x | ∃ y ∈ s, Minimizes f k x y}.OrdConnected := by
  apply Set.ordConnected_of_Ioo
  rintro x₁ ⟨y₁, hy₁, h₁⟩ x₂ ⟨y₂, hy₂, h₂⟩ _ x ⟨hl, hr⟩
  obtain ⟨y, hy⟩ := attains x
  exact ⟨y, intermediate_minimizer_mem hs hk hl hr h₁ hy h₂ hy₁ hy₂, hy⟩

/-- Coefficients of a full-domain real polynomial of degree at most two. -/
@[ext] structure Quadratic where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Quadratic

def val (p : Quadratic) (y : ℝ) : ℝ := p.a * y ^ 2 + p.b * y + p.c

def slope (p : Quadratic) (t : ℝ) : ℝ := 2 * p.a * t + p.b

def constant (c : ℝ) : Quadratic := ⟨0, 0, c⟩

def centered (a m c : ℝ) : Quadratic := ⟨a, -2 * a * m, c + a * m ^ 2⟩

@[simp] theorem val_constant (c x : ℝ) : (constant c).val x = c := by simp [val, constant]

theorem val_centered (a m c x : ℝ) : (centered a m c).val x = c + a * (x - m) ^ 2 := by
  unfold val centered
  ring

theorem val_shift (p : Quadratic) (t h : ℝ) :
    p.val (t + h) = p.val t + p.slope t * h + p.a * h ^ 2 := by
  unfold val slope
  ring

theorem hasDerivAt_val (p : Quadratic) (t : ℝ) : HasDerivAt p.val (p.slope t) t := by
  rw [show p.slope t = p.a * ((2 : ℝ) * t ^ (2 - 1 : ℕ) * 1) + p.b * 1 by
    unfold slope; norm_num; ring]
  exact ((((hasDerivAt_id t).pow 2).const_mul p.a).add
    ((hasDerivAt_id t).const_mul p.b)).add_const p.c

/-- A common tie and weak opposite ordering at symmetric neighboring points already force
a strict downward corner between distinct quadratics. -/
theorem switch_slopes {p q : Quadratic} {t h : ℝ} (different : p ≠ q)
    (meet : p.val t = q.val t) (hh : 0 < h)
    (left : p.val (t - h) ≤ q.val (t - h))
    (right : q.val (t + h) ≤ p.val (t + h)) : q.slope t < p.slope t := by
  rw [sub_eq_add_neg, val_shift, val_shift, meet] at left
  rw [val_shift, val_shift, meet] at right
  have l : (p.a - q.a) * h ^ 2 ≤ (p.slope t - q.slope t) * h := by
    nlinarith only [left]
  have r : -((p.a - q.a) * h ^ 2) ≤ (p.slope t - q.slope t) * h := by
    nlinarith only [right]
  by_contra! hs
  have hs0 : (p.slope t - q.slope t) * h = 0 :=
    le_antisymm (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hh.le) (by linarith)
  have ha0 : (p.a - q.a) * h ^ 2 = 0 := by linarith
  have ha : p.a = q.a := sub_eq_zero.mp
    ((mul_eq_zero.mp ha0).resolve_right (pow_ne_zero 2 hh.ne'))
  have hs' : p.slope t = q.slope t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hs0).resolve_right hh.ne')
  have hb : p.b = q.b := by simpa [slope, ha] using hs'
  have hc : p.c = q.c := by simpa [val, ha, hb] using meet
  exact different (Quadratic.ext ha hb hc)

end Quadratic

/-- Two smooth full-domain upper branches that touch a lower envelope at a local minimum of
its retained objective must have the same slope at the point of contact. -/
theorem touching_slopes_eq_at_localMin {f : ℝ → ℝ} {p q : Quadratic} {k x t : ℝ}
    (hp : ∀ y, f y ≤ p.val y) (hq : ∀ y, f y ≤ q.val y)
    (hpt : f t = p.val t) (hqt : f t = q.val t)
    (hm : IsLocalMin (objective f k x) t) : p.slope t = q.slope t := by
  have lift (r : Quadratic) (bound : ∀ y, f y ≤ r.val y) (at_t : f t = r.val t) :
      IsLocalMin (objective r.val k x) t := by
    change ∀ᶠ z in 𝓝 t, objective r.val k x t ≤ objective r.val k x z
    filter_upwards [show ∀ᶠ z in 𝓝 t, objective f k x t ≤ objective f k x z from hm] with z hz
    dsimp [objective] at hz ⊢
    rw [← at_t]
    exact hz.trans (add_le_add (bound z) le_rfl)
  have hd : DifferentiableAt ℝ (fun y : ℝ => k * (x - y) ^ 2 / 2) t := by fun_prop
  have station (r : Quadratic) (hlocal : IsLocalMin (objective r.val k x) t) :
      r.slope t + deriv (fun y : ℝ => k * (x - y) ^ 2 / 2) t = 0 :=
    hlocal.hasDerivAt_eq_zero ((r.hasDerivAt_val t).add hd.hasDerivAt)
  linarith only [station p (lift p hp hpt), station q (lift q hq hqt)]

/-- No retained objective, for any parent, has a local minimum at a genuine switch. -/
theorem no_localMin_at_switch {f : ℝ → ℝ} {p q : Quadratic} {k x t h : ℝ}
    (hp : ∀ y, f y ≤ p.val y) (hq : ∀ y, f y ≤ q.val y)
    (hpt : f t = p.val t) (hqt : f t = q.val t) (different : p ≠ q) (hh : 0 < h)
    (left : p.val (t - h) ≤ q.val (t - h)) (right : q.val (t + h) ≤ p.val (t + h)) :
    ¬ IsLocalMin (objective f k x) t := by
  intro hm
  exact (Quadratic.switch_slopes different (hpt.symm.trans hqt) hh left right).ne'
    (touching_slopes_eq_at_localMin hp hq hpt hqt hm)

/-- A value with a global lower bound and an actual minimizing child coordinate. -/
def RetainedAt (f : ℝ → ℝ) (k x v : ℝ) : Prop :=
  (∀ y, v ≤ objective f k x y) ∧ ∃ y, objective f k x y = v

theorem RetainedAt.exists_minimizer {f : ℝ → ℝ} {k x v : ℝ} (h : RetainedAt f k x v) :
    ∃ y, Minimizes f k x y := by
  obtain ⟨y, hy⟩ := h.2
  exact ⟨y, fun z => hy.trans_le (h.1 z)⟩

/-- A full-domain branch touching at an optimal child gives the true retained value. -/
theorem retainedAt_eq_of_touch {f q : ℝ → ℝ} {k x y a b : ℝ}
    (upper : ∀ z, f z ≤ q z) (touch : f y = q y) (hy : Minimizes f k x y)
    (hf : RetainedAt f k x a) (hq : RetainedAt q k x b) : a = b := by
  obtain ⟨u, hu⟩ := hf.2
  obtain ⟨v, hv⟩ := hq.2
  have at_y : objective f k x y = a := le_antisymm ((hy u).trans_eq hu) (hf.1 y)
  have same : objective f k x y = objective q k x y := by simp only [objective, touch]
  exact le_antisymm ((hf.1 v).trans ((add_le_add (upper v) le_rfl).trans_eq hv))
    ((hq.1 y).trans_eq (same.symm.trans at_y))

/-- A branch representing one child interval gives the output at every intermediate parent
between any two uses of that interval. -/
theorem retainedAt_eq_between_uses {f q : ℝ → ℝ} {k x₁ x x₂ y₁ y₂ a b : ℝ}
    {s : Set ℝ} (hk : 0 < k) (hs : s.OrdConnected) (upper : ∀ y, f y ≤ q y)
    (active : ∀ y ∈ s, f y = q y) (hl : x₁ < x) (hr : x < x₂)
    (hy₁ : y₁ ∈ s) (h₁ : Minimizes f k x₁ y₁) (hy₂ : y₂ ∈ s) (h₂ : Minimizes f k x₂ y₂)
    (hf : RetainedAt f k x a) (hq : RetainedAt q k x b) : a = b := by
  obtain ⟨y, hy⟩ := hf.2
  have h : Minimizes f k x y := fun z => hy.trans_le (hf.1 z)
  exact retainedAt_eq_of_touch upper (active y (intermediate_minimizer_mem hs hk hl hr h₁ h h₂ hy₁ hy₂))
    h hf hq

/-- Without the full-domain lower-envelope hypothesis an upward corner can pin a child to zero
throughout a nonempty interval of parents, even for a positive spring. -/
theorem abs_pins_unique {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    Minimizes abs 1 x 0 ∧ ∀ y, Minimizes abs 1 x y → y = 0 := by
  have bound (y : ℝ) : x * y ≤ |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) hy]
    · rw [abs_of_nonpos hy]
      nlinarith only [mul_nonneg (show 0 ≤ 1 + x by linarith [hx.1]) (neg_nonneg.mpr hy)]
  have gap (y : ℝ) : objective abs 1 x 0 + y ^ 2 / 2 ≤ objective abs 1 x y := by
    dsimp [objective]
    rw [abs_zero, sub_zero]
    nlinarith only [bound y]
  constructor
  · intro y
    exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg y) zero_le_two)).trans (gap y)
  · intro y hy
    have h := (gap y).trans (hy 0)
    by_contra hne
    nlinarith only [h, sq_pos_of_ne_zero hne]

theorem retainedAt_min {f g : ℝ → ℝ} {k x a b : ℝ}
    (hf : RetainedAt f k x a) (hg : RetainedAt g k x b) :
    RetainedAt (fun y => min (f y) (g y)) k x (min a b) := by
  have split_min (y : ℝ) : objective (fun z => min (f z) (g z)) k x y =
      min (objective f k x y) (objective g k x y) := by simp only [objective, min_add_add_right]
  constructor
  · intro y
    rw [split_min]
    exact min_le_min (hf.1 y) (hg.1 y)
  · rcases le_total a b with hab | hba
    · obtain ⟨y, hy⟩ := hf.2
      exact ⟨y, by rw [split_min, hy, min_eq_left (hab.trans (hg.1 y)), min_eq_left hab]⟩
    · obtain ⟨y, hy⟩ := hg.2
      exact ⟨y, by rw [split_min, hy, min_eq_right (hba.trans (hf.1 y)), min_eq_right hba]⟩

/-- One polynomial represents the value throughout an open neighborhood of the coordinate. -/
def LocallyQuadratic (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ (p : Quadratic) (l r : ℝ), l < t ∧ t < r ∧ ∀ z, l < z → z < r → f z = p.val z

/-- Genuine junctions of a piecewise-quadratic real function. -/
def junctions (f : ℝ → ℝ) : Set ℝ := {t | ¬LocallyQuadratic f t}

/-- With an attained envelope, covering input intervals, and an actual output junction between
each two sample parents, the number of sampled output intervals is bounded by the number
of input intervals. Different input intervals may carry identical polynomials. -/
theorem output_sample_bound {ι : Type*} [Fintype ι] {m : ℕ} {k : ℝ} (hk : 0 < k)
    (f out : ℝ → ℝ) (s : ι → Set ℝ) (q : ι → ℝ → ℝ) (Q : ι → Quadratic)
    (convex : ∀ i, (s i).OrdConnected) (upper : ∀ i z, f z ≤ q i z)
    (active : ∀ i z, z ∈ s i → f z = q i z)
    (retains : ∀ x, RetainedAt f k x (out x))
    (branchRetains : ∀ i x, RetainedAt (q i) k x ((Q i).val x))
    (covered : ∀ x y, Minimizes f k x y → ∃ i, y ∈ s i) (parent : Fin m → ℝ)
    (separated : ∀ i j, i < j →
      ∃ t ∈ junctions out, parent i < t ∧ t < parent j) : m ≤ Fintype.card ι := by
  have assigned (i : Fin m) : ∃ j, ∃ y ∈ s j, Minimizes f k (parent i) y := by
    obtain ⟨y, hmin⟩ := (retains (parent i)).exists_minimizer
    obtain ⟨j, hj⟩ := covered (parent i) y hmin
    exact ⟨j, y, hj, hmin⟩
  choose label child memChild optChild using assigned
  have apart {i j : Fin m} (hij : i < j) : label i ≠ label j := by
    intro same
    obtain ⟨t, ht, hl, hr⟩ := separated i j hij
    apply ht
    refine ⟨Q (label i), parent i, parent j, hl, hr, ?_⟩
    intro z h₁ h₂
    apply retainedAt_eq_between_uses hk (convex (label i)) (upper (label i)) (active (label i))
      h₁ h₂ (memChild i) (optChild i) (show child j ∈ s (label i) by rw [same]; exact memChild j)
      (optChild j) (retains z) (branchRetains (label i) z)
  have inj : Function.Injective label := by
    intro i j same
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (apart hij same)
    · exact hij
    · exact False.elim (apart hij same.symm)
  simpa using Fintype.card_le_of_injective label inj

/-- An open interval determines a quadratic's coefficients. -/
theorem quad_eq_on_open {p q : Quadratic} {l r : ℝ} (hlr : l < r)
    (eqOn : ∀ z, l < z → z < r → p.val z = q.val z) : p = q := by
  let t := (l + r) / 2
  let h := (r - l) / 4
  have hh : 0 < h := by dsimp [h]; linarith
  have mid := eqOn t (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  have left := eqOn (t - h) (by dsimp [t, h]; linarith) (by dsimp [t, h]; linarith)
  have right := eqOn (t + h) (by dsimp [t, h]; linarith) (by dsimp [t, h]; linarith)
  by_contra hn
  exact (Quadratic.switch_slopes hn mid hh left.le right.ge).asymm
    (Quadratic.switch_slopes (Ne.symm hn) mid.symm hh left.ge right.le)

private theorem local_congr_right {f g : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (agree : ∀ z, a < z → f z = g z) : LocallyQuadratic f t ↔ LocallyQuadratic g t := by
  have go (F G : ℝ → ℝ) (hfg : ∀ z, a < z → F z = G z)
      (h : LocallyQuadratic F t) : LocallyQuadratic G t := by
    obtain ⟨p, l, r, hl, hr, same⟩ := h
    refine ⟨p, max a l, r, max_lt hat hl, hr, fun z hz hy => ?_⟩
    rw [← hfg z ((le_max_left _ _).trans_lt hz)]
    exact same z ((le_max_right _ _).trans_lt hz) hy
  exact ⟨go f g agree, go g f fun z hz => (agree z hz).symm⟩

/-- Splice successive full polynomials at the given abscissae; ties use the right piece. -/
def splice (p : Quadratic) : List (ℝ × Quadratic) → ℝ → ℝ
  | [], x => p.val x
  | (t, q) :: rest, x => if x < t then p.val x else splice q rest x

def distinctNeighbors (p : Quadratic) : List (ℝ × Quadratic) → Prop
  | [] => True
  | (_, q) :: rest => p ≠ q ∧ distinctNeighbors q rest

/-- For strictly ordered cuts and distinct adjacent coefficients, the listed cuts are exactly
the intrinsic junctions. Consequently redundant descriptions cannot inflate this count. -/
theorem junctions_splice (p : Quadratic) (cuts : List (ℝ × Quadratic))
    (sorted : (cuts.map Prod.fst).Pairwise (· < ·)) (distinct : distinctNeighbors p cuts)
    (t : ℝ) : t ∈ junctions (splice p cuts) ↔ t ∈ cuts.map Prod.fst := by
  induction cuts generalizing p with
  | nil =>
    change (¬LocallyQuadratic (splice p []) t) ↔ t ∈ ([] : List ℝ)
    simp only [List.not_mem_nil, iff_false, not_not]
    exact ⟨p, t - 1, t + 1, by linarith, by linarith, fun _ _ _ => rfl⟩
  | cons first rest ih =>
    obtain ⟨a, q⟩ := first
    change (a :: rest.map Prod.fst).Pairwise (· < ·) at sorted
    obtain ⟨before, sortedRest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨pq, distinctRest⟩ := distinct
    change (¬LocallyQuadratic (splice p ((a, q) :: rest)) t) ↔ t ∈ a :: rest.map Prod.fst
    rcases lt_trichotomy t a with ht | rfl | ht
    · have locally : LocallyQuadratic (splice p ((a, q) :: rest)) t :=
        ⟨p, t - 1, a, by linarith, ht, fun z _ hz => by simp [splice, hz]⟩
      refine iff_of_false (fun h => h locally) ?_
      simp only [List.mem_cons, not_or]
      exact ⟨ht.ne, fun hm => ht.asymm (before t hm)⟩
    · have next_exists : ∃ b, t < b ∧ ∀ z, z < b → splice q rest z = q.val z := by
        cases rest with
        | nil => exact ⟨t + 1, by linarith, fun _ _ => rfl⟩
        | cons first tail =>
          obtain ⟨b, u⟩ := first
          exact ⟨b, before b (by simp), fun z hz => by simp [splice, hz]⟩
      obtain ⟨b, hb, after⟩ := next_exists
      refine ⟨fun _ => List.mem_cons_self, ?_⟩
      rintro _ ⟨w, l, r, hl, hr, hw⟩
      have pl : p = w := quad_eq_on_open hl fun z hzl hzt => by
        simpa only [splice, if_pos hzt] using hw z hzl (hzt.trans hr)
      have qr : q = w := quad_eq_on_open (lt_min hr hb) fun z hzt hzb => by
        have eq_at := hw z (hl.trans hzt) (hzb.trans_le (min_le_left _ _))
        simpa only [splice, if_neg hzt.not_gt, after z (hzb.trans_le (min_le_right _ _))] using eq_at
      exact pq (pl.trans qr.symm)
    · have heq := local_congr_right (f := splice p ((a, q) :: rest)) (g := splice q rest) ht
          (fun z hz => by simp [splice, hz.not_gt])
      rw [heq, List.mem_cons, or_iff_right ht.ne']
      exact ih q sortedRest distinctRest

/-- An intrinsic junction count for a nonredundant finite quadratic partition. -/
theorem junction_count_splice (p : Quadratic) (cuts : List (ℝ × Quadratic))
    (sorted : (cuts.map Prod.fst).Pairwise (· < ·)) (distinct : distinctNeighbors p cuts) :
    (junctions (splice p cuts)).ncard = cuts.length := by
  have as_set : junctions (splice p cuts) = ((cuts.map Prod.fst).toFinset : Set ℝ) := by
    ext t
    simpa only [Finset.mem_coe, List.mem_toFinset] using junctions_splice p cuts sorted distinct t
  rw [as_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup (sorted.imp fun h => h.ne),
    List.length_map]

namespace CapExample

def inputSide (center y : ℝ) : ℝ := 3 / 2 + (y - center) ^ 2 / 2
def inputCenter (y : ℝ) : ℝ := 1 + y ^ 2
def input (y : ℝ) : ℝ := min 3 (min (inputSide (-1) y) (min (inputCenter y) (inputSide 1 y)))

def side (center x : ℝ) : ℝ := 3 / 2 + (50 / 101) * (x - center) ^ 2
def middle (x : ℝ) : ℝ := 1 + (50 / 51) * x ^ 2
def retained (x : ℝ) : ℝ := min 3 (min (side (-1) x) (min (middle x) (side 1 x)))
def cap : ℝ := 151 / 100
def message (x : ℝ) : ℝ := min cap (retained x)

/-- The four complete mask formulas equal the sum of the two anchor-edge costs. -/
theorem input_is_anchor_sum (y : ℝ) :
    input y = min (3 / 2) ((y + 1) ^ 2 / 2) + min (3 / 2) ((y - 1) ^ 2 / 2) := by
  rw [← min_add_add_right, ← min_add_add_left, ← min_add_add_left]
  have h : (y + 1) ^ 2 / 2 + (y - 1) ^ 2 / 2 = inputCenter y := by unfold inputCenter; ring
  have hl : (y + 1) ^ 2 / 2 + 3 / 2 = inputSide (-1) y := by unfold inputSide; ring
  change input y = min (min (3 / 2 + 3 / 2) (inputSide 1 y))
    (min ((y + 1) ^ 2 / 2 + 3 / 2) ((y + 1) ^ 2 / 2 + (y - 1) ^ 2 / 2))
  rw [hl, h, show (3 / 2 + 3 / 2 : ℝ) = 3 by norm_num]
  simp only [input, min_assoc, min_left_comm, min_comm]

private theorem retained_constant (x : ℝ) : RetainedAt (fun _ => 3) 100 x 3 := by
  constructor
  · intro y
    dsimp [objective]
    nlinarith [sq_nonneg (x - y)]
  · exact ⟨x, by simp [objective]⟩

private theorem retained_side (c x : ℝ) : RetainedAt (inputSide c) 100 x (side c x) := by
  have hs (y : ℝ) : objective (inputSide c) 100 x y =
      side c x + (101 / 2) * (y - (100 * x + c) / 101) ^ 2 := by
    unfold objective inputSide side
    ring
  constructor
  · intro y
    rw [hs]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  · exact ⟨(100 * x + c) / 101, by simp [hs]⟩

private theorem retained_middle (x : ℝ) : RetainedAt inputCenter 100 x (middle x) := by
  have hs (y : ℝ) : objective inputCenter 100 x y = middle x + 51 * (y - 50 * x / 51) ^ 2 := by
    unfold objective inputCenter middle
    ring
  constructor
  · intro y
    rw [hs]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  · exact ⟨50 * x / 51, by simp [hs]⟩

/-- The displayed retained envelope is the attained global minimum of the actual child objective. -/
theorem retained_actual (x : ℝ) : RetainedAt input 100 x (retained x) :=
  retainedAt_min (retained_constant x) (retainedAt_min (retained_side (-1) x)
    (retainedAt_min (retained_middle x) (retained_side 1 x)))

/-- Squared distance below a radius characterizes the corresponding open interval. -/
private theorem squared_lt_iff {x c r : ℝ} (hr : 0 ≤ r) :
    (x - c) ^ 2 < r ^ 2 ↔ x ∈ Set.Ioo (c - r) (c + r) := by
  rw [sq_lt_sq, abs_of_nonneg hr, abs_lt]
  change (-r < x - c ∧ x - c < r) ↔ c - r < x ∧ x < c + r
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

def sideRadius : ℝ := Real.sqrt (101 / 5000)
def middleRadius : ℝ := Real.sqrt (2601 / 5000)
def sideWell (c : ℝ) : Set ℝ := Set.Ioo (c - sideRadius) (c + sideRadius)
def middleWell : Set ℝ := Set.Ioo (-middleRadius) middleRadius

theorem radii_bounds :
    (0 < sideRadius ∧ sideRadius < 1 / 6) ∧ (0 < middleRadius ∧ middleRadius < 3 / 4) := by
  unfold sideRadius middleRadius
  constructor <;> constructor
  · exact Real.sqrt_pos.2 (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · exact Real.sqrt_pos.2 (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem side_below (c x : ℝ) : side c x < cap ↔ x ∈ sideWell c := by
  rw [sideWell, ← squared_lt_iff radii_bounds.1.1.le]
  unfold side cap sideRadius
  rw [Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

theorem middle_below (x : ℝ) : middle x < cap ↔ x ∈ middleWell := by
  have h := squared_lt_iff (x := x) (c := 0) radii_bounds.2.1.le
  simp only [sub_zero, zero_sub, zero_add] at h
  rw [middleWell, ← h]
  unfold middle cap middleRadius
  rw [Real.sq_sqrt (by norm_num)]
  constructor <;> intro hx <;> linarith

/-- All six endpoints are strictly ordered. This gives three nonempty, separated open wells. -/
theorem endpoints_ordered :
    -1 - sideRadius < -1 + sideRadius ∧ -1 + sideRadius < -middleRadius ∧
    -middleRadius < middleRadius ∧ middleRadius < 1 - sideRadius ∧
    1 - sideRadius < 1 + sideRadius := by
  obtain ⟨⟨hs, hs'⟩, ⟨hm, hm'⟩⟩ := radii_bounds
  constructor <;> [linarith; constructor] <;> [linarith; constructor] <;>
    [linarith; constructor] <;> linarith

/-- Cutting at the physical charge produces exactly the three open strict-sublevel wells. -/
theorem message_below (x : ℝ) :
    message x < cap ↔ x ∈ sideWell (-1) ∨ x ∈ middleWell ∨ x ∈ sideWell 1 := by
  simp only [message, retained, min_lt_iff, lt_irrefl, false_or, side_below, middle_below,
    show ¬(3 : ℝ) < cap by norm_num [cap]]

/-- Exact values on every well, at every junction, and on all four complement intervals. -/
theorem message_pieces (x : ℝ) :
    message x = if x ∈ sideWell (-1) then side (-1) x else
      if x ∈ middleWell then middle x else if x ∈ sideWell 1 then side 1 x else cap := by
  have cap3 : cap ≤ 3 := by norm_num [cap]
  have ho := endpoints_ordered
  have leftMid : x ∈ sideWell (-1) → x ∉ middleWell := by
    rintro ⟨_, hx⟩ ⟨hy, _⟩
    exact (hx.trans ho.2.1).not_ge hy.le
  have midRight : x ∈ middleWell → x ∉ sideWell 1 := by
    rintro ⟨_, hx⟩ ⟨hy, _⟩
    exact (hx.trans ho.2.2.2.1).not_ge hy.le
  have leftRight : x ∈ sideWell (-1) → x ∉ sideWell 1 := by
    rintro ⟨_, hx⟩ ⟨hy, _⟩
    exact (hx.trans (ho.2.1.trans (ho.2.2.1.trans ho.2.2.2.1))).not_ge hy.le
  by_cases hl : x ∈ sideWell (-1)
  · have hs := (side_below (-1) x).2 hl
    have hm := le_of_not_gt (mt (middle_below x).1 (leftMid hl))
    have hr := le_of_not_gt (mt (side_below 1 x).1 (leftRight hl))
    simp only [if_pos hl, message, retained]
    rw [min_eq_left (le_min (hs.le.trans hm) (hs.le.trans hr)),
      min_eq_right (hs.le.trans cap3), min_eq_right hs.le]
  · by_cases hc : x ∈ middleWell
    · have hs := (middle_below x).2 hc
      have hleft := le_of_not_gt (mt (side_below (-1) x).1 hl)
      have hr := le_of_not_gt (mt (side_below 1 x).1 (midRight hc))
      simp only [if_neg hl, if_pos hc, message, retained]
      rw [min_eq_left (hs.le.trans hr), min_eq_right (hs.le.trans hleft),
        min_eq_right (hs.le.trans cap3), min_eq_right hs.le]
    · by_cases hr : x ∈ sideWell 1
      · have hs := (side_below 1 x).2 hr
        have hleft := le_of_not_gt (mt (side_below (-1) x).1 hl)
        have hmid := le_of_not_gt (mt (middle_below x).1 hc)
        simp only [if_neg hl, if_neg hc, if_pos hr, message, retained]
        rw [min_eq_right (hs.le.trans hmid), min_eq_right (hs.le.trans hleft),
          min_eq_right (hs.le.trans cap3), min_eq_right hs.le]
      · simp only [if_neg hl, if_neg hc, if_neg hr, message, retained]
        exact min_eq_left (le_min cap3 (le_min (not_lt.mp (mt (side_below (-1) x).1 hl))
          (le_min (not_lt.mp (mt (middle_below x).1 hc))
            (not_lt.mp (mt (side_below 1 x).1 hr)))))

def anchorRadius : ℝ := Real.sqrt 3

theorem input_endpoints_ordered :
    -1 - anchorRadius < 1 - anchorRadius ∧ 1 - anchorRadius < -1 + anchorRadius ∧
    -1 + anchorRadius < 1 + anchorRadius := by
  have h : (1 : ℝ) < anchorRadius := Real.lt_sqrt_of_sq_lt (by norm_num)
  constructor <;> [linarith; constructor] <;> linarith

private def anchorCost (c y : ℝ) : ℝ := min (3 / 2) ((y - c) ^ 2 / 2)

private theorem anchor_near (c y : ℝ) (hl : c - anchorRadius ≤ y) (hr : y ≤ c + anchorRadius) :
    anchorCost c y = (y - c) ^ 2 / 2 := by
  apply min_eq_right
  have hs : anchorRadius ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [hs, mul_nonneg (show 0 ≤ anchorRadius - (y - c) by linarith)
    (show 0 ≤ anchorRadius + (y - c) by linarith)]

private theorem anchor_far_left (c y : ℝ) (hy : y ≤ c - anchorRadius) :
    anchorCost c y = 3 / 2 := by
  apply min_eq_left
  have hs : anchorRadius ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ anchorRadius := Real.sqrt_nonneg _
  nlinarith only [hs, mul_nonneg (show 0 ≤ c - y - anchorRadius by linarith)
    (show 0 ≤ c - y + anchorRadius by linarith)]

private theorem anchor_far_right (c y : ℝ) (hy : c + anchorRadius ≤ y) :
    anchorCost c y = 3 / 2 := by
  apply min_eq_left
  have hs : anchorRadius ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ anchorRadius := Real.sqrt_nonneg _
  nlinarith only [hs, mul_nonneg (show 0 ≤ y - c - anchorRadius by linarith)
    (show 0 ≤ y - c + anchorRadius by linarith)]

/-- Exhaustive five-piece input formula, including its four tie points. -/
theorem input_five_pieces (y : ℝ) :
    input y = if y < -1 - anchorRadius then 3 else
      if y < 1 - anchorRadius then inputSide (-1) y else
      if y < -1 + anchorRadius then inputCenter y else
      if y < 1 + anchorRadius then inputSide 1 y else 3 := by
  rw [show input y = anchorCost (-1) y + anchorCost 1 y by
    simpa [anchorCost] using input_is_anchor_sum y]
  obtain ⟨h₁, h₂, h₃⟩ := input_endpoints_ordered
  split
  · rename_i h
    rw [anchor_far_left (-1) y h.le, anchor_far_left 1 y (h.trans h₁).le]
    norm_num
  · rename_i h₄
    split
    · rename_i h
      rw [anchor_near (-1) y (not_lt.mp h₄) (h.trans h₂).le, anchor_far_left 1 y h.le]
      unfold inputSide
      ring
    · rename_i h₅
      split
      · rename_i h
        rw [anchor_near (-1) y (not_lt.mp h₄) h.le, anchor_near 1 y (not_lt.mp h₅) (h.trans h₃).le]
        unfold inputCenter
        ring
      · rename_i h₆
        split
        · rename_i h
          rw [anchor_far_right (-1) y (not_lt.mp h₆), anchor_near 1 y (not_lt.mp h₅) h.le]
          rfl
        · rename_i h
          rw [anchor_far_right (-1) y (not_lt.mp h₆), anchor_far_right 1 y (not_lt.mp h)]
          norm_num

theorem input_minimum : (∀ y, 1 ≤ input y) ∧ input 0 = 1 := by
  constructor
  · intro y
    unfold input inputSide inputCenter
    exact le_min (by norm_num) (le_min (by nlinarith [sq_nonneg (y - -1)])
      (le_min (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg (y - 1)])))
  · norm_num [input, inputSide, inputCenter]

/-- The fixed reset is the physical charge plus the independently checked free-child optimum. -/
theorem physical_cap : cap = 51 / 100 + input 0 := by rw [input_minimum.2]; norm_num [cap]

theorem message_minimum : (∀ x, 1 ≤ message x) ∧ message 0 = 1 := by
  constructor
  · intro x
    unfold message retained side middle cap
    exact le_min (by norm_num) (le_min (by norm_num) (le_min (by nlinarith [sq_nonneg (x - -1)])
      (le_min (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg (x - 1)]))))
  · norm_num [message, retained, side, middle, cap]

/-- The four exact input cuts and the polynomial beginning at each one. -/
def inputCuts : List (ℝ × Quadratic) :=
  [(-1 - anchorRadius, .centered (1 / 2) (-1) (3 / 2)),
   (1 - anchorRadius, .centered 1 0 1),
   (-1 + anchorRadius, .centered (1 / 2) 1 (3 / 2)),
   (1 + anchorRadius, .constant 3)]

/-- The six exact output cuts and the polynomial beginning at each one. -/
def messageCuts : List (ℝ × Quadratic) :=
  [(-1 - sideRadius, .centered (50 / 101) (-1) (3 / 2)),
   (-1 + sideRadius, .constant cap),
   (-middleRadius, .centered (50 / 51) 0 1),
   (middleRadius, .constant cap),
   (1 - sideRadius, .centered (50 / 101) 1 (3 / 2)),
   (1 + sideRadius, .constant cap)]

private theorem input_sorted : (inputCuts.map Prod.fst).Pairwise (· < ·) := by
  simpa only [inputCuts, List.map_cons, List.map_nil, List.pairwise_cons_cons_iff_of_trans,
    List.pairwise_singleton, and_true] using input_endpoints_ordered

private theorem message_sorted : (messageCuts.map Prod.fst).Pairwise (· < ·) := by
  simpa only [messageCuts, List.map_cons, List.map_nil, List.pairwise_cons_cons_iff_of_trans,
    List.pairwise_singleton, and_true] using endpoints_ordered

private theorem input_distinct : distinctNeighbors (.constant 3) inputCuts := by
  norm_num [distinctNeighbors, inputCuts, Quadratic.constant, Quadratic.centered]

private theorem message_distinct : distinctNeighbors (.constant cap) messageCuts := by
  norm_num [distinctNeighbors, messageCuts, Quadratic.constant, Quadratic.centered]

private theorem input_as_splice : input = splice (.constant 3) inputCuts := by
  funext y
  rw [input_five_pieces]
  have side_eq (c : ℝ) : (Quadratic.centered (1 / 2) c (3 / 2)).val y = inputSide c y := by
    rw [Quadratic.val_centered, inputSide]
    ring
  simp only [inputCuts, splice, Quadratic.val_constant, side_eq, Quadratic.val_centered,
    inputCenter, sub_zero, one_mul]

private theorem side_at_left (c : ℝ) : side c (c - sideRadius) = cap := by
  have hs : sideRadius ^ 2 = 101 / 5000 := Real.sq_sqrt (by norm_num)
  unfold side cap
  rw [show c - sideRadius - c = -sideRadius by ring, neg_sq, hs]
  norm_num

private theorem middle_at_left : middle (-middleRadius) = cap := by
  have hs : middleRadius ^ 2 = 2601 / 5000 := Real.sq_sqrt (by norm_num)
  unfold middle cap
  rw [neg_sq, hs]
  norm_num

private theorem message_as_splice : message = splice (.constant cap) messageCuts := by
  funext x
  rw [message_pieces]
  simp only [messageCuts, splice, Quadratic.val_constant, Quadratic.val_centered,
    sub_zero, sideWell, middleWell, Set.mem_Ioo]
  change (if -1 - sideRadius < x ∧ x < -1 + sideRadius then side (-1) x else
    if -middleRadius < x ∧ x < middleRadius then middle x else
    if 1 - sideRadius < x ∧ x < 1 + sideRadius then side 1 x else cap) =
    if x < -1 - sideRadius then cap else if x < -1 + sideRadius then side (-1) x else
    if x < -middleRadius then cap else if x < middleRadius then middle x else
    if x < 1 - sideRadius then cap else if x < 1 + sideRadius then side 1 x else cap
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := endpoints_ordered
  have hl := side_at_left (-1)
  have hc := middle_at_left
  have hr := side_at_left 1
  have leftOrder := lt_trichotomy x (-1 - sideRadius)
  have midOrder := lt_trichotomy x (-middleRadius)
  have rightOrder := lt_trichotomy x (1 - sideRadius)
  grind

theorem input_junctions (x : ℝ) : x ∈ junctions input ↔ x ∈ inputCuts.map Prod.fst := by
  rw [input_as_splice]
  exact junctions_splice _ _ input_sorted input_distinct x

theorem message_junctions (x : ℝ) : x ∈ junctions message ↔ x ∈ messageCuts.map Prod.fst := by
  rw [message_as_splice]
  exact junctions_splice _ _ message_sorted message_distinct x

/-- The counterexample has four intrinsic input junctions and six intrinsic output junctions.
The maximal open quadratic intervals therefore number five and seven, respectively. -/
theorem cap_increases_interval_count :
    (junctions input).ncard + 1 = 5 ∧ (junctions message).ncard + 1 = 7 := by
  rw [input_as_splice, message_as_splice, junction_count_splice _ _ input_sorted input_distinct,
    junction_count_splice _ _ message_sorted message_distinct]
  decide

end CapExample

end

end Max.CollectiveFracture.RetainGeometry

namespace Max.CollectiveFracture.Envelope

/-- The retained envelope has an attained minimum at every parent displacement. -/
theorem retain_geometry (env : Envelope) (k : ℚ) (hk : 0 < k) (x : ℝ) :
    RetainGeometry.RetainedAt (fun y : ℝ => env.eval y) (k : ℝ) x ((env.retain k hk).eval x) := by
  refine ⟨env.retain_le k hk x, ?_⟩
  obtain ⟨y, hy⟩ := env.retain_attained k hk x
  exact ⟨y, hy.symm⟩

end Max.CollectiveFracture.Envelope
