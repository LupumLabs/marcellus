import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! First contact under unequal time refinements. The two readouts use the same
material point. Their physical labels can become available at isolated knots.
Open-cell affine side values and the value owned by a knot are separate data. -/

namespace Navier.AdaptiveDeadline.FirstContactOverlay

set_option autoImplicit false

variable {K X L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Local time partition, including both ends even for a zero-duration window. -/
structure Mesh (K : Type*) [LinearOrder K] (start stop : K) where
  knots : Finset K
  first : start ∈ knots
  last : stop ∈ knots
  inside : ∀ t ∈ knots, start ≤ t ∧ t ≤ stop

variable {start stop : K}

def Mesh.Adjacent (m : Mesh K start stop) (a b : K) : Prop :=
  a ∈ m.knots ∧ b ∈ m.knots ∧ a < b ∧ ∀ v ∈ m.knots, ¬ (a < v ∧ v < b)

omit [IsStrictOrderedRing K] [Field K] in
/-- A point outside the knots lies in the open interval between its two neighboring knots. -/
theorem Mesh.locate (m : Mesh K start stop) (t : K) (ht : start ≤ t) (hs : t ≤ stop)
    (hn : t ∉ m.knots) : ∃ a b, m.Adjacent a b ∧ a < t ∧ t < b := by
  let left := m.knots.filter (fun v => v ≤ t)
  let right := m.knots.filter (fun v => t ≤ v)
  have hl : left.Nonempty := ⟨start, Finset.mem_filter.mpr ⟨m.first, ht⟩⟩
  have hr : right.Nonempty := ⟨stop, Finset.mem_filter.mpr ⟨m.last, hs⟩⟩
  let a := left.max' hl
  let b := right.min' hr
  have ha : a ∈ m.knots ∧ a ≤ t := Finset.mem_filter.mp (left.max'_mem hl)
  have hb : b ∈ m.knots ∧ t ≤ b := Finset.mem_filter.mp (right.min'_mem hr)
  have hat : a < t := lt_of_le_of_ne ha.2 (fun h => hn (h ▸ ha.1))
  have htb : t < b := lt_of_le_of_ne hb.2 (fun h => hn (h ▸ hb.1))
  refine ⟨a, b, ⟨ha.1, hb.1, hat.trans htb, ?_⟩, hat, htb⟩
  intro v hv hbetween
  by_cases hvt : v ≤ t
  · exact (not_lt_of_ge (left.le_max' v (Finset.mem_filter.mpr ⟨hv, hvt⟩))) hbetween.1
  · exact (not_lt_of_ge (right.min'_le v (Finset.mem_filter.mpr ⟨hv, (lt_of_not_ge hvt).le⟩)))
      hbetween.2

/-- A line can be evaluated on either side of its native open cell to check its limiting values. -/
structure Line (K : Type*) where
  slope : K
  offset : K

def Line.eval (p : Line K) (t : K) : K := p.slope * t + p.offset

theorem Line.le_between (p q : Line K) {a b t : K} (ha : a ≤ t) (hb : t ≤ b)
    (hl : p.eval a ≤ q.eval a) (hr : p.eval b ≤ q.eval b) : p.eval t ≤ q.eval t := by
  unfold Line.eval at *
  by_cases h : p.slope ≤ q.slope
  · nlinarith only [hl, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
  · nlinarith only [hr, mul_nonneg (sub_nonneg.mpr (lt_of_not_ge h).le) (sub_nonneg.mpr hb)]

/-- `enabled` records availability of a physical label including the ownership of a seam.
A nonnegative available score is an inclusive contact. -/
structure Readout (X L K : Type*) where
  enabled : X → L → K → Prop
  score : X → L → K → K

def Readout.Hit (r : Readout X L K) (x : X) (label : L) (t : K) : Prop :=
  r.enabled x label t ∧ 0 ≤ r.score x label t

/-- Native open-cell laws at one frozen material point, specified on the chart's own mesh. -/
structure Native (m : Mesh K start stop) (r : Readout X L K) (x : X) where
  enabled : K → K → L → Prop
  law : K → K → L → Line K
  support : ∀ a b, m.Adjacent a b → ∀ label t, a < t → t < b →
    (r.enabled x label t ↔ enabled a b label)
  score : ∀ a b, m.Adjacent a b → ∀ label t, a < t → t < b → r.enabled x label t →
    r.score x label t = (law a b label).eval t

/-- On each positive-length overlap, compare its two directed affine side limits. -/
def OpenLE {m n : Mesh K start stop} {r s : Readout X L K} {x : X}
    (p : Native m r x) (q : Native n s x) : Prop :=
  ∀ a b c d, m.Adjacent a b → n.Adjacent c d → max a c < min b d →
    ∀ label, p.enabled a b label →
      q.enabled c d label ∧
      (p.law a b label).eval (max a c) ≤ (q.law c d label).eval (max a c) ∧
      (p.law a b label).eval (min b d) ≤ (q.law c d label).eval (min b d)

/-- The directed certificate also checks support and actual point values at every native knot.
For a finite label catalogue all certificate checks have finite index sets. -/
structure OverlayLE {m n : Mesh K start stop} {r s : Readout X L K} {x : X}
    (p : Native m r x) (q : Native n s x) : Prop where
  points : ∀ t ∈ m.knots ∪ n.knots, ∀ label, r.enabled x label t →
    s.enabled x label t ∧ r.score x label t ≤ s.score x label t
  cells : OpenLE p q

/-- The finite comparison covers every physical time, even when the chart meshes have
different knots and a label is available only at a knot. -/
theorem OverlayLE.compare {m n : Mesh K start stop} {r s : Readout X L K} {x : X}
    {p : Native m r x} {q : Native n s x} (h : OverlayLE p q)
    {t : K} (ht : start ≤ t) (hs : t ≤ stop) (label : L) (he : r.enabled x label t) :
    s.enabled x label t ∧ r.score x label t ≤ s.score x label t := by
  by_cases hk : t ∈ m.knots ∪ n.knots
  · exact h.points t hk label he
  have hm : t ∉ m.knots := fun hm => hk (Finset.mem_union_left _ hm)
  have hn : t ∉ n.knots := fun hn => hk (Finset.mem_union_right _ hn)
  obtain ⟨a, b, hab, hat, htb⟩ := m.locate t ht hs hm
  obtain ⟨c, d, hcd, hct, htd⟩ := n.locate t ht hs hn
  have hl : max a c < t := max_lt hat hct
  have hr : t < min b d := lt_min htb htd
  have hpe := (p.support _ _ hab label t hat htb).mp he
  obtain ⟨hqe, hleft, hright⟩ := h.cells _ _ _ _ hab hcd (hl.trans hr) label hpe
  have hse := (q.support _ _ hcd label t hct htd).mpr hqe
  refine ⟨hse, ?_⟩
  rw [p.score _ _ hab label t hat htb he, q.score _ _ hcd label t hct htd hse]
  exact Line.le_between _ _ hl.le hr.le hleft hright

theorem OverlayLE.hit {m n : Mesh K start stop} {r s : Readout X L K} {x : X}
    {p : Native m r x} {q : Native n s x} (h : OverlayLE p q)
    {t : K} (ht : start ≤ t) (hs : t ≤ stop) {label : L}
    (hh : r.Hit x label t) : s.Hit x label t := by
  obtain ⟨he, hle⟩ := h.compare ht hs label hh.1
  exact ⟨he, hh.2.trans hle⟩

/-- One live history's first contact on the closed horizon, with every simultaneous label. -/
structure First (r : Readout X L K) (x : X) (start stop t : K) (labels : Set L) : Prop where
  within : start ≤ t ∧ t ≤ stop
  earlier : ∀ u, start ≤ u → u < t → ∀ label, ¬ r.Hit x label u
  attained : ∃ label, r.Hit x label t
  exactly : ∀ label, label ∈ labels ↔ r.Hit x label t

/-- When both first contacts exist, a one-sided upper readout can fire earlier. -/
theorem OverlayLE.first_time_le {m n : Mesh K start stop} {r s : Readout X L K} {x : X}
    {p : Native m r x} {q : Native n s x} (h : OverlayLE p q) {u v : K} {A B : Set L}
    (fr : First r x start stop u A) (fs : First s x start stop v B) : v ≤ u := by
  by_contra! hlt
  obtain ⟨label, hit⟩ := fr.attained
  exact fs.earlier u fr.within.1 hlt label (h.hit fr.within.1 fr.within.2 hit)

/-- Forward comparison carries hits. Reverse comparison rules out earlier and additional
hits. The same witness time and complete label set survive the change of representation. -/
theorem first_iff_of_overlay {m n : Mesh K start stop} {r s : Readout X L K} {x : X}
    {p : Native m r x} {q : Native n s x} (hrs : OverlayLE p q) (hsr : OverlayLE q p)
    (t : K) (labels : Set L) : First r x start stop t labels ↔ First s x start stop t labels := by
  have transfer {r₁ r₂ : Readout X L K}
      (h : ∀ u, start ≤ u → u ≤ stop → ∀ l, r₁.Hit x l u ↔ r₂.Hit x l u)
      (first : First r₁ x start stop t labels) : First r₂ x start stop t labels := by
    obtain ⟨l, hl⟩ := first.attained
    refine ⟨first.within, ?_, ⟨l, (h t first.within.1 first.within.2 l).mp hl⟩, ?_⟩
    · intro u hu hlt l hh
      exact first.earlier u hu hlt l ((h u hu (hlt.le.trans first.within.2) l).mpr hh)
    · intro l
      exact (first.exactly l).trans (h t first.within.1 first.within.2 l)
  have h : ∀ u, start ≤ u → u ≤ stop → ∀ l, r.Hit x l u ↔ s.Hit x l u :=
    fun _ h₁ h₂ _ => ⟨hrs.hit h₁ h₂, hsr.hit h₁ h₂⟩
  exact ⟨transfer h, transfer (fun u h₁ h₂ l => (h u h₁ h₂ l).symm)⟩

namespace Controls

inductive Label where
  | child
  | shared
deriving DecidableEq

/-- A piecewise-affine exchange confined within a parent of mass 3/2. -/
def pulse (t : K) : K := if t ≤ 1/3 then 3*t/4 else 3*(1-t)/8

def child₁ (t : K) : K := 3/4 + pulse t

def child₂ (t : K) : K := 3/4 - pulse t

def probe (t : K) : K := 1 + t

def reservoir (t : K) : K := 2 - t

def coarse : Readout Unit Label K where
  enabled := fun _ _ _ => True
  score := fun _ label t => match label with
    | .child => (3/2)/2 - 1
    | .shared => probe t - 4/3

def refined : Readout Unit Label K where
  enabled := fun _ _ _ => True
  score := fun _ label t => match label with
    | .child => child₁ t - 1
    | .shared => probe t - 4/3

theorem pulse_bounds {t : K} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 ≤ pulse t ∧ pulse t ≤ 1/4 := by
  unfold pulse
  split <;> constructor <;> linarith

/-- Both layouts carry positive masses and total 9/2 throughout the closed window. -/
theorem positive_conservation {t : K} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    0 < child₁ t ∧ 0 < child₂ t ∧ 0 < probe t ∧ 0 < reservoir t ∧
    child₁ t + child₂ t = 3/2 ∧
    3/2 + probe t + reservoir t = 9/2 ∧ child₁ t + child₂ t + probe t + reservoir t = 9/2 := by
  obtain ⟨hl, hu⟩ := pulse_bounds h₀ h₁
  unfold child₁ child₂ probe reservoir
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- At both endpoint transfers each child receives half the parent, and every physical
readout has the same value at the two outer knots. -/
theorem endpoints_agree (label : Label) :
    child₁ (0 : K) = 3/4 ∧ child₂ (0 : K) = 3/4 ∧ child₁ (1 : K) = 3/4 ∧ child₂ (1 : K) = 3/4 ∧
    coarse.score () label (0 : K) = refined.score () label 0 ∧
    coarse.score () label (1 : K) = refined.score () label 1 := by
  cases label <;> norm_num [coarse, refined, child₁, child₂, pulse]

/-- The original chart can be read on a single affine window. -/
def coarseNative (m : Mesh K 0 1) : Native m coarse () where
  enabled := fun _ _ _ => True
  law := fun _ _ label => match label with
    | .child => ⟨0, -1/4⟩
    | .shared => ⟨1, -1/3⟩
  support := by intros; rfl
  score := by
    intro a b h label t ha hb he
    cases label <;> dsimp [coarse, Line.eval, probe] <;> ring

/-- The refined chart admits its actual affine laws on any mesh containing the pulse peak. -/
def refinedNative (m : Mesh K 0 1) (peak : (1/3 : K) ∈ m.knots) : Native m refined () where
  enabled := fun _ _ _ => True
  law := fun a _ label => match label with
    | .child => if a < 1/3 then ⟨3/4, -1/4⟩ else ⟨-3/8, 1/8⟩
    | .shared => ⟨1, -1/3⟩
  support := by intros; rfl
  score := by
    intro a b hab label t hat htb he
    cases label with
    | shared => dsimp [refined, probe, Line.eval]; ring
    | child =>
      by_cases h : a < 1/3
      · have hb : b ≤ 1/3 := le_of_not_gt fun h' => hab.2.2.2 _ peak ⟨h, h'⟩
        simp only [refined, child₁, pulse, if_pos (htb.le.trans hb), if_pos h, Line.eval]
        ring
      · have ht : ¬ t ≤ 1/3 := not_le.mpr ((le_of_not_gt h).trans_lt hat)
        simp only [refined, child₁, pulse, if_neg ht, if_neg h, Line.eval]
        ring

def outerMesh : Mesh K 0 1 where
  knots := {0, 1}
  first := by simp
  last := by simp
  inside := by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
               rcases ht with rfl | rfl <;> constructor <;> norm_num

def peakMesh : Mesh K 0 1 where
  knots := {0, 1/3, 1}
  first := by simp
  last := by simp
  inside := by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
               rcases ht with rfl | rfl | rfl <;> constructor <;> norm_num

theorem coarse_first : First (coarse (K := K)) () 0 1 (1/3) {Label.shared} := by
  refine ⟨by constructor <;> norm_num, ?_, ⟨.shared, ?_⟩, ?_⟩
  · intro u hu hlt label hh
    have h := hh.2
    cases label <;> dsimp [coarse, probe] at h <;> linarith
  · constructor <;> norm_num [coarse, probe]
  · intro label
    cases label <;> norm_num [Readout.Hit, coarse, probe]
    decide

theorem refined_first : First (refined (K := K)) () 0 1 (1/3) Set.univ := by
  refine ⟨by constructor <;> norm_num, ?_, ⟨.shared, ?_⟩, ?_⟩
  · intro u hu hlt label hh
    have h := hh.2
    cases label with
    | child =>
      simp only [refined, child₁, pulse, if_pos hlt.le] at h
      linarith
    | shared =>
      dsimp [refined, probe] at h
      linarith
  · constructor <;> norm_num [refined, probe]
  · intro label
    cases label <;> norm_num [Readout.Hit, refined, probe, child₁, pulse]

/-- An inert extra cut satisfies both directed certificates on an unchanged material readout. -/
theorem unchanged_overlay (m n : Mesh K 0 1) : OverlayLE (coarseNative m) (coarseNative n) := by
  constructor
  · intro t ht label he
    exact ⟨he, le_rfl⟩
  · intro a b c d hab hcd hs label he
    exact ⟨he, le_rfl, le_rfl⟩

/-- The unmatched interior peak adds a simultaneous physical label. -/
theorem fails_overlay :
    ¬ OverlayLE (refinedNative (peakMesh (K := K)) (by simp [peakMesh])) (coarseNative outerMesh) := by
  intro h
  have hc : refined.Hit () Label.child (1/3 : K) := (refined_first.exactly .child).mp (Set.mem_univ _)
  have hs := h.hit (by norm_num) (by norm_num) hc
  have := hs.2
  norm_num [coarse] at this

/-- A physical label available only at the owned seam instant. -/
def seamOnly (armed : Bool) : Readout Unit Unit K where
  enabled := fun _ _ t => armed = true ∧ t = 1/3
  score := fun _ _ _ => 0

def seamNative (armed : Bool) (m : Mesh K 0 1) (hk : (1/3 : K) ∈ m.knots) :
    Native m (seamOnly armed) () where
  enabled := fun _ _ _ => False
  law := fun _ _ _ => ⟨0, 0⟩
  support := by
    intro a b h l t ht hu
    constructor
    · rintro ⟨_, rfl⟩
      exact h.2.2.2 _ hk ⟨ht, hu⟩
    · exact False.elim
  score := by intros; simp [seamOnly, Line.eval]

/-- Every open-cell comparison succeeds for these laws. Changing the owner of the seam
point alone creates a first event. -/
theorem point_owner_control :
    (∀ t : K, t ≠ 1/3 → ((seamOnly true).Hit () () t ↔ (seamOnly false).Hit () () t)) ∧
    (∀ t : K, ¬ (seamOnly false).Hit () () t) ∧
    First (seamOnly true) () (0 : K) 1 (1/3) Set.univ := by
  refine ⟨?_, ?_, ⟨by constructor <;> norm_num, ?_, ?_, ?_⟩⟩
  · intro t ht
    exact ⟨fun hh => False.elim (ht hh.1.2), fun hh => False.elim (ht hh.1.2)⟩
  · intro t
    simp [Readout.Hit, seamOnly]
  · intro u hu ht l hh
    exact ht.ne hh.1.2
  · exact ⟨(), ⟨rfl, rfl⟩, le_rfl⟩
  · intro l
    simp [Readout.Hit, seamOnly]

/-- The omitted point check is the sole failing part of this directed certificate. -/
theorem point_check_essential (m : Mesh K 0 1) (hk : (1/3 : K) ∈ m.knots) :
    OpenLE (seamNative true m hk) (seamNative false m hk) ∧
      ¬ OverlayLE (seamNative true m hk) (seamNative false m hk) := by
  constructor
  · intro a b c d hab hcd hlen l he
    exact he.elim
  · intro h
    have hit : (seamOnly true).Hit () () (1/3 : K) := ⟨⟨rfl, rfl⟩, le_rfl⟩
    exact point_owner_control.2.1 _ (h.hit (by norm_num) (by norm_num) hit)

/-- Open activation admits arbitrarily early positive hits while the initial point is disabled. -/
def openBirth : Readout Unit Unit K where
  enabled := fun _ _ t => 0 < t
  score := fun _ _ _ => 0

theorem open_birth_no_first :
    (∀ t : K, 0 < t → t ≤ 1 → openBirth.Hit () () t) ∧
    (∀ (t : K) (labels : Set Unit), ¬ First openBirth () 0 1 t labels) := by
  refine ⟨fun _ ht _ => ⟨ht, le_rfl⟩, ?_⟩
  intro t labels hf
  obtain ⟨label, hh⟩ := hf.attained
  have ht : 0 < t := hh.1
  have half : 0 < t/2 := by linarith
  exact hf.earlier (t/2) half.le (by linarith) () ⟨half, le_rfl⟩

/-- Two rational bi-affine guards with a common latent material coordinate. -/
def latent : Readout K Bool K where
  enabled := fun _ _ _ => True
  score := fun x label t => if label then (1+x)*t - 1 else 3*t - 1 - x

/-- Each vertex has a hit by half time. The interior history misses both guards throughout
that closed horizon, even though the two families are affine in each variable separately. -/
theorem latent_vertices_miss_interior :
    latent.Hit (0 : K) false (1/3) ∧ latent.Hit (1 : K) true (1/2) ∧
    ∀ t : K, 0 ≤ t → t ≤ 1/2 → ∀ label, ¬ latent.Hit (3/4) label t := by
  refine ⟨by constructor <;> norm_num [latent], by constructor <;> norm_num [latent], ?_⟩
  intro t ht hs label hh
  have h := hh.2
  cases label <;> dsimp [latent] at h <;> linarith

/-- Coverage means a reached guard at some physical time through T for every fixed material
coordinate in [0,1]. Rational data define the sharp quadratic boundary 3T² = 1. -/
theorem latent_deadline_iff {T : K} (h₀ : 0 ≤ T) (h₁ : T ≤ 1) :
    (∀ x : K, 0 ≤ x → x ≤ 1 → ∃ t : K, 0 ≤ t ∧ t ≤ T ∧ ∃ label, latent.Hit x label t) ↔
      1 ≤ 3*T^2 := by
  constructor
  · intro covered
    by_contra! hsmall
    let x := 3*T*(1-T)
    have hx₀ : 0 ≤ x := mul_nonneg (mul_nonneg (by norm_num) h₀) (sub_nonneg.mpr h₁)
    have hx₁ : x ≤ 1 := by dsimp [x]; nlinarith [sq_nonneg (T - 1/2)]
    have hstrict : T < 1 := lt_of_le_of_ne h₁ (by rintro rfl; norm_num at hsmall)
    have hA : 3*T-1-x < 0 := by dsimp [x]; nlinarith only [hsmall]
    have hB : (1+x)*T-1 < 0 := by
      dsimp [x]
      nlinarith only [mul_neg_of_neg_of_pos (sub_neg.mpr hsmall) (sub_pos.mpr hstrict)]
    obtain ⟨t, _, ht, label, hh⟩ := covered x hx₀ hx₁
    have h := hh.2
    cases label with
    | false => dsimp [latent] at h; linarith
    | true =>
      dsimp [latent] at h
      nlinarith only [h, hB, mul_nonneg (show 0 ≤ 1+x by linarith) (sub_nonneg.mpr ht)]
  · intro hbound x hx₀ hx₁
    refine ⟨T, h₀, le_rfl, ?_⟩
    by_cases ha : 0 ≤ 3*T-1-x
    · exact ⟨false, trivial, ha⟩
    · refine ⟨true, trivial, ?_⟩
      change 0 ≤ (1+x)*T-1
      have hdiff : 0 ≤ 1+x-3*T := by linarith
      nlinarith only [hbound, mul_nonneg hdiff h₀]

end Controls

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Mesh.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.locate

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.OverlayLE.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OverlayLE.compare

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.OverlayLE.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OverlayLE.hit

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.OverlayLE.first_time_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OverlayLE.first_time_le

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.first_iff_of_overlay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_iff_of_overlay

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.positive_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.positive_conservation

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.endpoints_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.endpoints_agree

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.coarse_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.coarse_first

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.refined_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.refined_first

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.unchanged_overlay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.unchanged_overlay

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.fails_overlay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.fails_overlay

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.point_owner_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.point_owner_control

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.point_check_essential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.point_check_essential

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.open_birth_no_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.open_birth_no_first

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.latent_vertices_miss_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.latent_vertices_miss_interior

/-- info: 'Navier.AdaptiveDeadline.FirstContactOverlay.Controls.latent_deadline_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.latent_deadline_iff

end Navier.AdaptiveDeadline.FirstContactOverlay
