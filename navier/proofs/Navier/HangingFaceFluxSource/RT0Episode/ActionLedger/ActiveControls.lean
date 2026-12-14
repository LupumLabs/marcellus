import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ClockBinding
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PotentialLower

/-! # Exact controls at active state and rate constraints

A control is a list of physical-time panels. Each panel has a start, a positive duration and
two rational polynomials, coefficients ascending, in the local parameter
`u = (t - start) / duration`. Consecutive panels abut and agree in position. The facts are
stated for the physical route in the staged three-square model of `PotentialLower.Staged`.
-/

open MeasureTheory Set
open scoped Polynomial NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ActiveControls

open PotentialLower (Coord rate AC Cell)
open ChordTiming (value)

noncomputable section

/-! ## Panels and routes -/

/-- Rational coefficients in ascending degree. -/
noncomputable def poly : List ℚ → ℚ[X]
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * poly cs

@[simp] theorem value_poly_nil (u : ℝ) : value (poly []) u = 0 := by simp [poly, value]

@[simp] theorem value_poly_cons (c : ℚ) (cs : List ℚ) (u : ℝ) :
    value (poly (c :: cs)) u = c + u * value (poly cs) u := by simp [poly, value]

@[simp] theorem value_derivative_nil (u : ℝ) : value (poly []).derivative u = 0 := by
  simp [poly, value]

@[simp] theorem value_derivative_cons (c : ℚ) (cs : List ℚ) (u : ℝ) :
    value (poly (c :: cs)).derivative u =
      value (poly cs) u + u * value (poly cs).derivative u := by
  simp [poly, value, Polynomial.derivative_mul]

theorem value_hasDerivAt (p : ℚ[X]) (u : ℝ) :
    HasDerivAt (value p) (value p.derivative u) u := by
  have h := (p.map (Rat.castHom ℝ)).hasDerivAt u
  rw [Polynomial.derivative_map] at h
  exact h

theorem value_contDiff (p : ℚ[X]) : ContDiff ℝ 1 (value p) := by
  have same : value p = fun x : ℝ => Polynomial.aeval x p := by
    funext x
    rw [value, Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  rw [same]
  exact p.contDiff_aeval 1

/-- One physical-time panel of a submitted route. -/
structure Panel where
  start : ℝ
  duration : ℝ
  first : List ℚ
  second : List ℚ

namespace Panel

def finish (p : Panel) : ℝ := p.start + p.duration

def parameter (p : Panel) (t : ℝ) : ℝ := (t - p.start) / p.duration

/-- Position in the local parameter. -/
def point (p : Panel) (u : ℝ) : Coord := (value (poly p.first) u, value (poly p.second) u)

/-- Derivative in the local parameter. The physical rate divides it by the duration. -/
def velocity (p : Panel) (u : ℝ) : Coord :=
  (value (poly p.first).derivative u, value (poly p.second).derivative u)

def path (p : Panel) (t : ℝ) : Coord := p.point (p.parameter t)

theorem parameter_mem {p : Panel} (hd : 0 < p.duration) {t : ℝ}
    (ht : t ∈ Icc p.start p.finish) :
    p.parameter t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
    (div_le_one hd).2 (by have := ht.2; unfold finish at this; linarith)⟩

theorem parameter_start (p : Panel) : p.parameter p.start = 0 := by simp [parameter]

theorem parameter_finish {p : Panel} (hd : 0 < p.duration) : p.parameter p.finish = 1 := by
  simp [parameter, finish, hd.ne']

theorem path_start (p : Panel) : p.path p.start = p.point 0 := by
  rw [path, parameter_start]

theorem path_finish {p : Panel} (hd : 0 < p.duration) : p.path p.finish = p.point 1 := by
  rw [path, parameter_finish hd]

theorem path_hasDerivAt (p : Panel) (t : ℝ) :
    HasDerivAt (fun s => (p.path s).1) ((p.velocity (p.parameter t)).1 / p.duration) t ∧
      HasDerivAt (fun s => (p.path s).2) ((p.velocity (p.parameter t)).2 / p.duration) t := by
  have inner : HasDerivAt p.parameter (1 / p.duration) t := by
    show HasDerivAt (fun s => (s - p.start) / p.duration) _ t
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const p.start).div_const p.duration
  constructor
  · have h := (value_hasDerivAt (poly p.first) (p.parameter t)).comp t inner
    simpa only [path, point, velocity, Function.comp_def, mul_one_div] using h
  · have h := (value_hasDerivAt (poly p.second) (p.parameter t)).comp t inner
    simpa only [path, point, velocity, Function.comp_def, mul_one_div] using h

/-- The physical rate is the local velocity divided by the duration, at every time. -/
theorem rate_path (p : Panel) (t : ℝ) :
    rate p.path t = ((p.velocity (p.parameter t)).1 / p.duration,
      (p.velocity (p.parameter t)).2 / p.duration) := by
  obtain ⟨h₁, h₂⟩ := p.path_hasDerivAt t
  simp only [rate, h₁.deriv, h₂.deriv]

theorem lipschitz (p : Panel) (a b : ℝ) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fun t => (p.path t).1) (Icc a b) ∧
      LipschitzOnWith K (fun t => (p.path t).2) (Icc a b) := by
  have param : ContDiff ℝ 1 p.parameter := by
    unfold parameter
    fun_prop
  have smooth₁ : ContDiff ℝ 1 (fun t => (p.path t).1) := (value_contDiff _).comp param
  have smooth₂ : ContDiff ℝ 1 (fun t => (p.path t).2) := (value_contDiff _).comp param
  obtain ⟨K₁, h₁⟩ := smooth₁.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc a b) isCompact_Icc
  obtain ⟨K₂, h₂⟩ := smooth₂.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc a b) isCompact_Icc
  exact ⟨max K₁ K₂, h₁.weaken (le_max_left _ _), h₂.weaken (le_max_right _ _)⟩

end Panel

/-- The left function up to and including the seam, the right one afterwards. -/
def glue (τ : ℝ) (f g : ℝ → Coord) (t : ℝ) : Coord := if t ≤ τ then f t else g t

theorem glue_left {τ t : ℝ} {f g : ℝ → Coord} (h : t ≤ τ) : glue τ f g t = f t :=
  if_pos h

theorem glue_right {τ t : ℝ} {f g : ℝ → Coord} (h : τ < t) : glue τ f g t = g t :=
  if_neg (not_le.mpr h)

theorem rate_glue_left {τ t : ℝ} {f g : ℝ → Coord} (h : t < τ) :
    rate (glue τ f g) t = rate f t := by
  have close : glue τ f g =ᶠ[nhds t] f := (gt_mem_nhds h).mono fun _ hs => glue_left hs.le
  have c₁ : (fun u => (glue τ f g u).1) =ᶠ[nhds t] fun u => (f u).1 :=
    close.mono fun _ hs => congrArg Prod.fst hs
  have c₂ : (fun u => (glue τ f g u).2) =ᶠ[nhds t] fun u => (f u).2 :=
    close.mono fun _ hs => congrArg Prod.snd hs
  simp only [rate, c₁.deriv_eq, c₂.deriv_eq]

theorem rate_glue_right {τ t : ℝ} {f g : ℝ → Coord} (h : τ < t) :
    rate (glue τ f g) t = rate g t := by
  have close : glue τ f g =ᶠ[nhds t] g := (lt_mem_nhds h).mono fun _ hs => glue_right hs
  have c₁ : (fun u => (glue τ f g u).1) =ᶠ[nhds t] fun u => (g u).1 :=
    close.mono fun _ hs => congrArg Prod.fst hs
  have c₂ : (fun u => (glue τ f g u).2) =ᶠ[nhds t] fun u => (g u).2 :=
    close.mono fun _ hs => congrArg Prod.snd hs
  simp only [rate, c₁.deriv_eq, c₂.deriv_eq]

private theorem lipschitz_join {f g : ℝ → ℝ} {a τ b : ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc a τ)) (hg : LipschitzOnWith K g (Icc τ b))
    (seam : f τ = g τ) :
    LipschitzOnWith K (fun t => if t ≤ τ then f t else g t) (Icc a b) := by
  have key {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      dist (if x ≤ τ then f x else g x) (if y ≤ τ then f y else g y) ≤ K * dist x y := by
    by_cases hxτ : x ≤ τ
    · by_cases hyτ : y ≤ τ
      · simp only [hxτ, hyτ, if_true]
        exact hf.dist_le_mul x ⟨hx.1, hxτ⟩ y ⟨hy.1, hyτ⟩
      · simp only [hxτ, hyτ, if_true, if_false]
        have hτ : τ ∈ Icc a τ := ⟨hx.1.trans hxτ, le_rfl⟩
        have hτ' : τ ∈ Icc τ b := ⟨le_rfl, (le_of_lt (not_le.mp hyτ)).trans hy.2⟩
        calc dist (f x) (g y) ≤ dist (f x) (f τ) + dist (g τ) (g y) := by
              rw [seam]; exact dist_triangle _ _ _
          _ ≤ K * dist x τ + K * dist τ y :=
              add_le_add (hf.dist_le_mul x ⟨hx.1, hxτ⟩ τ hτ) (hg.dist_le_mul τ hτ' y
                ⟨(not_le.mp hyτ).le, hy.2⟩)
          _ = K * dist x y := by
              rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
                abs_of_nonpos (by linarith [not_le.mp hyτ]), abs_of_nonpos (by linarith)]
              ring
    · have hyτ : ¬ y ≤ τ := fun h => hxτ (hxy.trans h)
      simp only [hxτ, hyτ, if_false]
      exact hg.dist_le_mul x ⟨(not_le.mp hxτ).le, hx.2⟩ y ⟨(not_le.mp hyτ).le, hy.2⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with hxy | hxy
  · exact key hx hy hxy
  · rw [dist_comm, dist_comm x]
    exact key hy hx hxy

/-- Both coordinates are `K`-Lipschitz on the interval. -/
def Lipschitz (r : ℝ → Coord) (a b : ℝ) : Prop :=
  ∃ K : ℝ≥0, LipschitzOnWith K (fun t => (r t).1) (Icc a b) ∧
    LipschitzOnWith K (fun t => (r t).2) (Icc a b)

theorem Lipschitz.ac {r : ℝ → Coord} {a b : ℝ} (h : Lipschitz r a b) (hab : a ≤ b) :
    AC r a b := by
  obtain ⟨K, h₁, h₂⟩ := h
  rw [← uIcc_of_le hab] at h₁ h₂
  exact ⟨h₁.absolutelyContinuousOnInterval, h₂.absolutelyContinuousOnInterval⟩

theorem Lipschitz.glue {f g : ℝ → Coord} {a τ b : ℝ} (hf : Lipschitz f a τ)
    (hg : Lipschitz g τ b)
    (seam : f τ = g τ) : Lipschitz (glue τ f g) a b := by
  obtain ⟨K, f₁, f₂⟩ := hf
  obtain ⟨L, g₁, g₂⟩ := hg
  have e₁ : (fun t => (ActiveControls.glue τ f g t).1) =
      fun t => if t ≤ τ then (f t).1 else (g t).1 := by
    funext t
    simp only [ActiveControls.glue]
    split_ifs <;> rfl
  have e₂ : (fun t => (ActiveControls.glue τ f g t).2) =
      fun t => if t ≤ τ then (f t).2 else (g t).2 := by
    funext t
    simp only [ActiveControls.glue]
    split_ifs <;> rfl
  refine ⟨max K L, ?_, ?_⟩
  · rw [e₁]
    exact lipschitz_join (f₁.weaken (le_max_left K L)) (g₁.weaken (le_max_right K L))
      (congrArg Prod.fst seam)
  · rw [e₂]
    exact lipschitz_join (f₂.weaken (le_max_left K L)) (g₂.weaken (le_max_right K L))
      (congrArg Prod.snd seam)

/-- Panels glued at their finishing seams. The recursive definitions here are noncomputable,
so no compiled recursion auxiliary enters the axiom audit. -/
noncomputable def route : List Panel → ℝ → Coord
  | [] => fun _ => 0
  | [p] => p.path
  | p :: q :: rest => glue p.finish p.path (route (q :: rest))

def startOf : List Panel → ℝ
  | [] => 0
  | p :: _ => p.start

noncomputable def finishOf : List Panel → ℝ
  | [] => 0
  | [p] => p.finish
  | _ :: q :: rest => finishOf (q :: rest)

/-- Interior seams of a route. -/
noncomputable def seams : List Panel → List ℝ
  | p :: q :: rest => p.finish :: seams (q :: rest)
  | _ => []

theorem route_single (p : Panel) : route [p] = p.path := by
  rw [route]

theorem route_cons_cons (p q : Panel) (rest : List Panel) :
    route (p :: q :: rest) = glue p.finish p.path (route (q :: rest)) := by
  rw [route]

theorem finishOf_cons_cons (p q : Panel) (rest : List Panel) :
    finishOf (p :: q :: rest) = finishOf (q :: rest) := by
  rw [finishOf]

theorem seams_cons_cons (p q : Panel) (rest : List Panel) :
    seams (p :: q :: rest) = p.finish :: seams (q :: rest) := by
  rw [seams]

/-- Positive durations, abutting seams and exact position continuity. -/
noncomputable def Chain : List Panel → Prop
  | [] => False
  | [p] => 0 < p.duration
  | p :: q :: rest => 0 < p.duration ∧ p.finish = q.start ∧ p.point 1 = q.point 0 ∧
      Chain (q :: rest)

theorem Chain.start_le_finish : ∀ {ps : List Panel}, Chain ps → startOf ps ≤ finishOf ps
  | [], h => h.elim
  | [p], h => by simp only [startOf, finishOf, Panel.finish]; linarith [show 0 < p.duration from h]
  | p :: q :: rest, ⟨hd, hseam, _, h⟩ => by
      have ih := Chain.start_le_finish h
      simp only [startOf, finishOf] at ih ⊢
      unfold Panel.finish at hseam
      linarith

theorem route_start : ∀ {ps : List Panel}, Chain ps → ∀ {p : Panel}, ps.head? = some p →
    route ps p.start = p.point 0
  | [], h, _, _ => h.elim
  | [q], _, p, hp => by
      cases hp
      rw [route_single]
      exact Panel.path_start _
  | q :: q' :: rest, ⟨hd, _, _, _⟩, p, hp => by
      cases hp
      rw [route_cons_cons, glue_left (by unfold Panel.finish; linarith), Panel.path_start]

/-- Panel membership on the closed local interval gives physical membership. -/
theorem route_mem {S : Set Coord} : ∀ {ps : List Panel}, Chain ps →
    (∀ p ∈ ps, ∀ u ∈ Icc (0 : ℝ) 1, p.point u ∈ S) →
    ∀ t ∈ Icc (startOf ps) (finishOf ps), route ps t ∈ S
  | [], h, _ => h.elim
  | [p], h, local_mem => fun t ht => by
      rw [route_single]
      exact local_mem p (by simp) _ (Panel.parameter_mem h (by simpa [startOf, finishOf] using ht))
  | p :: q :: rest, ⟨hd, hseam, _, h⟩, local_mem => fun t ht => by
      rw [finishOf_cons_cons] at ht
      by_cases early : t ≤ p.finish
      · rw [route_cons_cons, glue_left early]
        exact local_mem p (by simp) _ (Panel.parameter_mem hd ⟨ht.1, early⟩)
      · rw [route_cons_cons, glue_right (not_le.mp early)]
        refine route_mem h (fun p' hp' => local_mem p' (List.mem_cons_of_mem _ hp')) t
          ⟨?_, ht.2⟩
        simp only [startOf]
        linarith [not_le.mp early]

/-- Off the seams, the route rate is a panel rate. -/
theorem route_rate {P : Coord → Prop} : ∀ {ps : List Panel}, Chain ps →
    (∀ p ∈ ps, ∀ u ∈ Icc (0 : ℝ) 1,
      P ((p.velocity u).1 / p.duration, (p.velocity u).2 / p.duration)) →
    ∀ t ∈ Ioo (startOf ps) (finishOf ps), t ∉ seams ps → P (rate (route ps) t)
  | [], h, _ => h.elim
  | [p], h, local_rate => fun t ht _ => by
      rw [route_single, Panel.rate_path]
      exact local_rate p (by simp) _ (Panel.parameter_mem h
        (by simpa [startOf, finishOf] using Ioo_subset_Icc_self ht))
  | p :: q :: rest, ⟨hd, hseam, _, h⟩, local_rate => fun t ht hs => by
      rw [finishOf_cons_cons] at ht
      rw [seams_cons_cons, List.mem_cons, not_or] at hs
      rcases lt_or_gt_of_ne hs.1 with early | late
      · rw [route_cons_cons, rate_glue_left early, Panel.rate_path]
        exact local_rate p (by simp) _ (Panel.parameter_mem hd ⟨ht.1.le, early.le⟩)
      · rw [route_cons_cons, rate_glue_right late]
        refine route_rate h (fun p' hp' => local_rate p' (List.mem_cons_of_mem _ hp')) t
          ⟨?_, ht.2⟩ hs.2
        simp only [startOf]
        linarith

theorem route_rate_ae {P : Coord → Prop} {ps : List Panel} (h : Chain ps)
    (local_rate : ∀ p ∈ ps, ∀ u ∈ Icc (0 : ℝ) 1,
      P ((p.velocity u).1 / p.duration, (p.velocity u).2 / p.duration)) :
    ∀ᵐ t ∂volume.restrict (Ioc (startOf ps) (finishOf ps)), P (rate (route ps) t) := by
  have finite : (volume : Measure ℝ) ({finishOf ps} ∪ {t | t ∈ seams ps}) = 0 := by
    apply measure_union_null (measure_singleton _)
    exact ((seams ps).finite_toSet).measure_zero _
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp finite] with t hn ht
  simp only [mem_union, mem_singleton_iff, mem_setOf_eq, not_or] at hn
  exact route_rate h local_rate t ⟨ht.1, lt_of_le_of_ne ht.2 hn.1⟩ hn.2

theorem route_lipschitz : ∀ {ps : List Panel}, Chain ps →
    Lipschitz (route ps) (startOf ps) (finishOf ps)
  | [], h => h.elim
  | [p], _ => by
      rw [route_single]
      exact p.lipschitz _ _
  | p :: q :: rest, ⟨hd, hseam, hpoint, h⟩ => by
      rw [route_cons_cons, finishOf_cons_cons]
      have ih := route_lipschitz h
      simp only [startOf] at ih
      rw [← hseam] at ih
      refine Lipschitz.glue (p.lipschitz _ _) ih ?_
      rw [Panel.path_finish hd, hpoint, hseam]
      exact (route_start h rfl).symm

theorem route_pair_left {p q : Panel} {t : ℝ} (h : t ≤ p.finish) : route [p, q] t = p.path t :=
  glue_left h

theorem route_pair_right {p q : Panel} {t : ℝ} (h : p.finish < t) : route [p, q] t = q.path t :=
  glue_right h

theorem rate_pair_left {p q : Panel} {t : ℝ} (h : t < p.finish) :
    rate (route [p, q]) t = rate p.path t :=
  rate_glue_left h

theorem rate_pair_right {p q : Panel} {t : ℝ} (h : p.finish < t) :
    rate (route [p, q]) t = rate q.path t :=
  rate_glue_right h

theorem Panel.parameter_mem_Ico {p : Panel} (hd : 0 < p.duration) {t : ℝ}
    (ht : t ∈ Ico p.start p.finish) : p.parameter t ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
    (div_lt_one hd).2 (by have := ht.2; unfold Panel.finish at this; linarith)⟩

/-- Strict prefix: closed local positivity on every panel but the last, and positivity before
the right endpoint on the last. The final seam is the proposed contact time; exact contact
there is a separate check. -/
theorem route_guard {θ : ℝ} : ∀ {ps : List Panel}, Chain ps →
    (∀ p ∈ ps.dropLast, ∀ u ∈ Icc (0 : ℝ) 1, (p.point u).2 < θ) →
    (∀ p ∈ ps.getLast?, ∀ u ∈ Ico (0 : ℝ) 1, (p.point u).2 < θ) →
    ∀ t ∈ Ico (startOf ps) (finishOf ps), (route ps t).2 < θ
  | [], h, _, _ => h.elim
  | [p], h, _, last => fun t ht => by
      rw [route_single]
      exact last p (by simp) _ (Panel.parameter_mem_Ico h (by simpa [startOf, finishOf] using ht))
  | p :: q :: rest, ⟨hd, hseam, _, h⟩, closed, last => fun t ht => by
      rw [finishOf_cons_cons] at ht
      by_cases early : t ≤ p.finish
      · rw [route_cons_cons, glue_left early]
        exact closed p (by simp) _ (Panel.parameter_mem hd ⟨ht.1, early⟩)
      · rw [route_cons_cons, glue_right (not_le.mp early)]
        refine route_guard h (fun p' hp' => closed p' ?_) last t ⟨?_, ht.2⟩
        · rw [List.dropLast_cons_cons]
          exact List.mem_cons_of_mem _ hp'
        · simp only [startOf]
          linarith [not_le.mp early]

/-- Appending a panel leaves the route unchanged up to the old finish. -/
theorem route_snoc (q : Panel) :
    ∀ {ps : List Panel}, ps ≠ [] → ∀ {t : ℝ}, t ≤ finishOf ps →
    route (ps ++ [q]) t = route ps t
  | [], h, _, _ => (h rfl).elim
  | [p], _, t, ht => by
      rw [List.singleton_append, route_cons_cons, route_single, route_single]
      exact glue_left ht
  | p :: p' :: rest, _, t, ht => by
      rw [finishOf_cons_cons] at ht
      rw [List.cons_append, List.cons_append, route_cons_cons, ← List.cons_append,
        route_cons_cons]
      by_cases early : t ≤ p.finish
      · rw [glue_left early, glue_left early]
      · rw [glue_right (not_le.mp early), glue_right (not_le.mp early)]
        exact route_snoc q (List.cons_ne_nil _ _) ht

/-! ## Finite energy of Lipschitz routes -/

private theorem energy_measurable (K : Cell) {r : ℝ → Coord} {a b : ℝ} (hab : a ≤ b)
    (hr : AC r a b) : AEStronglyMeasurable (K.energy r) (K.slab a b) := by
  let μ := volume.restrict (Ioc a b)
  let ν := volume.restrict K.square.cell
  have route : AEMeasurable r μ := by
    have cont : ContinuousOn r (uIcc a b) := hr.first.continuousOn.prodMk hr.second.continuousOn
    rw [uIcc_of_le hab] at cont
    exact (cont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hm : Continuous K.mass := by
    unfold Cell.mass Cell.faces Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net
    fun_prop
  have density : AEMeasurable (fun t => K.mass (r t) / K.square.side ^ 2) μ :=
    (hm.measurable.comp_aemeasurable route).div_const _
  have velocityRate : Measurable (rate r) :=
    (measurable_deriv (fun t => (r t).1)).prodMk (measurable_deriv (fun t => (r t).2))
  have field : Continuous (fun uz : Coord × ℂ => (K.faces uz.1).onSquare K.square uz.2) := by
    change Continuous (fun uz : Coord × ℂ => Complex.equivRealProdCLM.symm (_, _))
    simp only [Cell.faces, Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.parent]
    fun_prop
  have current :
      Measurable (fun tz : ℝ × ℂ => (K.faces (rate r tz.1)).onSquare K.square tz.2) :=
    field.measurable.comp ((velocityRate.comp measurable_fst).prodMk measurable_snd)
  change AEStronglyMeasurable (fun tz : ℝ × ℂ => (K.mass (r tz.1) / K.square.side ^ 2) *
    ‖(K.mass (r tz.1) / K.square.side ^ 2)⁻¹ •
      (K.faces (rate r tz.1)).onSquare K.square tz.2‖ ^ 2)
    (μ.prod ν)
  exact (density.comp_fst.mul
    ((density.inv.comp_fst.smul current.aemeasurable).norm.pow_const 2)).aestronglyMeasurable

/-- A Lipschitz route with a positive mass floor has finite reconstructed energy in each
cell. The Lipschitz constant bounds the rate wherever the route is differentiable. -/
theorem finite_of_lipschitz {ι : Type*} [Fintype ι] {cells : ι → Cell} {r : ℝ → Coord}
    {a b floor : ℝ} (hab : a ≤ b) (hr : Lipschitz r a b) (hf : 0 < floor)
    (wet : ∀ t ∈ Icc a b, ∀ i, floor ≤ (cells i).mass (r t)) (i : ι) :
    Integrable ((cells i).energy r) ((cells i).slab a b) := by
  let K := cells i
  have ac := hr.ac hab
  obtain ⟨L, h₁, h₂⟩ := hr
  have rate_ball (t : ℝ) (ht : t ∈ Ioo a b) : rate r t ∈ Metric.closedBall (0 : Coord) L := by
    have hs : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (norm_deriv_le_of_lipschitzOn hs h₁) (norm_deriv_le_of_lipschitzOn hs h₂)
  have hq : Continuous K.quadratic := by
    unfold Cell.quadratic PhaseLift.cellQuadratic
      Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq Cell.faces
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Coord) L).exists_bound_of_continuousOn
    hq.continuousOn
  have hm : Continuous K.mass := by
    unfold Cell.mass Cell.faces Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net
    fun_prop
  have cont : ContinuousOn r (Icc a b) := by
    have c := ac.first.continuousOn.prodMk ac.second.continuousOn
    rwa [uIcc_of_le hab] at c
  have scalar : IntegrableOn (fun t => K.quadratic (rate r t) / K.mass (r t)) (Ioc a b) := by
    have velocityRate : Measurable (rate r) :=
      (measurable_deriv (fun t => (r t).1)).prodMk (measurable_deriv (fun t => (r t).2))
    have massMeas : AEMeasurable (fun t => K.mass (r t)) (volume.restrict (Ioc a b)) :=
      (hm.comp_continuousOn (cont.mono Ioc_subset_Icc_self)).aemeasurable measurableSet_Ioc
    refine ⟨((hq.measurable.comp velocityRate).aemeasurable.div massMeas).aestronglyMeasurable,
      HasFiniteIntegral.restrict_of_bounded (C := M / floor) measure_Ioc_lt_top ?_⟩
    have ends : ∀ᵐ t ∂volume.restrict (Ioc a b), t ≠ b :=
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne b)
    filter_upwards [ends, ae_restrict_mem measurableSet_Ioc] with t hb ht
    have floor_le := wet t (Ioc_subset_Icc_self ht) i
    rw [norm_div, Real.norm_of_nonneg (hf.le.trans floor_le)]
    have inside : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩
    exact div_le_div₀ ((norm_nonneg _).trans (hM _ (rate_ball t inside)))
      (hM _ (rate_ball t inside)) hf floor_le
  apply (integrable_prod_iff (energy_measurable K hab ac)).2
  constructor
  · refine .of_forall fun t => K.square.integrable_cell ?_
    let ρ := K.mass (r t) / K.square.side ^ 2
    let f := K.faces (rate r t)
    have field : Continuous (f.onSquare K.square) := by
      change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
      simp only [Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.parent]
      fun_prop
    change ContinuousOn (fun z => ρ * ‖ρ⁻¹ • f.onSquare K.square z‖ ^ 2) _
    exact (continuous_const.mul ((continuous_const.smul field).norm.pow 2)).continuousOn
  · apply scalar.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    have wetT := hf.trans_le (wet t (Ioc_subset_Icc_self ht) i)
    have nn (z : ℂ) : 0 ≤ K.energy r (t, z) :=
      mul_nonneg (div_nonneg wetT.le (sq_nonneg _)) (sq_nonneg _)
    simp only [Real.norm_of_nonneg (nn _), Cell.slice]

/-! ## Three adjacent unit squares -/

open Navier.HangingFaceFlux.FrozenTrace (Square)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)
open scoped Matrix

def unitSquare (left : ℝ) : Square := ⟨left, 0, 1, zero_lt_one⟩

def eastFace : Faces := ⟨0, 1, 0, 0⟩

def westFace : Faces := ⟨1, 0, 0, 0⟩

def noFace : Faces := ⟨0, 0, 0, 0⟩

/-- A horizontal row of unit squares with initial amounts `a`, `b`, `c`. The first transfer
crosses the left interface, the second the right one, in the coordinate-normal convention. -/
def threeCells (a b c : ℝ) : Fin 3 → Cell :=
  ![⟨unitSquare 0, a, eastFace, noFace⟩, ⟨unitSquare 1, b, westFace, eastFace⟩,
    ⟨unitSquare 2, c, noFace, westFace⟩]

theorem staged_cells : PotentialLower.Staged.cells = threeCells 2 (1 / 32) 1 := by
  funext i
  fin_cases i <;> rfl

/-- Trace rows west, east, south, north; columns the two transfer coordinates. -/
def traceMatrix (K : Cell) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![K.first.west, K.second.west; K.first.east, K.second.east;
    K.first.south, K.second.south; K.first.north, K.second.north]

/-- Two diagonal blocks `[[1, 1/2], [1/2, 1]]`, one per trace direction. -/
def traceGram : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1 / 2, 0, 0; 1 / 2, 1, 0, 0; 0, 0, 1, 1 / 2; 0, 0, 1 / 2, 1]

/-- `S = (h⁴/3) Bᵀ J B`. -/
def cellMatrix (K : Cell) : Matrix (Fin 2) (Fin 2) ℝ :=
  (K.square.side ^ 4 / 3) • ((traceMatrix K)ᵀ * traceGram * traceMatrix K)

/-- `b = -h (B_e - B_w + B_n - B_s)`. -/
def massSlope (K : Cell) : Coord :=
  (-K.square.side * K.first.net, -K.square.side * K.second.net)

theorem quadratic_eq_matrix (K : Cell) (v : Coord) :
    K.quadratic v = ![v.1, v.2] ⬝ᵥ (cellMatrix K *ᵥ ![v.1, v.2]) := by
  simp only [Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces, cellMatrix,
    traceMatrix, traceGram]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem mass_eq_slope (K : Cell) (x : Coord) :
    K.mass x = K.initial + PotentialLower.dot (massSlope K) x := by
  simp only [Cell.mass, Cell.faces, Faces.net, massSlope, PotentialLower.dot]
  ring

/-- The square-cell embedding of the three cell quadratics and mass slopes. -/
theorem threeCells_data (a b c : ℝ) :
    traceMatrix (threeCells a b c 0) = !![0, 0; 1, 0; 0, 0; 0, 0] ∧
    traceMatrix (threeCells a b c 1) = !![1, 0; 0, 1; 0, 0; 0, 0] ∧
    traceMatrix (threeCells a b c 2) = !![0, 1; 0, 0; 0, 0; 0, 0] ∧
    cellMatrix (threeCells a b c 0) = !![1 / 3, 0; 0, 0] ∧
    cellMatrix (threeCells a b c 1) = !![1 / 3, 1 / 6; 1 / 6, 1 / 3] ∧
    cellMatrix (threeCells a b c 2) = !![0, 0; 0, 1 / 3] ∧
    massSlope (threeCells a b c 0) = (-1, 0) ∧ massSlope (threeCells a b c 1) = (1, -1) ∧
    massSlope (threeCells a b c 2) = (0, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (ext i j; fin_cases i <;> fin_cases j <;>
      simp [threeCells, traceMatrix, cellMatrix, traceGram, unitSquare, eastFace, westFace,
        noFace, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num)
  | (simp [threeCells, massSlope, unitSquare, eastFace, westFace, noFace, Faces.net])

theorem threeCells_mass (a b c : ℝ) (x : Coord) :
    (threeCells a b c 0).mass x = a - x.1 ∧ (threeCells a b c 1).mass x = b + x.1 - x.2 ∧
      (threeCells a b c 2).mass x = c + x.2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [threeCells, Cell.mass, Cell.faces, Faces.net, unitSquare, eastFace, westFace, noFace]
  · simp [threeCells, Cell.mass, Cell.faces, Faces.net, unitSquare, eastFace, westFace, noFace]
    ring
  · simp [threeCells, Cell.mass, Cell.faces, Faces.net, unitSquare, eastFace, westFace, noFace]

theorem threeCells_quadratic (a b c : ℝ) (v : Coord) :
    (threeCells a b c 0).quadratic v = v.1 ^ 2 / 3 ∧
      (threeCells a b c 1).quadratic v = (v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2) / 3 ∧
      (threeCells a b c 2).quadratic v = v.2 ^ 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [threeCells, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces,
      unitSquare, eastFace, westFace, noFace]
  · simp [threeCells, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces,
      unitSquare, eastFace, westFace, noFace]
  · simp [threeCells, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces,
      unitSquare, eastFace, westFace, noFace]

/-! ## Controls in the staged three-square model

`T = 1`, `τ = 3/4`, the triangle `0 ≤ x₂ ≤ x₁ ≤ 1`, observation `x₂` with level
`1/2`. -/

open PotentialLower.Staged (domain stagedRoute TimedTraversal)

/-- `φ(u) = 3u² - 2u³`. -/
def smoothstep : List ℚ := [0, 0, 3, -2]

private theorem smoothstep_value (u : ℝ) : value (poly smoothstep) u = 3 * u ^ 2 - 2 * u ^ 3 := by
  simp [smoothstep]
  ring

private theorem smoothstep_velocity (u : ℝ) :
    value (poly smoothstep).derivative u = 6 * u - 6 * u ^ 2 := by
  simp [smoothstep]
  ring

private theorem smoothstep_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ 3 * u ^ 2 - 2 * u ^ 3 ∧ 3 * u ^ 2 - 2 * u ^ 3 ≤ 1 ∧ 0 ≤ 6 * u - 6 * u ^ 2 := by
  obtain ⟨h0, h1⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 3 - 2 * u)]
  · nlinarith [mul_nonneg (sq_nonneg (1 - u)) (by linarith : (0 : ℝ) ≤ 1 + 2 * u)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

private theorem mass_floor {x : Coord} (hx : x ∈ domain) (i : Fin 3) :
    1 / 32 ≤ (threeCells 2 (1 / 32) 1 i).mass x := by
  obtain ⟨h₂, h₂₁, h₁⟩ := hx
  obtain ⟨m₀, m₁, m₂⟩ := threeCells_mass 2 (1 / 32) 1 x
  fin_cases i
  · change 1 / 32 ≤ (threeCells 2 (1 / 32) 1 0).mass x
    rw [m₀]; linarith
  · change 1 / 32 ≤ (threeCells 2 (1 / 32) 1 1).mass x
    rw [m₁]; linarith
  · change 1 / 32 ≤ (threeCells 2 (1 / 32) 1 2).mass x
    rw [m₂]; linarith

/-- Packaging of the panel obligations into the timed admission of the staged model. -/
theorem timed_of_route {ps : List Panel} (chain : Chain ps) (hs : startOf ps = 0)
    (hf : finishOf ps = 1)
    (states : ∀ p ∈ ps, ∀ u ∈ Icc (0 : ℝ) 1, p.point u ∈ domain)
    (forward : ∀ p ∈ ps, ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ (p.velocity u).1 / p.duration ∧ 0 ≤ (p.velocity u).2 / p.duration)
    (start : route ps 0 = (0, 0)) (finish : route ps 1 = (1, 1))
    (hit : (route ps (3 / 4)).2 = 1 / 2)
    (before : ∀ t ∈ Ico (0 : ℝ) (3 / 4), (route ps t).2 < 1 / 2) :
    TimedTraversal (route ps) := by
  have lip := route_lipschitz chain
  rw [hs, hf] at lip
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, route ps t ∈ domain := by
    simpa only [hs, hf] using route_mem chain states
  refine ⟨lip.ac zero_le_one, start, finish, mem, ?_, hit, before, ?_⟩
  · simpa only [hs, hf] using route_rate_ae (P := fun v => 0 ≤ v.1 ∧ 0 ≤ v.2) chain forward
  · intro i
    rw [staged_cells]
    exact finite_of_lipschitz zero_le_one lip (by norm_num)
      (fun t ht i => mass_floor (mem t ht) i) i

/-! ### Baseline: two stopped-coordinate smoothstep arcs -/

def baseline : List Panel := [⟨0, 1 / 2, smoothstep, [0]⟩, ⟨1 / 2, 1 / 2, [1], smoothstep⟩]

theorem baseline_route : route baseline = stagedRoute := by
  funext t
  simp only [baseline, route, glue, Panel.finish, Panel.path, Panel.point, Panel.parameter,
    smoothstep_value, stagedRoute, FiniteAction.clock]
  split_ifs with h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp only [value_poly_cons, value_poly_nil, Prod.mk.injEq]
    push_cast
    constructor <;> ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    simp only [value_poly_cons, value_poly_nil, Prod.mk.injEq]
    push_cast
    constructor <;> ring

private theorem quintic_integral (c₀ c₁ c₂ c₃ c₄ a b : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3 + c₃ * b ^ 4 / 4 + c₄ * b ^ 5 / 5) -
        (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 + c₃ * a ^ 4 / 4 + c₄ * a ^ 5 / 5) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h := (((((hasDerivAt_id' t).const_mul c₀).add
    (((hasDerivAt_pow 2 t).const_mul c₁).div_const 2)).add
    (((hasDerivAt_pow 3 t).const_mul c₂).div_const 3)).add
    (((hasDerivAt_pow 4 t).const_mul c₃).div_const 4)).add
    (((hasDerivAt_pow 5 t).const_mul c₄).div_const 5)
  convert h using 1
  · funext x
    simp only [Pi.add_apply]
  · norm_num
    ring

/-- `12(1-u)(1/32 + φ) - φ'² = 12(1-u)(1/32 + u³)`. -/
theorem smoothstep_identity (u : ℝ) :
    12 * (1 - u) * (1 / 32 + (3 * u ^ 2 - 2 * u ^ 3)) - (6 * u - 6 * u ^ 2) ^ 2 =
      12 * (1 - u) * (1 / 32 + u ^ 3) := by
  ring

theorem smoothstep_energy : ∫ u in (0 : ℝ)..1, (6 * u - 6 * u ^ 2) ^ 2 = 6 / 5 := by
  have e : (fun u : ℝ => (6 * u - 6 * u ^ 2) ^ 2) =
      fun u => 0 + 0 * u + 36 * u ^ 2 + (-72) * u ^ 3 + 36 * u ^ 4 := by
    funext u
    ring
  rw [e, quintic_integral]
  norm_num

/-- The staged action density in the three reconstructed cells. -/
theorem staged_action (x v : Coord) :
    PotentialLower.action PotentialLower.Staged.cells x v =
      v.1 ^ 2 / 3 / (2 - x.1) + (v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2) / 3 / (1 / 32 + x.1 - x.2) +
        v.2 ^ 2 / 3 / (1 + x.2) := by
  obtain ⟨m₀, m₁, m₂⟩ := threeCells_mass 2 (1 / 32) 1 x
  obtain ⟨q₀, q₁, q₂⟩ := threeCells_quadratic 2 (1 / 32) 1 v
  rw [staged_cells, PotentialLower.action, Fin.sum_univ_three, m₀, m₁, m₂, q₀, q₁, q₂]

private theorem prefix_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (2 * (6 * s - 6 * s ^ 2)) ^ 2 / 3 / (2 - (3 * s ^ 2 - 2 * s ^ 3)) +
        ((2 * (6 * s - 6 * s ^ 2)) ^ 2 + 2 * (6 * s - 6 * s ^ 2) * 0 + 0 ^ 2) / 3 /
          (1 / 32 + (3 * s ^ 2 - 2 * s ^ 3) - 0) + 0 ^ 2 / 3 / (1 + 0) ≤
      4 / 3 * (6 * s - 6 * s ^ 2) ^ 2 + 16 * (1 - s) := by
  obtain ⟨p0, p1, _⟩ := smoothstep_mem hs
  set p := 3 * s ^ 2 - 2 * s ^ 3
  set q := 6 * s - 6 * s ^ 2
  have identity : q ^ 2 ≤ 12 * (1 - s) * (1 / 32 + p) := by
    have h := smoothstep_identity s
    nlinarith [mul_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 12 * (1 - s))
      (by nlinarith [pow_nonneg hs.1 3] : (0 : ℝ) ≤ 1 / 32 + s ^ 3)]
  have e₁ : (2 * q) ^ 2 / 3 / (2 - p) ≤ 4 / 3 * q ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg q]
  have e₂ : ((2 * q) ^ 2 + 2 * q * 0 + 0 ^ 2) / 3 / (1 / 32 + p - 0) ≤ 16 * (1 - s) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  simp only [zero_pow two_ne_zero, zero_div, add_zero] at e₂ ⊢
  linarith

private theorem suffix_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ^ 2 / 3 / (2 - 1) +
        (0 ^ 2 + 0 * (2 * (6 * s - 6 * s ^ 2)) + (2 * (6 * s - 6 * s ^ 2)) ^ 2) / 3 /
          (1 / 32 + 1 - (3 * s ^ 2 - 2 * s ^ 3)) +
        (2 * (6 * s - 6 * s ^ 2)) ^ 2 / 3 / (1 + (3 * s ^ 2 - 2 * s ^ 3)) ≤
      4 / 3 * (6 * s - 6 * s ^ 2) ^ 2 + 16 * s := by
  obtain ⟨p0, p1, _⟩ := smoothstep_mem hs
  set p := 3 * s ^ 2 - 2 * s ^ 3
  set q := 6 * s - 6 * s ^ 2
  have identity : q ^ 2 ≤ 12 * s * (1 / 32 + 1 - p) := by
    have h : 12 * s * (1 / 32 + 1 - p) - q ^ 2 = 12 * s * (1 / 32 + (1 - s) ^ 3) := by
      simp only [p, q]
      ring
    nlinarith [mul_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ 12 * s)
      (by nlinarith [pow_nonneg (sub_nonneg.2 hs.2) 3] : (0 : ℝ) ≤ 1 / 32 + (1 - s) ^ 3)]
  have e₁ : (2 * q) ^ 2 / 3 / (1 + p) ≤ 4 / 3 * q ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg q]
  have e₂ : (0 ^ 2 + 0 * (2 * q) + (2 * q) ^ 2) / 3 / (1 / 32 + 1 - p) ≤ 16 * s := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  simp only [zero_pow two_ne_zero, zero_div, zero_add, zero_mul] at e₂ ⊢
  linarith

/-- The baseline route is the staged route of `PotentialLower`. Its reconstructed action is at
most `48/5`, by `φ'²/(2-φ) ≤ φ'²`, the smoothstep identity and `∫ φ'² = 6/5`. The generic
phase bound `stagedAction_le` gives only `40/3` for the same receipts. -/
theorem baseline_action_le :
    PotentialLower.kineticAction PotentialLower.Staged.cells stagedRoute 0 1 ≤ 48 / 5 ∧
      InteractingRoutes.stagedAction 1 (1 / 32) ≤ 48 / 5 ∧ (48 / 5 : ℝ) < 40 / 3 := by
  obtain ⟨hi, price⟩ := PotentialLower.kineticAction_eq zero_le_one
    PotentialLower.Staged.staged_finite
  let f := fun t => PotentialLower.action PotentialLower.Staged.cells (stagedRoute t)
    (rate stagedRoute t)
  have half := show (0 : ℝ) ≤ 1 / 2 by norm_num
  have endHalf := show (1 / 2 : ℝ) ≤ 1 by norm_num
  have l : IntervalIntegrable f volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le half).2
      (hi.mono_set (Ioc_subset_Ioc le_rfl endHalf))
  have u : IntervalIntegrable f volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le endHalf).2
      (hi.mono_set (Ioc_subset_Ioc half le_rfl))
  let g₁ := fun t : ℝ => 4 / 3 * (6 * (2 * t) - 6 * (2 * t) ^ 2) ^ 2 + 16 * (1 - 2 * t)
  let g₂ := fun t : ℝ =>
    4 / 3 * (6 * (2 * t - 1) - 6 * (2 * t - 1) ^ 2) ^ 2 + 16 * (2 * t - 1)
  have b₁ : ∫ t in (0 : ℝ)..1 / 2, f t ≤ ∫ t in (0 : ℝ)..1 / 2, g₁ t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo half l
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have hs : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfin : t < (⟨0, 1 / 2, smoothstep, [0]⟩ : Panel).finish := by
      norm_num [Panel.finish]
      linarith [ht.2]
    have hx : stagedRoute t = (3 * (2 * t) ^ 2 - 2 * (2 * t) ^ 3, 0) := by
      rw [← baseline_route, baseline, route_pair_left hfin.le]
      simp only [Panel.path, Panel.point, Panel.parameter, smoothstep_value, value_poly_cons,
        value_poly_nil, Prod.mk.injEq]
      push_cast
      constructor <;> ring
    have hv : rate stagedRoute t = (2 * (6 * (2 * t) - 6 * (2 * t) ^ 2), 0) := by
      rw [← baseline_route, baseline, rate_pair_left hfin, Panel.rate_path]
      simp only [Panel.velocity, Panel.parameter, smoothstep_velocity, value_derivative_cons,
        value_derivative_nil, value_poly_nil, Prod.mk.injEq]
      constructor <;> ring
    simp only [f, g₁, hx, hv, staged_action]
    exact prefix_bound hs
  have b₂ : ∫ t in (1 / 2 : ℝ)..1, f t ≤ ∫ t in (1 / 2 : ℝ)..1, g₂ t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo endHalf u
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have hs : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfin : (⟨0, 1 / 2, smoothstep, [0]⟩ : Panel).finish < t := by
      norm_num [Panel.finish]
      linarith [ht.1]
    have hx : stagedRoute t = (1, 3 * (2 * t - 1) ^ 2 - 2 * (2 * t - 1) ^ 3) := by
      rw [← baseline_route, baseline, route_pair_right hfin]
      simp only [Panel.path, Panel.point, Panel.parameter, smoothstep_value, value_poly_cons,
        value_poly_nil, Prod.mk.injEq]
      push_cast
      constructor <;> ring
    have hv : rate stagedRoute t = (0, 2 * (6 * (2 * t - 1) - 6 * (2 * t - 1) ^ 2)) := by
      rw [← baseline_route, baseline, rate_pair_right hfin, Panel.rate_path]
      simp only [Panel.velocity, Panel.parameter, smoothstep_velocity, value_derivative_cons,
        value_derivative_nil, value_poly_nil, Prod.mk.injEq]
      constructor <;> ring
    simp only [f, g₂, hx, hv, staged_action]
    exact suffix_bound hs
  have i₁ : ∫ t in (0 : ℝ)..1 / 2, g₁ t = 24 / 5 := by
    have e : g₁ = fun t => 16 + (-32) * t + 192 * t ^ 2 + (-768) * t ^ 3 + 768 * t ^ 4 := by
      funext t
      simp only [g₁]
      ring
    rw [e, quintic_integral]
    norm_num
  have i₂ : ∫ t in (1 / 2 : ℝ)..1, g₂ t = 24 / 5 := by
    have e : g₂ = fun t => 176 + (-1120) * t + 2496 * t ^ 2 + (-2304) * t ^ 3 + 768 * t ^ 4 := by
      funext t
      simp only [g₂]
      ring
    rw [e, quintic_integral]
    norm_num
  have total :
      PotentialLower.kineticAction PotentialLower.Staged.cells stagedRoute 0 1 ≤ 48 / 5 := by
    rw [price, ← intervalIntegral.integral_add_adjacent_intervals l u]
    linarith
  exact ⟨total, PotentialLower.Staged.staged_kinetic_eq ▸ total, by norm_num⟩

theorem domain_iff {x : Coord} : x ∈ domain ↔ 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1 := Iff.rfl

/-- The tau split of the final prefix arc has gap `(1/4)(1-u)(2+2u-u²)`, of order one. -/
theorem baseline_prefix_gap (u : ℝ) (hu : 0 ≤ u) :
    1 / 2 - (stagedRoute (1 / 2 + u / 4)).2 = 1 / 4 * (1 - u) * (2 + 2 * u - u ^ 2) := by
  simp only [stagedRoute, max_eq_right (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + u / 4),
    FiniteAction.clock]
  ring

theorem baseline_admitted : TimedTraversal (route baseline) :=
  baseline_route ▸ PotentialLower.Staged.staged_admitted

/-! ### Endpoint multiplicity of a guard gap -/

/-- A gap `(1-X)ʲ g` with `j ≥ 1` and `g > 0` on `[0, 1]` is strict before `1` and vanishes
at `1`. -/
theorem endpoint_factor {p g : ℝ[X]} {j : ℕ} (hj : 1 ≤ j)
    (hp : p = (1 - Polynomial.X) ^ j * g)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, 0 < g.eval u) :
    (∀ u ∈ Ico (0 : ℝ) 1, 0 < p.eval u) ∧ p.eval 1 = 0 := by
  subst hp
  refine ⟨fun u hu => ?_, by simp [zero_pow (by omega : j ≠ 0)]⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  exact mul_pos (pow_pos (sub_pos.mpr hu.2) j) (hg u (Ico_subset_Icc_self hu))

/-- A gap that vanishes before the right endpoint, including the zero gap, fails the strict
guard. -/
theorem guard_defeated {p : ℝ[X]} {u₀ : ℝ} (hu : u₀ ∈ Ico (0 : ℝ) 1)
    (hz : p.eval u₀ = 0) :
    ¬ ∀ u ∈ Ico (0 : ℝ) 1, 0 < p.eval u :=
  fun h => (h u₀ hu).ne' hz

theorem zero_gap_defeated : ¬ ∀ u ∈ Ico (0 : ℝ) 1, 0 < (0 : ℝ[X]).eval u :=
  guard_defeated (u₀ := 0) ⟨le_rfl, zero_lt_one⟩ (Polynomial.eval_zero)

/-! ### The guard-only negative control: an early plateau -/

def plateauPrefix : List Panel :=
  [⟨0, 1 / 2, smoothstep, [0]⟩, ⟨1 / 2, 1 / 8, [1], [0, 0, 3 / 2, -1]⟩,
    ⟨5 / 8, 1 / 8, [1], [1 / 2]⟩]

/-- The second coordinate reaches `1/2` at `5/8`, waits, and rises after `3/4`. -/
def plateau : List Panel := plateauPrefix ++ [⟨3 / 4, 1 / 4, [1], [1 / 2, 0, 3 / 2, -1]⟩]

private theorem plateau_chain : Chain plateau := by
  norm_num [plateau, plateauPrefix, Chain, Panel.finish, Panel.point, smoothstep]

private theorem plateauPrefix_chain : Chain plateauPrefix := by
  norm_num [plateauPrefix, Chain, Panel.finish, Panel.point, smoothstep]

private theorem plateau_states :
    ∀ p ∈ plateau, ∀ u ∈ Icc (0 : ℝ) 1, p.point u ∈ domain := by
  intro p hp u hu
  obtain ⟨φ0, φ1, _⟩ := smoothstep_mem hu
  simp only [plateau, plateauPrefix, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rw [domain_iff]
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [Panel.point, smoothstep_value, value_poly_cons, value_poly_nil] <;> push_cast <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private theorem plateau_forward : ∀ p ∈ plateau, ∀ u ∈ Icc (0 : ℝ) 1,
    0 ≤ (p.velocity u).1 / p.duration ∧ 0 ≤ (p.velocity u).2 / p.duration := by
  intro p hp u hu
  obtain ⟨_, _, φ'0⟩ := smoothstep_mem hu
  simp only [plateau, plateauPrefix, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [Panel.velocity, smoothstep_velocity, value_derivative_cons, value_derivative_nil,
      value_poly_cons, value_poly_nil] <;> push_cast <;>
    exact ⟨div_nonneg (by nlinarith) (by norm_num), div_nonneg (by nlinarith) (by norm_num)⟩

private theorem plateau_ends : startOf plateau = 0 ∧ finishOf plateau = 1 := by
  norm_num [plateau, plateauPrefix, startOf, finishOf, Panel.finish]

private theorem plateau_lipschitz : Lipschitz (route plateau) 0 1 := by
  have h := route_lipschitz plateau_chain
  rwa [plateau_ends.1, plateau_ends.2] at h

/-- Every timed admission check of the staged model passes except the strict prefix, and the
weak guard `x₂ ≤ 1/2` passes on `[0, 3/4]`. The observation touches the level at `5/8`, so
first contact at `3/4` fails. -/
theorem plateau_guard_only :
    AC (route plateau) 0 1 ∧ route plateau 0 = (0, 0) ∧ route plateau 1 = (1, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, route plateau t ∈ domain) ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        0 ≤ (rate (route plateau) t).1 ∧ 0 ≤ (rate (route plateau) t).2) ∧
      (∀ i, Integrable ((PotentialLower.Staged.cells i).energy (route plateau))
        ((PotentialLower.Staged.cells i).slab 0 1)) ∧
      (route plateau (3 / 4)).2 = 1 / 2 ∧
      (∀ t ∈ Icc (0 : ℝ) (3 / 4), (route plateau t).2 ≤ 1 / 2) ∧
      (route plateau (5 / 8)).2 = 1 / 2 ∧
      ¬ ClockBinding.FirstContact (fun t => 2 * (route plateau t).2) (3 / 4) ∧
      ¬ TimedTraversal (route plateau) := by
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, route plateau t ∈ domain := by
    have h := route_mem plateau_chain plateau_states
    rwa [plateau_ends.1, plateau_ends.2] at h
  have early : (route plateau (5 / 8)).2 = 1 / 2 := by
    norm_num [plateau, plateauPrefix, route, glue, Panel.finish, Panel.path, Panel.point,
      Panel.parameter]
  have weak : ∀ t ∈ Icc (0 : ℝ) (3 / 4), (route plateau t).2 ≤ 1 / 2 := by
    intro t ht
    have below := route_mem (S := {x : Coord | x.2 ≤ 1 / 2}) plateauPrefix_chain (by
      intro p hp u hu
      obtain ⟨φ0, φ1, _⟩ := smoothstep_mem hu
      simp only [plateauPrefix, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [mem_setOf_eq, Panel.point, value_poly_cons, value_poly_nil] <;> push_cast <;>
        nlinarith) t (by norm_num [plateauPrefix, startOf, finishOf, Panel.finish]; exact ht)
    rw [plateau, route_snoc _ (by simp [plateauPrefix])
      (by norm_num [plateauPrefix, finishOf, Panel.finish]; exact ht.2)]
    exact below
  refine ⟨plateau_lipschitz.ac zero_le_one, ?_, ?_, mem, ?_, ?_, ?_, weak, early, ?_, ?_⟩
  · norm_num [plateau, plateauPrefix, route, glue, Panel.finish, Panel.path, Panel.point,
      Panel.parameter, smoothstep]
  · norm_num [plateau, plateauPrefix, route, glue, Panel.finish, Panel.path, Panel.point,
      Panel.parameter, smoothstep]
  · have h := route_rate_ae (P := fun v => 0 ≤ v.1 ∧ 0 ≤ v.2) plateau_chain plateau_forward
    rwa [plateau_ends.1, plateau_ends.2] at h
  · intro i
    rw [staged_cells]
    exact finite_of_lipschitz zero_le_one plateau_lipschitz (by norm_num)
      (fun t ht i => mass_floor (mem t ht) i) i
  · norm_num [plateau, plateauPrefix, route, glue, Panel.finish, Panel.path, Panel.point,
      Panel.parameter]
  · intro contact
    have h := contact.before (5 / 8) (by constructor <;> norm_num)
    rw [early] at h
    norm_num at h
  · intro admitted
    have h := admitted.before (5 / 8) (by constructor <;> norm_num)
    rw [early] at h
    exact lt_irrefl _ h

/-! ### The rate-only negative control -/

/-- `1 - u²(1-u)²/8`. -/
def trapFirst : List ℚ := [1, 0, -1 / 8, 1 / 4, -1 / 8]

def trapArc : Panel := ⟨1 / 2, 1 / 2, trapFirst, smoothstep⟩

/-- The first coordinate dips inside the second arc while the observation is unchanged. -/
def trap : List Panel := [⟨0, 1 / 2, smoothstep, [0]⟩, trapArc]

private theorem trapFirst_value (u : ℝ) :
    value (poly trapFirst) u = 1 - u ^ 2 * (1 - u) ^ 2 / 8 := by
  simp [trapFirst]
  ring

private theorem trapFirst_velocity (u : ℝ) :
    value (poly trapFirst).derivative u = -(u * (1 - u) * (1 - 2 * u)) / 4 := by
  simp [trapFirst]
  ring

/-- `x₁ - x₂ = (1-u)²(1 + 2u - u²/8)` on the second arc. -/
theorem trap_gap (u : ℝ) :
    (trapArc.point u).1 - (trapArc.point u).2 = (1 - u) ^ 2 * (1 + 2 * u - u ^ 2 / 8) := by
  simp only [trapArc, Panel.point, trapFirst_value, smoothstep_value]
  ring

private theorem trap_chain : Chain trap := by
  norm_num [trap, trapArc, Chain, Panel.finish, Panel.point, smoothstep, trapFirst]

private theorem trap_ends : startOf trap = 0 ∧ finishOf trap = 1 := by
  norm_num [trap, trapArc, startOf, finishOf, Panel.finish]

private theorem trap_states : ∀ p ∈ trap, ∀ u ∈ Icc (0 : ℝ) 1, p.point u ∈ domain := by
  intro p hp u hu
  obtain ⟨φ0, φ1, _⟩ := smoothstep_mem hu
  simp only [trap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [domain_iff]
  rcases hp with rfl | rfl
  · simp only [Panel.point, smoothstep_value, value_poly_cons, value_poly_nil]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · have gap := trap_gap u
    simp only [trapArc, Panel.point, trapFirst_value, smoothstep_value] at gap ⊢
    refine ⟨φ0, ?_, ?_⟩
    · nlinarith [mul_nonneg (sq_nonneg (1 - u))
        (by nlinarith [hu.1, hu.2] : (0 : ℝ) ≤ 1 + 2 * u - u ^ 2 / 8)]
    · nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u))]

private theorem trap_lipschitz : Lipschitz (route trap) 0 1 := by
  have h := route_lipschitz trap_chain
  rwa [trap_ends.1, trap_ends.2] at h

/-- The trap and the baseline share the observed coordinate. -/
theorem trap_observation (t : ℝ) : (route trap t).2 = (stagedRoute t).2 := by
  rw [← baseline_route]
  simp only [trap, trapArc, baseline, route, glue, Panel.finish]
  split_ifs <;> rfl

private theorem trap_rate (t : ℝ) (ht : 1 / 2 < t) :
    (rate (route trap) t).1 = 2 * (-(((t - 1 / 2) / (1 / 2)) * (1 - (t - 1 / 2) / (1 / 2)) *
      (1 - 2 * ((t - 1 / 2) / (1 / 2)))) / 4) := by
  rw [trap, rate_pair_right (by norm_num [Panel.finish]; exact ht), Panel.rate_path]
  simp only [trapArc, Panel.velocity, Panel.parameter, trapFirst_velocity]
  ring

/-- State membership, finite energy, exact contact and the strict prefix pass. The first rate
vanishes at both ends of the second arc and at the contact time `τ = 3/4` inside it, where a
checker splits the arc, so endpoint rate checks pass. It is negative throughout `(1/2, 3/4)`,
so the signed rate cone fails. -/
theorem trap_rate_only :
    AC (route trap) 0 1 ∧ route trap 0 = (0, 0) ∧ route trap 1 = (1, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, route trap t ∈ domain) ∧
      (∀ i, Integrable ((PotentialLower.Staged.cells i).energy (route trap))
        ((PotentialLower.Staged.cells i).slab 0 1)) ∧
      (route trap (3 / 4)).2 = 1 / 2 ∧
      (∀ t ∈ Ico (0 : ℝ) (3 / 4), (route trap t).2 < 1 / 2) ∧
      (trapArc.velocity 0).1 = 0 ∧ (trapArc.velocity (1 / 2)).1 = 0 ∧
      (trapArc.velocity 1).1 = 0 ∧ (rate (route trap) (3 / 4)).1 = 0 ∧
      (rate (route trap) (5 / 8)).1 = -3 / 64 ∧
      (∀ t ∈ Ioo (1 / 2 : ℝ) (3 / 4), (rate (route trap) t).1 < 0) ∧
      ¬ (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        0 ≤ (rate (route trap) t).1 ∧ 0 ≤ (rate (route trap) t).2) ∧
      ¬ TimedTraversal (route trap) := by
  have mem : ∀ t ∈ Icc (0 : ℝ) 1, route trap t ∈ domain := by
    have h := route_mem trap_chain trap_states
    rwa [trap_ends.1, trap_ends.2] at h
  have neg : ∀ t ∈ Ioo (1 / 2 : ℝ) (3 / 4), (rate (route trap) t).1 < 0 := by
    intro t ht
    rw [trap_rate t ht.1]
    have u0 : 0 < (t - 1 / 2) / (1 / 2) := by
      apply div_pos <;> linarith [ht.1]
    have u1 : (t - 1 / 2) / (1 / 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by norm_num)]
      linarith [ht.2]
    have : 0 < (t - 1 / 2) / (1 / 2) * (1 - (t - 1 / 2) / (1 / 2)) *
        (1 - 2 * ((t - 1 / 2) / (1 / 2))) :=
      mul_pos (mul_pos u0 (by linarith)) (by linarith)
    linarith
  have notForward : ¬ (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ (rate (route trap) t).1 ∧ 0 ≤ (rate (route trap) t).2) := by
    intro h
    have inner :
        ∀ᵐ t ∂volume.restrict (Ioo (1 / 2 : ℝ) (3 / 4)), 0 ≤ (rate (route trap) t).1 :=
      (ae_restrict_of_ae_restrict_of_subset (show Ioo (1 / 2 : ℝ) (3 / 4) ⊆ Ioc 0 1 from
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) h).mono fun _ ht => ht.1
    haveI : (MeasureTheory.ae (volume.restrict (Ioo (1 / 2 : ℝ) (3 / 4)))).NeBot :=
      ae_restrict_neBot.2 (by norm_num [Real.volume_Ioo])
    obtain ⟨t, ht, hmem⟩ := (inner.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact (not_le.mpr (neg t hmem)) ht
  refine ⟨trap_lipschitz.ac zero_le_one, ?_, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, neg,
    notForward, fun h => notForward h.forward⟩
  · norm_num [trap, trapArc, route, glue, Panel.finish, Panel.path, Panel.point, Panel.parameter,
      smoothstep]
  · norm_num [trap, trapArc, route, glue, Panel.finish, Panel.path, Panel.point, Panel.parameter,
      smoothstep, trapFirst]
  · intro i
    rw [staged_cells]
    exact finite_of_lipschitz zero_le_one trap_lipschitz (by norm_num)
      (fun t ht i => mass_floor (mem t ht) i) i
  · rw [trap_observation]
    exact PotentialLower.Staged.staged_contact.1
  · intro t ht
    rw [trap_observation]
    exact PotentialLower.Staged.staged_contact.2 t ht
  · simp [Panel.velocity, trapArc, trapFirst_velocity]
  · simp [Panel.velocity, trapArc, trapFirst_velocity]
  · simp [Panel.velocity, trapArc, trapFirst_velocity]
  · rw [trap_rate _ (by norm_num)]
    norm_num
  · rw [trap_rate _ (by norm_num)]
    norm_num

/-! ### Positive controls -/

/-- `ψ(u) = 3u - 6u² + 4u³`, with `ψ' = 12(u - 1/2)²`. -/
def evenFirst : List ℚ := [0, 3, -6, 4]

/-- The first moving coordinate has an even interior rate zero. -/
def evenZero : List Panel := [⟨0, 1 / 2, evenFirst, [0]⟩, ⟨1 / 2, 1 / 2, [1], smoothstep⟩]

private theorem evenFirst_value (u : ℝ) :
    value (poly evenFirst) u = 3 * u - 6 * u ^ 2 + 4 * u ^ 3 := by
  simp [evenFirst]
  ring

private theorem evenFirst_velocity (u : ℝ) :
    value (poly evenFirst).derivative u = 12 * (u - 1 / 2) ^ 2 := by
  simp [evenFirst]
  ring

theorem evenFirst_strictMono : StrictMono (value (poly evenFirst)) := by
  have cube := Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)
  intro a b hab
  have h := cube (show 2 * a - 1 < 2 * b - 1 by linarith)
  simp only [evenFirst_value]
  nlinarith

private theorem evenZero_chain : Chain evenZero := by
  norm_num [evenZero, Chain, Panel.finish, Panel.point, smoothstep, evenFirst]

private theorem evenZero_ends : startOf evenZero = 0 ∧ finishOf evenZero = 1 := by
  norm_num [evenZero, startOf, finishOf, Panel.finish]

theorem evenZero_observation (t : ℝ) : (route evenZero t).2 = (stagedRoute t).2 := by
  rw [← baseline_route]
  simp only [evenZero, baseline, route, glue, Panel.finish]
  split_ifs <;> rfl

/-- The interior even zero is admitted: the route passes the timed admission, its first rate
vanishes at `t = 1/4`, and the local first coordinate `ψ` of the first panel is strictly
increasing. -/
theorem evenZero_admitted :
    TimedTraversal (route evenZero) ∧ (rate (route evenZero) (1 / 4)).1 = 0 ∧
      StrictMono (value (poly evenFirst)) := by
  refine ⟨timed_of_route evenZero_chain evenZero_ends.1 evenZero_ends.2 ?_ ?_ ?_ ?_ ?_ ?_, ?_,
    evenFirst_strictMono⟩
  · intro p hp u hu
    obtain ⟨φ0, φ1, _⟩ := smoothstep_mem hu
    simp only [evenZero, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [domain_iff]
    rcases hp with rfl | rfl
    · simp only [Panel.point, evenFirst_value, value_poly_cons, value_poly_nil]
      push_cast
      refine ⟨by norm_num, ?_, ?_⟩
      · nlinarith [mul_nonneg hu.1 (by nlinarith [sq_nonneg (u - 3 / 4)] :
          (0 : ℝ) ≤ 3 - 6 * u + 4 * u ^ 2)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (by nlinarith [sq_nonneg (2 * u - 1 / 2)] :
          (0 : ℝ) ≤ 1 - 2 * u + 4 * u ^ 2)]
    · simp only [Panel.point, smoothstep_value, value_poly_cons, value_poly_nil]
      push_cast
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · intro p hp u hu
    obtain ⟨_, _, φ'0⟩ := smoothstep_mem hu
    simp only [evenZero, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Panel.velocity, evenFirst_velocity, value_derivative_cons, value_derivative_nil,
        value_poly_nil]
      exact ⟨div_nonneg (by positivity) (by norm_num), by norm_num⟩
    · simp only [Panel.velocity, smoothstep_velocity, value_derivative_cons, value_derivative_nil,
        value_poly_nil]
      exact ⟨by norm_num, div_nonneg φ'0 (by norm_num)⟩
  · norm_num [evenZero, route, glue, Panel.finish, Panel.path, Panel.point, Panel.parameter,
      evenFirst]
  · norm_num [evenZero, route, glue, Panel.finish, Panel.path, Panel.point, Panel.parameter,
      smoothstep]
  · rw [evenZero_observation]
    exact PotentialLower.Staged.staged_contact.1
  · intro t ht
    rw [evenZero_observation]
    exact PotentialLower.Staged.staged_contact.2 t ht
  · rw [evenZero, rate_pair_left (by norm_num [Panel.finish]), Panel.rate_path]
    norm_num [Panel.velocity, Panel.parameter, evenFirst_velocity]

/-- Bottom face to `(15/16, 0)` at `7/16`. -/
def bridgeBottom : Panel := ⟨0, 7 / 16, [0, 0, 45 / 16, -15 / 8], [0]⟩

/-- Interior bridge to `(1, 1/16)` at `9/16`. -/
def bridgeInterior : Panel :=
  ⟨7 / 16, 1 / 8, [15 / 16, 0, 3 / 16, -1 / 8], [0, 0, 3 / 16, -1 / 8]⟩

/-- Right face to the contact `(1, 1/2)` at `3/4`. -/
def bridgeRight : Panel := ⟨9 / 16, 3 / 16, [1], [1 / 16, 0, 21 / 16, -7 / 8]⟩

def bridgeTail : Panel := ⟨3 / 4, 1 / 4, [1], [1 / 2, 0, 3 / 2, -1]⟩

def bridgePrefix : List Panel := [bridgeBottom, bridgeInterior, bridgeRight]

/-- A near-corner bridge whose active set changes twice before contact. -/
def bridge : List Panel := bridgePrefix ++ [bridgeTail]

private theorem bridge_values (u : ℝ) :
    bridgeBottom.point u = (15 / 16 * (3 * u ^ 2 - 2 * u ^ 3), 0) ∧
      bridgeInterior.point u =
        (15 / 16 + (3 * u ^ 2 - 2 * u ^ 3) / 16, (3 * u ^ 2 - 2 * u ^ 3) / 16) ∧
      bridgeRight.point u = (1, 1 / 16 + 7 / 16 * (3 * u ^ 2 - 2 * u ^ 3)) ∧
      bridgeTail.point u = (1, 1 / 2 + (3 * u ^ 2 - 2 * u ^ 3) / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [bridgeBottom, bridgeInterior, bridgeRight, bridgeTail, Panel.point,
      value_poly_cons, value_poly_nil, Prod.mk.injEq] <;> push_cast <;> constructor <;> ring

private theorem bridge_velocities (u : ℝ) :
    bridgeBottom.velocity u = (15 / 16 * (6 * u - 6 * u ^ 2), 0) ∧
      bridgeInterior.velocity u = ((6 * u - 6 * u ^ 2) / 16, (6 * u - 6 * u ^ 2) / 16) ∧
      bridgeRight.velocity u = (0, 7 / 16 * (6 * u - 6 * u ^ 2)) ∧
      bridgeTail.velocity u = (0, (6 * u - 6 * u ^ 2) / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [bridgeBottom, bridgeInterior, bridgeRight, bridgeTail, Panel.velocity,
      value_poly_cons, value_poly_nil, value_derivative_cons, value_derivative_nil,
      Prod.mk.injEq] <;> push_cast <;> constructor <;> ring

private theorem bridge_chain : Chain bridge := by
  obtain ⟨b, i, r, l⟩ := bridge_values 1
  obtain ⟨b', i', r', l'⟩ := bridge_values 0
  simp only [bridge, bridgePrefix, List.cons_append, List.nil_append, Chain]
  refine ⟨by norm_num [bridgeBottom],
    by norm_num [bridgeBottom, bridgeInterior, Panel.finish], ?_,
    by norm_num [bridgeInterior], by norm_num [bridgeInterior, bridgeRight, Panel.finish], ?_,
    by norm_num [bridgeRight], by norm_num [bridgeRight, bridgeTail, Panel.finish], ?_,
    by norm_num [bridgeTail]⟩
  · rw [b, i']; norm_num
  · rw [i, r']; norm_num
  · rw [r, l']; norm_num

private theorem bridgePrefix_chain : Chain bridgePrefix := by
  obtain ⟨h₁, s₁, p₁, h₂, s₂, p₂, h₃, -⟩ := bridge_chain
  exact ⟨h₁, s₁, p₁, h₂, s₂, p₂, h₃⟩

private theorem bridge_ends : startOf bridge = 0 ∧ finishOf bridge = 1 := by
  norm_num [bridge, bridgePrefix, bridgeBottom, bridgeTail, startOf, finishOf, Panel.finish]

/-- The cofactor `g = (7/16)(1 + 2X)` of the final prefix gap. -/
def bridgeCofactor : ℝ[X] := Polynomial.C (7 / 16) * (1 + 2 * Polynomial.X)

/-- The final prefix gap is `(1-u)² g(u)` with `g(1) = 21/16`: contact of order exactly two. -/
theorem bridge_prefix_gap :
    (∀ u, 1 / 2 - (bridgeRight.point u).2 =
      ((1 - Polynomial.X) ^ 2 * bridgeCofactor).eval u) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, 0 < bridgeCofactor.eval u) ∧ bridgeCofactor.eval 1 = 21 / 16 ∧
    (∀ u ∈ Ico (0 : ℝ) 1, (bridgeRight.point u).2 < 1 / 2) ∧
    (bridgeRight.point 1).2 = 1 / 2 := by
  have form : ∀ u, 1 / 2 - (bridgeRight.point u).2 =
      ((1 - Polynomial.X) ^ 2 * bridgeCofactor).eval u := by
    intro u
    rw [(bridge_values u).2.2.1]
    simp [bridgeCofactor]
    ring
  have cof : ∀ u ∈ Icc (0 : ℝ) 1, 0 < bridgeCofactor.eval u := fun u hu => by
    simp [bridgeCofactor]
    nlinarith [hu.1]
  obtain ⟨pos, zero⟩ := endpoint_factor (j := 2) (by norm_num) rfl cof
  refine ⟨form, cof, by norm_num [bridgeCofactor], fun u hu => ?_, ?_⟩
  · linarith [form u, pos u hu]
  · linarith [form 1, zero]

/-- On the bottom arc the second coordinate is stopped at the face `x₂ = 0`; on the bridge
both coordinates move strictly inside the triangle; on the right arcs the first coordinate is
stopped at the face `x₁ = 1`. -/
theorem bridge_active_sets :
    (∀ u, (bridgeBottom.point u).2 = 0 ∧ (bridgeBottom.velocity u).2 = 0) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 < (bridgeInterior.point u).2 ∧
        (bridgeInterior.point u).2 < (bridgeInterior.point u).1 ∧
        (bridgeInterior.point u).1 < 1 ∧ 0 < (bridgeInterior.velocity u).1 ∧
        0 < (bridgeInterior.velocity u).2) ∧
      (∀ u, (bridgeRight.point u).1 = 1 ∧ (bridgeRight.velocity u).1 = 0) ∧
      (∀ u, (bridgeTail.point u).1 = 1 ∧ (bridgeTail.velocity u).1 = 0) := by
  refine ⟨fun u => ?_, fun u hu => ?_, fun u => ?_, fun u => ?_⟩
  · rw [(bridge_values u).1, (bridge_velocities u).1]
    exact ⟨rfl, rfl⟩
  · rw [(bridge_values u).2.1, (bridge_velocities u).2.1]
    have hφ : 0 < 3 * u ^ 2 - 2 * u ^ 3 :=
      by nlinarith [mul_pos (mul_pos hu.1 hu.1) (by linarith [hu.2] : (0 : ℝ) < 3 - 2 * u)]
    have hφ1 : 3 * u ^ 2 - 2 * u ^ 3 < 1 := by
      nlinarith [mul_pos (mul_pos (sub_pos.2 hu.2) (sub_pos.2 hu.2))
        (by linarith [hu.1] : (0 : ℝ) < 1 + 2 * u)]
    have hv : 0 < 6 * u - 6 * u ^ 2 := by nlinarith [mul_pos hu.1 (sub_pos.2 hu.2)]
    refine ⟨by positivity, by linarith, by linarith, by positivity, by positivity⟩
  · rw [(bridge_values u).2.2.1, (bridge_velocities u).2.2.1]
    exact ⟨rfl, rfl⟩
  · rw [(bridge_values u).2.2.2, (bridge_velocities u).2.2.2]
    exact ⟨rfl, rfl⟩

/-- The near-corner bridge passes the timed admission, with first contact at `3/4`. -/
theorem bridge_admitted :
    TimedTraversal (route bridge) ∧
      ClockBinding.FirstContact (fun t => 2 * (route bridge t).2) (3 / 4) := by
  have before : ∀ t ∈ Ico (0 : ℝ) (3 / 4), (route bridge t).2 < 1 / 2 := by
    intro t ht
    have g := route_guard (θ := 1 / 2) bridgePrefix_chain (by
      intro p hp u hu
      obtain ⟨φ0, φ1, _⟩ := smoothstep_mem hu
      simp only [bridgePrefix, List.dropLast_cons_cons, List.dropLast_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [(bridge_values u).1]; norm_num
      · rw [(bridge_values u).2.1]; dsimp only; linarith) (by
      intro p hp u hu
      simp only [bridgePrefix, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at hp
      subst hp
      exact bridge_prefix_gap.2.2.2.1 u hu) t
      (by norm_num [bridgePrefix, bridgeBottom, bridgeRight, startOf, finishOf, Panel.finish];
          exact ht)
    rw [bridge, route_snoc _ (by simp [bridgePrefix])
      (by norm_num [bridgePrefix, bridgeRight, finishOf, Panel.finish]; exact ht.2.le)]
    exact g
  have hit : (route bridge (3 / 4)).2 = 1 / 2 := by
    rw [bridge, route_snoc _ (by simp [bridgePrefix])
      (by norm_num [bridgePrefix, bridgeRight, finishOf, Panel.finish])]
    simp only [bridgePrefix, route]
    rw [glue_right (by norm_num [bridgeBottom, Panel.finish]),
      glue_right (by norm_num [bridgeInterior, Panel.finish])]
    have e : bridgeRight.parameter (3 / 4) = 1 := by norm_num [bridgeRight, Panel.parameter]
    rw [Panel.path, e]
    exact bridge_prefix_gap.2.2.2.2
  refine ⟨timed_of_route bridge_chain bridge_ends.1 bridge_ends.2 ?_ ?_ ?_ ?_ hit before,
    ⟨by norm_num, fun t ht => by linarith [before t ht], by rw [hit]; norm_num⟩⟩
  · intro p hp u hu
    obtain ⟨φ0, φ1, _⟩ := smoothstep_mem hu
    obtain ⟨b, i, r, l⟩ := bridge_values u
    simp only [bridge, bridgePrefix, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rw [domain_iff]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [b]; dsimp only; refine ⟨le_rfl, ?_, ?_⟩ <;> linarith
    · rw [i]; dsimp only; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [r]; dsimp only; refine ⟨?_, ?_, le_rfl⟩ <;> linarith
    · rw [l]; dsimp only; refine ⟨?_, ?_, le_rfl⟩ <;> linarith
  · intro p hp u hu
    obtain ⟨_, _, φ'0⟩ := smoothstep_mem hu
    obtain ⟨b, i, r, l⟩ := bridge_velocities u
    simp only [bridge, bridgePrefix, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [b]; dsimp only
      exact ⟨div_nonneg (by positivity) (by norm_num [bridgeBottom]),
        div_nonneg le_rfl (by norm_num [bridgeBottom])⟩
    · rw [i]; dsimp only
      exact ⟨div_nonneg (by positivity) (by norm_num [bridgeInterior]),
        div_nonneg (by positivity) (by norm_num [bridgeInterior])⟩
    · rw [r]; dsimp only
      exact ⟨div_nonneg le_rfl (by norm_num [bridgeRight]),
        div_nonneg (by positivity) (by norm_num [bridgeRight])⟩
    · rw [l]; dsimp only
      exact ⟨div_nonneg le_rfl (by norm_num [bridgeTail]),
        div_nonneg (by positivity) (by norm_num [bridgeTail])⟩
  · norm_num [bridge, bridgePrefix, bridgeBottom, bridgeInterior, bridgeRight, bridgeTail, route,
      glue, Panel.finish, Panel.path, Panel.point, Panel.parameter]
  · norm_num [bridge, bridgePrefix, bridgeBottom, bridgeInterior, bridgeRight, bridgeTail, route,
      glue, Panel.finish, Panel.path, Panel.point, Panel.parameter]

/-! ### Why the clock must be shared -/

/-- Each coordinate follows `X(u) = u` on its own strictly increasing clock, `t₁(u) = u` and
`t₂(u) = (u + u²)/2`. At physical time `3/8` the clocks read parameters `3/8` and `1/2`, so the
reconstructed state `(3/8, 1/2)` leaves the triangle. The common-parameter geometry stays in it. -/
theorem independent_clocks_leave_domain :
    StrictMonoOn (fun u : ℝ => u) (Icc 0 1) ∧
      StrictMonoOn (fun u : ℝ => (u + u ^ 2) / 2) (Icc 0 1) ∧
      (0 + 0 ^ 2) / 2 = (0 : ℝ) ∧ (1 + 1 ^ 2) / 2 = (1 : ℝ) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (u + u ^ 2) / 2 = 3 / 8 ↔ u = 1 / 2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ((u, u) : Coord) ∈ domain) ∧
      ((3 / 8, 1 / 2) : Coord) ∉ domain := by
  refine ⟨strictMono_id.strictMonoOn _, fun a ha b hb hab => ?_, by norm_num, by norm_num,
    fun u hu => ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩,
    fun u hu => ⟨hu.1, le_rfl, hu.2⟩,
    fun h => by norm_num [domain_iff] at h⟩
  · dsimp only
    nlinarith [ha.1, hb.1]
  · nlinarith [hu.1]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ActiveControls
