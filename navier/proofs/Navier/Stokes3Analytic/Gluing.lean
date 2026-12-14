import Navier.Stokes3Analytic.Local
import Navier.Stokes3Analytic.Continuation

/-! Existence through a closed interval by gluing local mild solutions.

The mild map restarted at time `a` uses `S(t - a) u(a)` and integrals over `[a, t]`. The
semigroup identity `S(t - s) = S(t - a) S(a - s)` and splitting the integrals at `a` show that
a mild solution from `0` is a mild solution from `a`, and conversely that a mild solution
from `a` with datum `u(a)` extends a mild solution from `0`. Local existence on `[a, a + δ]`
is the case `a = 0` transported by the translation `t ↦ t - a`. Induction over `n` closed
intervals of length `δ` gives a solution on `[0, n δ]`, with the restart bound
`‖u(k δ)‖ ≤ K0` taken as a hypothesis schema. A continuation chain truncated at `k δ`
discharges the schema, up to the Dini slope obligation on partial solutions. -/

namespace Navier.Stokes3Analytic.Gluing

open Set MeasureTheory Filter Topology Bilinear Mild Local

/-! ### The mild map from a restart time -/

/-- Forcing integral `∫_a^t S(t - s) g(s) ds`. -/
noncomputable def forcingFrom (nu : ℝ) (L : Lengths) (a : ℝ) (g : ℝ → Coeff) (t : ℝ) : Coeff :=
  fun l => ∫ s in a..t, (heat nu (t - s) L l : ℂ) • g s l

/-- Duhamel term `∫_a^t S(t - s) B(u s, v s) ds`. -/
noncomputable def duhamelFrom (nu : ℝ) (L : Lengths) (a : ℝ) (u v : ℝ → Coeff) (t : ℝ) :
    Coeff :=
  fun l => ∫ s in a..t, (heat nu (t - s) L l : ℂ) • B L (u s) (v s) l

/-- Mild map from time `a` with datum `ua`. -/
noncomputable def mildFrom (nu : ℝ) (L : Lengths) (a : ℝ) (ua : Coeff) (g u : ℝ → Coeff)
    (t : ℝ) : Coeff :=
  S nu (t - a) L ua + forcingFrom nu L a g t - duhamelFrom nu L a u u t

theorem heat_zero (nu : ℝ) (L : Lengths) (l : Mode) : heat nu 0 L l = 1 := by simp [heat]

theorem S_zero (nu : ℝ) (L : Lengths) (z : Coeff) : S nu 0 L z = z := by
  funext l
  simp [S, heat_zero]

theorem mildFrom_self (nu : ℝ) (L : Lengths) (a : ℝ) (z : Coeff) (g u : ℝ → Coeff) :
    mildFrom nu L a z g u a = z := by
  funext l
  simp [mildFrom, forcingFrom, duhamelFrom, S_zero]

theorem mild_zero (nu : ℝ) (L : Lengths) (u0 : Coeff) (g u : ℝ → Coeff) :
    mild nu L u0 g u 0 = u0 := by
  funext l
  simp [mild, free, forcing, duhamel, S, heat_zero]

/-- `S(t - s) = S(t - a) S(a - s)` on one coefficient. -/
theorem heat_split (nu : ℝ) (L : Lengths) (l : Mode) (a s t : ℝ) (v : EuclideanSpace ℂ (Fin 3)) :
    (heat nu (t - s) L l : ℂ) • v = (heat nu (t - a) L l : ℂ) • (heat nu (a - s) L l : ℂ) • v := by
  rw [smul_smul, ← Complex.ofReal_mul, heat_add, show t - a + (a - s) = t - s by ring]

/-- Splitting a heat-damped integral at `a`. -/
theorem integral_split {nu : ℝ} {L : Lengths} {l : Mode} {a t : ℝ}
    {f : ℝ → EuclideanSpace ℂ (Fin 3)} (ha : 0 ≤ a) (hat : a ≤ t)
    (cont : ContinuousOn f (Icc 0 t)) :
    ∫ s in (0 : ℝ)..t, (heat nu (t - s) L l : ℂ) • f s =
      (heat nu (t - a) L l : ℂ) • (∫ s in (0 : ℝ)..a, (heat nu (a - s) L l : ℂ) • f s) +
        ∫ s in a..t, (heat nu (t - s) L l : ℂ) • f s := by
  have integrable : ∀ α β, 0 ≤ α → α ≤ β → β ≤ t →
      IntervalIntegrable (fun s => (heat nu (t - s) L l : ℂ) • f s) volume α β :=
    fun α β h0 h1 h2 => by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h1]
      exact (Complex.continuous_ofReal.comp (continuous_heat nu L l t)).continuousOn.smul
        (cont.mono (Icc_subset_Icc h0 h2))
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable 0 a le_rfl ha hat)
    (integrable a t ha hat le_rfl), ← intervalIntegral.integral_smul]
  congr 1
  exact intervalIntegral.integral_congr fun s _ => heat_split nu L l a s t (f s)

/-- The mild map from `0` at `t ≥ a` is the mild map from `a` with datum its value at `a`. -/
theorem mild_split {nu : ℝ} {L : Lengths} {u0 : Coeff} {g v : ℝ → Coeff} {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 t))
    (cB : ∀ l, ContinuousOn (fun s => B L (v s) (v s) l) (Icc 0 t)) :
    mild nu L u0 g v t = mildFrom nu L a (mild nu L u0 g v a) g v t := by
  funext l
  have free_split := heat_split nu L l a 0 t (u0 l)
  rw [sub_zero, sub_zero] at free_split
  simp only [mild, mildFrom, free, forcing, forcingFrom, duhamel, duhamelFrom, S, Pi.add_apply,
    Pi.sub_apply]
  rw [integral_split ha hat (cg l), integral_split ha hat (cB l), free_split]
  simp only [smul_add, smul_sub]
  abel

theorem mild_congr {nu : ℝ} {L : Lengths} {u0 : Coeff} {g u v : ℝ → Coeff} {t : ℝ}
    (ht : 0 ≤ t) (agree : ∀ s ∈ Icc 0 t, u s = v s) :
    mild nu L u0 g u t = mild nu L u0 g v t := by
  have same : duhamel nu L u u t = duhamel nu L v v t := funext fun l =>
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht] at hs
      simp only [agree s hs]
  simp only [mild, same]

theorem mildFrom_congr {nu a : ℝ} {L : Lengths} {z : Coeff} {g u v : ℝ → Coeff} {t : ℝ}
    (hat : a ≤ t) (agree : ∀ s ∈ Icc a t, u s = v s) :
    mildFrom nu L a z g u t = mildFrom nu L a z g v t := by
  have same : duhamelFrom nu L a u u t = duhamelFrom nu L a v v t := funext fun l =>
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hat] at hs
      simp only [agree s hs]
  simp only [mildFrom, same]

/-! ### Paths on `[α, β]` -/

/-- A coefficient path on `[α, β]`, continuous through its lift to `Seq`. -/
def PathOn (ρ : ℝ) (L : Lengths) (α β : ℝ) (u : ℝ → Coeff) : Prop :=
  (∀ s ∈ Icc α β, InX ρ L (u s)) ∧ ContinuousOn (fun s => lift ρ L (u s)) (Icc α β)

theorem pathOn_iff {ρ δ : ℝ} {L : Lengths} {u : ℝ → Coeff} :
    PathOn ρ L 0 δ u ↔ PathIn ρ L δ u :=
  ⟨fun h => pathIn_of_lift h.1 h.2, fun h => ⟨fun _ hs => h.inX hs, PathIn.continuousOn_lift h⟩⟩

/-- `u` on `[0, a]` followed by `w` after `a`. -/
noncomputable def splice (a : ℝ) (u w : ℝ → Coeff) : ℝ → Coeff :=
  fun t => if t ≤ a then u t else w t

theorem splice_left {a t : ℝ} {u w : ℝ → Coeff} (h : t ≤ a) : splice a u w t = u t := if_pos h

theorem splice_right {a t : ℝ} {u w : ℝ → Coeff} (hw : w a = u a) (h : a ≤ t) :
    splice a u w t = w t := by
  unfold splice
  split_ifs with h'
  · rw [le_antisymm h' h, hw]
  · rfl

/-- Two paths on adjacent closed intervals that agree at the junction splice to a path. -/
theorem PathOn.splice {ρ α a β : ℝ} {L : Lengths} {u w : ℝ → Coeff} (pu : PathOn ρ L α a u)
    (pw : PathOn ρ L a β w) (hw : w a = u a) (h1 : α ≤ a) (h2 : a ≤ β) :
    PathOn ρ L α β (Gluing.splice a u w) := by
  unfold PathOn
  rw [← Icc_union_Icc_eq_Icc h1 h2]
  have left : ∀ s ∈ Icc α a, Gluing.splice a u w s = u s := fun _ hs => splice_left hs.2
  have right : ∀ s ∈ Icc a β, Gluing.splice a u w s = w s := fun _ hs => splice_right hw hs.1
  refine ⟨fun s hs => ?_, ContinuousOn.union_of_isClosed
    (pu.2.congr fun s hs => by simp only [left s hs])
    (pw.2.congr fun s hs => by simp only [right s hs]) isClosed_Icc isClosed_Icc⟩
  rcases hs with hs | hs
  · rw [left s hs]
    exact pu.1 s hs
  · rw [right s hs]
    exact pw.1 s hs

/-! ### Restart identity and gluing -/

/-- Restart identity: a mild solution from `0` on `[0, a + δ']` is, on `[a, a + δ']`, the mild
solution from `a` with datum `u a`. -/
theorem restart_identity {nu ρ a δ' M G : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (ha : 0 ≤ a) (source : ForcingPath ρ L (a + δ') G g) (adm : Admissible ρ L (a + δ') M M u u)
    (eu : ∀ t ∈ Icc 0 (a + δ'), u t = mild nu L u0 g u t) :
    ∀ t ∈ Icc a (a + δ'), u t = mildFrom nu L a (u a) g u t := by
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 (a + δ') := Icc_subset_Icc le_rfl ht.2
  rw [eu t ⟨ha.trans ht.1, ht.2⟩, mild_split ha ht.1
    (fun l => (PathIn.continuousOn_coeff source.path l).mono sub)
    (fun l => (adm.continuousOn_B l).mono sub), ← eu a ⟨ha, ht.1.trans ht.2⟩]

/-- Gluing: a mild solution from `0` on `[0, a]` followed by a mild solution from `a` with
datum `u a` on `[a, a + δ']` is a continuous mild solution from `0` on `[0, a + δ']`; the two
pieces agree at `a`. -/
theorem glue {nu ρ a δ' M G : ℝ} {L : Lengths} {u0 : Coeff} {g u w : ℝ → Coeff}
    (ha : 0 ≤ a) (hδ' : 0 ≤ δ') (radius : 0 ≤ ρ) (source : ForcingPath ρ L (a + δ') G g)
    (pu : PathIn ρ L a u) (su : ∀ s ∈ Icc 0 a, Solenoidal L (u s))
    (bu : ∀ s ∈ Icc 0 a, normRho ρ L (u s) ≤ M) (eu : ∀ t ∈ Icc 0 a, u t = mild nu L u0 g u t)
    (pw : PathOn ρ L a (a + δ') w) (sw : ∀ s ∈ Icc a (a + δ'), Solenoidal L (w s))
    (bw : ∀ s ∈ Icc a (a + δ'), normRho ρ L (w s) ≤ M)
    (ew : ∀ t ∈ Icc a (a + δ'), w t = mildFrom nu L a (u a) g w t) :
    w a = u a ∧ PathIn ρ L (a + δ') (splice a u w) ∧
      ∀ t ∈ Icc 0 (a + δ'), splice a u w t = mild nu L u0 g (splice a u w) t := by
  have fit : a ≤ a + δ' := by linarith
  have hw : w a = u a := by rw [ew a ⟨le_rfl, fit⟩, mildFrom_self]
  have path : PathIn ρ L (a + δ') (splice a u w) :=
    pathOn_iff.mp (PathOn.splice (pathOn_iff.mpr pu) pw hw ha fit)
  have left : ∀ s ∈ Icc 0 a, splice a u w s = u s := fun _ hs => splice_left hs.2
  have right : ∀ s ∈ Icc a (a + δ'), splice a u w s = w s := fun _ hs => splice_right hw hs.1
  have each : ∀ s ∈ Icc 0 (a + δ'),
      Solenoidal L (splice a u w s) ∧ normRho ρ L (splice a u w s) ≤ M := by
    intro s hs
    rcases le_total s a with h | h
    · rw [left s ⟨hs.1, h⟩]
      exact ⟨su s ⟨hs.1, h⟩, bu s ⟨hs.1, h⟩⟩
    · rw [right s ⟨h, hs.2⟩]
      exact ⟨sw s ⟨h, hs.2⟩, bw s ⟨h, hs.2⟩⟩
  have adm : Admissible ρ L (a + δ') M M (splice a u w) (splice a u w) :=
    ⟨radius, path, path, fun s hs => (each s hs).1, fun s hs => (each s hs).2,
      fun s hs => (each s hs).2⟩
  refine ⟨hw, path, fun t ht => ?_⟩
  rcases le_total t a with h | h
  · rw [left t ⟨ht.1, h⟩, eu t ⟨ht.1, h⟩]
    exact mild_congr ht.1 fun s hs => (left s ⟨hs.1, hs.2.trans h⟩).symm
  · have sub : Icc 0 t ⊆ Icc 0 (a + δ') := Icc_subset_Icc le_rfl ht.2
    rw [right t ⟨h, ht.2⟩, ew t ⟨h, ht.2⟩, mild_split ha h
      (fun l => (PathIn.continuousOn_coeff source.path l).mono sub)
      (fun l => (adm.continuousOn_B l).mono sub), mild_congr ha left, ← eu a ⟨ha, le_rfl⟩]
    exact mildFrom_congr h fun s hs => (right s ⟨hs.1, hs.2.trans ht.2⟩).symm

/-! ### Translated local existence -/

/-- The path translated to start at `0`: `s ↦ u (s + a)`. -/
def translate (a : ℝ) (u : ℝ → Coeff) : ℝ → Coeff := fun s => u (s + a)

/-- Translating the time variable turns the mild map from `0` into the mild map from `a`. -/
theorem mild_translate (nu : ℝ) (L : Lengths) (a : ℝ) (ua : Coeff) (g u : ℝ → Coeff) (t : ℝ) :
    mild nu L ua (translate a g) (translate a u) (t - a) = mildFrom nu L a ua g u t := by
  have shift : ∀ (f : ℝ → EuclideanSpace ℂ (Fin 3)) (l : Mode),
      ∫ s in (0 : ℝ)..(t - a), (heat nu (t - a - s) L l : ℂ) • f (s + a) =
        ∫ s in a..t, (heat nu (t - s) L l : ℂ) • f s := fun f l => by
    have := intervalIntegral.integral_comp_add_right
      (fun s => (heat nu (t - s) L l : ℂ) • f s) a (a := 0) (b := t - a)
    simp only [zero_add, sub_add_cancel] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun s _ => by
      simp only [show t - a - s = t - (s + a) by ring]
  funext l
  simp only [mild, free, mildFrom, Pi.add_apply, Pi.sub_apply, forcing, forcingFrom, duhamel,
    duhamelFrom, translate]
  rw [shift (fun s => g s l) l, shift (fun s => B L (u s) (u s) l) l]

/-- A forcing path on `[0, T]` restricts and translates to one on `[0, δ]` from `a`. -/
theorem forcingPath_translate {ρ T δ G a : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (source : ForcingPath ρ L T G g) (ha : 0 ≤ a) (fit : a + δ ≤ T) :
    ForcingPath ρ L δ G (translate a g) := by
  have inside : MapsTo (fun s => s + a) (Icc 0 δ) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨y, cy, ey⟩ := source.path
  exact ⟨⟨fun s => y (s + a), cy.comp (continuous_add_const a).continuousOn inside,
      fun s hs => ey _ (inside hs)⟩, fun s hs => source.real _ (inside hs),
    fun s hs => source.mean _ (inside hs), fun s hs => source.solenoidal _ (inside hs),
    fun s hs => source.bound _ (inside hs)⟩

theorem forcingPath_mono {ρ T T' G : ℝ} {L : Lengths} {g : ℝ → Coeff}
    (source : ForcingPath ρ L T G g) (order : T' ≤ T) : ForcingPath ρ L T' G g := by
  have inside : ∀ s ∈ Icc 0 T', s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans order⟩
  exact ⟨PathIn.mono source.path order, fun s hs => source.real s (inside s hs),
    fun s hs => source.mean s (inside s hs), fun s hs => source.solenoidal s (inside s hs),
    fun s hs => source.bound s (inside s hs)⟩

/-- Local existence on `[a, a + δ]` from datum `ua`, by translating `Local.local_existence`.
The forcing hypothesis is a forcing path on `[a, a + δ]`, stated after translation. -/
theorem local_existence_from {nu ρ δ M G K0 Jd a : ℝ} {L : Lengths} {ua : Coeff}
    {g : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ) (finite : InX ρ L ua)
    (real : IsReal ua) (mean : MeanZero ua) (solenoidal : Solenoidal L ua)
    (initial : normRho ρ L ua ≤ K0) (source : ForcingPath ρ L δ G (translate a g))
    (kernel : J nu δ ≤ Jd) (selfMap : K0 + δ * G + Jd * M ^ 2 ≤ M) (contraction : 2 * M * Jd < 1) :
    ∃ w : ℝ → Coeff, PathOn ρ L a (a + δ) w ∧ ∀ t ∈ Icc a (a + δ),
      IsReal (w t) ∧ MeanZero (w t) ∧ Solenoidal L (w t) ∧ normRho ρ L (w t) ≤ M ∧
        w t = mildFrom nu L a ua g w t := by
  obtain ⟨w', path, facts⟩ := local_existence viscous radius length finite real mean solenoidal
    initial source kernel selfMap contraction
  have back : translate a (fun t => w' (t - a)) = w' := funext fun s => by simp [translate]
  have inside : MapsTo (fun t => t - a) (Icc a (a + δ)) (Icc 0 δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t => w' (t - a), ⟨fun t ht => path.inX (inside ht),
    (PathIn.continuousOn_lift path).comp (continuous_sub_right a).continuousOn inside⟩,
    fun t ht => ?_⟩
  obtain ⟨r, m, s, b, e⟩ := facts (t - a) (inside ht)
  refine ⟨r, m, s, b, ?_⟩
  rw [← mild_translate, back]
  exact e

/-! ### Existence through `[0, n δ]` -/

/-- `u` is a continuous mild solution from `0` on `[0, T]` in the class with norm at most `M`. -/
def Solves (nu ρ : ℝ) (L : Lengths) (M : ℝ) (u0 : Coeff) (g : ℝ → Coeff) (T : ℝ)
    (u : ℝ → Coeff) : Prop :=
  PathIn ρ L T u ∧ ∀ t ∈ Icc 0 T, IsReal (u t) ∧ MeanZero (u t) ∧ Solenoidal L (u t) ∧
    normRho ρ L (u t) ≤ M ∧ u t = mild nu L u0 g u t

/-- One step: a solution on `[0, a]` with `‖u a‖ ≤ K0` extends to `[0, a + δ]`. -/
theorem Solves.extend {nu ρ δ M G K0 Jd a : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ) (ha : 0 ≤ a)
    (source : ForcingPath ρ L (a + δ) G g) (kernel : J nu δ ≤ Jd)
    (selfMap : K0 + δ * G + Jd * M ^ 2 ≤ M) (contraction : 2 * M * Jd < 1)
    (sol : Solves nu ρ L M u0 g a u) (bound : normRho ρ L (u a) ≤ K0) :
    ∃ v, Solves nu ρ L M u0 g (a + δ) v := by
  obtain ⟨pu, cu⟩ := sol
  have mem : a ∈ Icc 0 a := ⟨ha, le_rfl⟩
  obtain ⟨ra, ma, sa, -, -⟩ := cu a mem
  obtain ⟨w, pw, cw⟩ := local_existence_from (a := a) (g := g) viscous radius length
    (pu.inX mem) ra ma sa bound (forcingPath_translate source ha le_rfl) kernel selfMap
    contraction
  obtain ⟨hw, path, eq⟩ := glue ha length.le radius source pu (fun s hs => (cu s hs).2.2.1)
    (fun s hs => (cu s hs).2.2.2.1) (fun s hs => (cu s hs).2.2.2.2) pw
    (fun s hs => (cw s hs).2.2.1) (fun s hs => (cw s hs).2.2.2.1) (fun s hs => (cw s hs).2.2.2.2)
  refine ⟨splice a u w, path, fun t ht => ?_⟩
  have facts : IsReal (splice a u w t) ∧ MeanZero (splice a u w t) ∧
      Solenoidal L (splice a u w t) ∧ normRho ρ L (splice a u w t) ≤ M := by
    rcases le_total t a with h | h
    · obtain ⟨r, m, s, b, -⟩ := cu t ⟨ht.1, h⟩
      rw [splice_left h]
      exact ⟨r, m, s, b⟩
    · obtain ⟨r, m, s, b, -⟩ := cw t ⟨h, ht.2⟩
      rw [splice_right hw h]
      exact ⟨r, m, s, b⟩
  exact ⟨facts.1, facts.2.1, facts.2.2.1, facts.2.2.2, eq t ht⟩

/-- Existence through the closed interval `[0, T]`, `T = n δ`, under (C4), with the restart
hypothesis schema `restart`: every solution on `[0, k δ]`, `0 < k < n`, satisfies
`‖u(k δ)‖ ≤ K0` (`k = 0` is `initial`). The solution is unique among continuous solenoidal mild solutions. -/
theorem exists_through {nu ρ δ T M G K0 Jd : ℝ} {n : ℕ} {L : Lengths} {u0 : Coeff}
    {g : ℝ → Coeff} (viscous : 0 < nu) (radius : 0 ≤ ρ) (length : 0 < δ) (horizon : T = n * δ)
    (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ K0) (source : ForcingPath ρ L T G g) (kernel : J nu δ ≤ Jd)
    (selfMap : K0 + δ * G + Jd * M ^ 2 ≤ M) (contraction : 2 * M * Jd < 1)
    (restart : ∀ k : ℕ, 0 < k → k < n → ∀ u, Solves nu ρ L M u0 g (k * δ) u →
      normRho ρ L (u (k * δ)) ≤ K0) :
    ∃ u, Solves nu ρ L M u0 g T u ∧ ∀ v, PathIn ρ L T v → (∀ s ∈ Icc 0 T, Solenoidal L (v s)) →
      (∀ t ∈ Icc 0 T, v t = mild nu L u0 g v t) → ∀ t ∈ Icc 0 T, v t = u t := by
  have T_nonneg : 0 ≤ T := by rw [horizon]; exact mul_nonneg (Nat.cast_nonneg n) length.le
  have G_nonneg : 0 ≤ G := (normRho_nonneg _ _ _).trans (source.bound 0 ⟨le_rfl, T_nonneg⟩)
  have K0_le : K0 ≤ M := by
    have := mul_nonneg length.le G_nonneg
    have := mul_nonneg ((Real.sqrt_nonneg _).trans kernel) (sq_nonneg M)
    linarith
  have claim : ∀ k ≤ n, ∃ u, Solves nu ρ L M u0 g (k * δ) u := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => u0, ⟨fun _ => lift ρ L u0, continuousOn_const,
        fun _ _ => (ofSeq_lift finite).symm⟩, fun t ht => ?_⟩
      rw [Nat.cast_zero, zero_mul] at ht
      rw [le_antisymm ht.2 ht.1]
      exact ⟨real, mean, solenoidal, initial.trans K0_le, (mild_zero nu L u0 g _).symm⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, sol⟩ := ih (by omega)
      have cast : ((k + 1 : ℕ) : ℝ) * δ = k * δ + δ := by push_cast; ring
      have fit : (k : ℝ) * δ + δ ≤ T := by
        rw [horizon, ← cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) length.le
      have bound : normRho ρ L (u (k * δ)) ≤ K0 := by
        rcases Nat.eq_zero_or_pos k with zero | positive
        · subst zero
          have at_zero := (sol.2 0 ⟨le_rfl, by simp⟩).2.2.2.2
          rw [Nat.cast_zero, zero_mul, at_zero, mild_zero]
          exact initial
        · exact restart k positive hk u sol
      rw [cast]
      exact Solves.extend viscous radius length (mul_nonneg (Nat.cast_nonneg k) length.le)
        (forcingPath_mono source fit) kernel selfMap contraction sol bound
  obtain ⟨u, sol⟩ := claim n le_rfl
  rw [← horizon] at sol
  exact ⟨u, sol, fun v pv sv ev => unique_ambient viscous radius pv sol.1 sv
    (fun s hs => (sol.2 s hs).2.2.1) ev (fun s hs => (sol.2 s hs).2.2.2.2)⟩

/-- The fixture: `ν = 1/20`, `δ = 1/500`, `n = 100`, `T = 1/5`, `M = 2`, `K0 = 1`,
`G = 453/250`, `Jd = J ν δ`, under the restart hypothesis schema. -/
theorem exists_through_fixture {ρ : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/5) (453/250) g)
    (restart : ∀ k : ℕ, 0 < k → k < 100 → ∀ u, Solves (1/20) ρ L 2 u0 g (k * (1/500)) u →
      normRho ρ L (u (k * (1/500))) ≤ 1) :
    ∃ u, Solves (1/20) ρ L 2 u0 g (1/5) u ∧ ∀ v, PathIn ρ L (1/5) v →
      (∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (v s)) →
      (∀ t ∈ Icc 0 (1/5 : ℝ), v t = mild (1/20) L u0 g v t) → ∀ t ∈ Icc 0 (1/5 : ℝ), v t = u t := by
  obtain ⟨_, selfMap, -, below, contraction, one⟩ := fixture_constants
  exact exists_through (n := 100) (δ := 1/500) (by norm_num) radius (by norm_num) (by norm_num) finite real
    mean solenoidal initial source le_rfl (by linarith) (by linarith) restart

/-! ### Discharging the restart schema from the continuation chain -/

/-- (C3) at one time: `‖v t‖ ≤ V`, `‖u t - v t‖ ≤ b` and `V + b ≤ K0` give `‖u t‖ ≤ K0`. -/
theorem restart_triangle {ρ V b K0 : ℝ} {L : Lengths} {z y : Coeff} (fz : InX ρ L z)
    (fy : InX ρ L y) (velocity : normRho ρ L y ≤ V) (error : normRho ρ L (z - y) ≤ b)
    (check : V + b ≤ K0) : normRho ρ L z ≤ K0 := by
  have decompose : z = (z - y) + y := (sub_add_cancel _ _).symm
  rw [decompose]
  have := normRho_add_le (fz.sub fy) fy
  linarith

/-- Restart bound at any `t ∈ (time 0, time m]` from a chain: with `R = ‖u - v‖` continuous
and satisfying the slope condition on `[time 0, t]` only, `‖v‖ ≤ V_i` on the substeps and
(C3) `V_i + b_i ≤ K0`, `‖u t‖ ≤ K0`. Truncation (`Chain.bound_at`) makes `t` the end of a
chain, so nothing about `u` beyond `t` is used. -/
theorem restart_from_chain {nu ρ K0 t : ℝ} {m : ℕ} {L : Lengths} (c : Continuation.Chain nu m)
    {u v : ℝ → Coeff} {R : ℝ → ℝ} (viscous : 0 < nu)
    (radius : ∀ x, R x = normRho ρ L (u x - v x))
    (lower : c.time 0 < t) (upper : t ≤ c.time m)
    (continuous : ContinuousOn R (Icc (c.time 0) t))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < t → ∀ q,
      Continuation.polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) (fu : InX ρ L (u t))
    (fv : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (v x))
    (velocity : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v x) ≤ (c.step i).V)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ K0) : normRho ρ L (u t) ≤ K0 := by
  obtain ⟨i, hi, inside, error⟩ := c.bound_at viscous lower upper continuous slope_bound initial
  rw [radius] at error
  exact restart_triangle fu (fv i hi t inside) (velocity i hi t inside) error (check i hi)

/-- The restart schema of `exists_through` from a chain spanning `[0, T]`. The remaining
analytic obligation is `dini`: for every partial solution on `[0, k δ]`, continuity of
`‖u - v‖` there and the slope condition before `k δ`. The capped-weight Dini step must
supply it; it is a hypothesis schema on partial solutions, not proved here. -/
theorem restart_schema_of_chain {nu ρ δ T M K0 : ℝ} {n m : ℕ} {L : Lengths} {u0 : Coeff}
    {g v : ℝ → Coeff} (c : Continuation.Chain nu m) (viscous : 0 < nu) (length : 0 < δ)
    (horizon : T = n * δ) (start : c.time 0 = 0) (finish : c.time m = T)
    (fv : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (v x))
    (velocity : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v x) ≤ (c.step i).V)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ K0)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r)
    (dini : ∀ k : ℕ, 0 < k → k < n → ∀ u, Solves nu ρ L M u0 g (k * δ) u →
      ContinuousOn (fun x => normRho ρ L (u x - v x)) (Icc 0 (k * δ)) ∧
      ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < k * δ → ∀ q,
        Continuation.polynomial nu (c.step i).D (c.step i).V (c.step i).ε
          (normRho ρ L (u x - v x)) < q →
          ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ L (u y - v y)) x z < q) :
    ∀ k : ℕ, 0 < k → k < n → ∀ u, Solves nu ρ L M u0 g (k * δ) u →
      normRho ρ L (u (k * δ)) ≤ K0 := by
  intro k positive below u sol
  obtain ⟨continuous, slope_bound⟩ := dini k positive below u sol
  have time_pos : 0 < (k : ℝ) * δ := mul_pos (by exact_mod_cast positive) length
  have time_le : (k : ℝ) * δ ≤ T := by
    rw [horizon]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast below.le) length.le
  have at_zero : u 0 = u0 := ((sol.2 0 ⟨le_rfl, time_pos.le⟩).2.2.2.2).trans (mild_zero _ _ _ _ _)
  refine restart_from_chain c (R := fun y => normRho ρ L (u y - v y)) viscous (fun _ => rfl)
    (by rw [start]; exact time_pos) (by rw [finish]; exact time_le)
    (by rw [start]; exact continuous) slope_bound ?_ (sol.1.inX ⟨time_pos.le, le_rfl⟩) fv
    velocity check
  show normRho ρ L (u (c.time 0) - v (c.time 0)) ≤ _
  rw [start, at_zero]
  exact initial_error

/-- The fixture on `[0, 1/5]` with the restart schema discharged by a chain spanning
`[0, 1/5]`, under the remaining Dini obligation on partial solutions. -/
theorem exists_through_fixture_chain {ρ : ℝ} {m : ℕ} {L : Lengths} {u0 : Coeff}
    {g v : ℝ → Coeff} (c : Continuation.Chain (1/20) m) (radius : 0 ≤ ρ) (finite : InX ρ L u0)
    (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ 1) (source : ForcingPath ρ L (1/5) (453/250) g)
    (start : c.time 0 = 0) (finish : c.time m = 1/5)
    (fv : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (v x))
    (velocity : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v x) ≤ (c.step i).V)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ 1)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r)
    (dini : ∀ k : ℕ, 0 < k → k < 100 → ∀ u, Solves (1/20) ρ L 2 u0 g (k * (1/500)) u →
      ContinuousOn (fun x => normRho ρ L (u x - v x)) (Icc 0 (k * (1/500))) ∧
      ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < k * (1/500) → ∀ q,
        Continuation.polynomial (1/20) (c.step i).D (c.step i).V (c.step i).ε
          (normRho ρ L (u x - v x)) < q →
          ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ L (u y - v y)) x z < q) :
    ∃ u, Solves (1/20) ρ L 2 u0 g (1/5) u ∧ ∀ w, PathIn ρ L (1/5) w →
      (∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (w s)) →
      (∀ t ∈ Icc 0 (1/5 : ℝ), w t = mild (1/20) L u0 g w t) → ∀ t ∈ Icc 0 (1/5 : ℝ), w t = u t :=
  exists_through_fixture radius finite real mean solenoidal initial source
    (restart_schema_of_chain (n := 100) (δ := 1/500) c (by norm_num) (by norm_num) (by norm_num)
      start finish fv velocity check initial_error dini)

/-! ### With per-substep convection factors -/

/-- `restart_from_chain` for a `Continuation.ChainC`. -/
theorem restart_from_chainC {nu ρ K0 t : ℝ} {m : ℕ} {L : Lengths} (c : Continuation.ChainC nu m)
    {u v : ℝ → Coeff} {R : ℝ → ℝ} (viscous : 0 < nu)
    (radius : ∀ x, R x = normRho ρ L (u x - v x))
    (lower : c.time 0 < t) (upper : t ≤ c.time m)
    (continuous : ContinuousOn R (Icc (c.time 0) t))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < t → ∀ q,
      Continuation.polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) (fu : InX ρ L (u t))
    (fv : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (v x))
    (velocity : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v x) ≤ (c.step i).V)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ K0) : normRho ρ L (u t) ≤ K0 := by
  obtain ⟨i, hi, inside, error⟩ := c.bound_at viscous lower upper continuous slope_bound initial
  rw [radius] at error
  exact restart_triangle fu (fv i hi t inside) (velocity i hi t inside) error (check i hi)

/-- `restart_schema_of_chain` for a `Continuation.ChainC`. -/
theorem restart_schema_of_chainC {nu ρ δ T M K0 : ℝ} {n m : ℕ} {L : Lengths} {u0 : Coeff}
    {g v : ℝ → Coeff} (c : Continuation.ChainC nu m) (viscous : 0 < nu) (length : 0 < δ)
    (horizon : T = n * δ) (start : c.time 0 = 0) (finish : c.time m = T)
    (fv : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (v x))
    (velocity : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v x) ≤ (c.step i).V)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ K0)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r)
    (dini : ∀ k : ℕ, 0 < k → k < n → ∀ u, Solves nu ρ L M u0 g (k * δ) u →
      ContinuousOn (fun x => normRho ρ L (u x - v x)) (Icc 0 (k * δ)) ∧
      ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < k * δ → ∀ q,
        Continuation.polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε
          (normRho ρ L (u x - v x)) < q →
          ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ L (u y - v y)) x z < q) :
    ∀ k : ℕ, 0 < k → k < n → ∀ u, Solves nu ρ L M u0 g (k * δ) u →
      normRho ρ L (u (k * δ)) ≤ K0 := by
  intro k positive below u sol
  obtain ⟨continuous, slope_bound⟩ := dini k positive below u sol
  have time_pos : 0 < (k : ℝ) * δ := mul_pos (by exact_mod_cast positive) length
  have time_le : (k : ℝ) * δ ≤ T := by
    rw [horizon]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast below.le) length.le
  have at_zero : u 0 = u0 := ((sol.2 0 ⟨le_rfl, time_pos.le⟩).2.2.2.2).trans (mild_zero _ _ _ _ _)
  refine restart_from_chainC c (R := fun y => normRho ρ L (u y - v y)) viscous (fun _ => rfl)
    (by rw [start]; exact time_pos) (by rw [finish]; exact time_le)
    (by rw [start]; exact continuous) slope_bound ?_ (sol.1.inX ⟨time_pos.le, le_rfl⟩) fv
    velocity check
  show normRho ρ L (u (c.time 0) - v (c.time 0)) ≤ _
  rw [start, at_zero]
  exact initial_error

/-- `exists_through_fixture_chain` for a `Continuation.ChainC`. -/
theorem exists_through_fixture_chainC {ρ : ℝ} {m : ℕ} {L : Lengths} {u0 : Coeff}
    {g v : ℝ → Coeff} (c : Continuation.ChainC (1/20) m) (radius : 0 ≤ ρ) (finite : InX ρ L u0)
    (real : IsReal u0) (mean : MeanZero u0) (solenoidal : Solenoidal L u0)
    (initial : normRho ρ L u0 ≤ 1) (source : ForcingPath ρ L (1/5) (453/250) g)
    (start : c.time 0 = 0) (finish : c.time m = 1/5)
    (fv : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), InX ρ L (v x))
    (velocity : ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h),
      normRho ρ L (v x) ≤ (c.step i).V)
    (check : ∀ i < m, (c.step i).V + (c.step i).b ≤ 1)
    (initial_error : normRho ρ L (u0 - v 0) ≤ (c.step 0).r)
    (dini : ∀ k : ℕ, 0 < k → k < 100 → ∀ u, Solves (1/20) ρ L 2 u0 g (k * (1/500)) u →
      ContinuousOn (fun x => normRho ρ L (u x - v x)) (Icc 0 (k * (1/500))) ∧
      ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < k * (1/500) → ∀ q,
        Continuation.polynomialC (1/20) (c.C i) (c.step i).D (c.step i).V (c.step i).ε
          (normRho ρ L (u x - v x)) < q →
          ∃ᶠ z in 𝓝[>] x, slope (fun y => normRho ρ L (u y - v y)) x z < q) :
    ∃ u, Solves (1/20) ρ L 2 u0 g (1/5) u ∧ ∀ w, PathIn ρ L (1/5) w →
      (∀ s ∈ Icc 0 (1/5 : ℝ), Solenoidal L (w s)) →
      (∀ t ∈ Icc 0 (1/5 : ℝ), w t = mild (1/20) L u0 g w t) → ∀ t ∈ Icc 0 (1/5 : ℝ), w t = u t :=
  exists_through_fixture radius finite real mean solenoidal initial source
    (restart_schema_of_chainC (n := 100) (δ := 1/500) c (by norm_num) (by norm_num) (by norm_num)
      start finish fv velocity check initial_error dini)

end Navier.Stokes3Analytic.Gluing

/-- info: 'Navier.Stokes3Analytic.Gluing.restart_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.restart_identity

/-- info: 'Navier.Stokes3Analytic.Gluing.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.glue

/-- info: 'Navier.Stokes3Analytic.Gluing.local_existence_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.local_existence_from

/-- info: 'Navier.Stokes3Analytic.Gluing.exists_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.exists_through

/-- info: 'Navier.Stokes3Analytic.Gluing.exists_through_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.exists_through_fixture

/-- info: 'Navier.Stokes3Analytic.Gluing.restart_from_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.restart_from_chain

/-- info: 'Navier.Stokes3Analytic.Gluing.restart_schema_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.restart_schema_of_chain

/-- info: 'Navier.Stokes3Analytic.Gluing.exists_through_fixture_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.exists_through_fixture_chain

/-- info: 'Navier.Stokes3Analytic.Gluing.restart_from_chainC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.restart_from_chainC

/-- info: 'Navier.Stokes3Analytic.Gluing.restart_schema_of_chainC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.restart_schema_of_chainC

/-- info: 'Navier.Stokes3Analytic.Gluing.exists_through_fixture_chainC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Gluing.exists_through_fixture_chainC
