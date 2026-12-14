import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Duality
import Navier.Semantics.UnitSign.Language

/-! # A bounded exact language of time-only dual certificates

Model: rational perspective terms `vᵀSᵢv/mᵢ(x)`, start and finish points, contact time `τ`,
horizon `T`, and finite generator lists for `K₁`, `K₂` and the contact set `Z`. Paths start at
time `0`.

Certificate: a contact index `k` and a list of pieces, each with its right endpoint, and, as
rational polynomials in the local time `u ∈ [0, 1]`, a costate `P`, one test vector `zᵢ` per term
and an envelope `Q`. Pieces before `k` use `K₁`, the others `K₂`. This is the landed per-cell
form of `PotentialLower.Verified`, read for perspective terms: no anchor, no branch tag, no
denominator.

Obligations, all claims `Nonnegative` of the unit-interval sign language (`Nonneg`): the rate
tests `2∑ Sᵢzᵢ - P ≥ 0` in both coordinates, and for every generator `w` of the piece's state set
the vertex test `d Q - P_u'·w - d ∑ mᵢ(w) zᵢᵀSᵢzᵢ ≥ 0`, `d` the piece duration and `P_u'` the
derivative in local time. Endpoint zeros are admissible. The other checks are rational: each
`Sᵢ` positive semidefinite, every mass positive at every state generator, the contact index
strictly between `0` and the number of pieces, increasing times, the contact and horizon times.

Price: `P_last(1)·finish - P_first(0)·start - ∑ d ∫₀¹ Q - ∑ support charges`, with the last and
first pieces' costates read at their local ends, the charge at a cut being the largest value of the
costate jump on the generators of `K₁`, `Z` or `K₂`. It is a rational
computed from the evidence. A valid certificate prices from below every forward path with states
in the hull of the `K₁` generators up to `τ` and of the `K₂` generators afterwards and the contact
state in the hull of the `Z` generators; if every rate test vanishes identically, every such path
regardless of rate signs.
-/

open MeasureTheory Set Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc

open PotentialLower (Coord dot rate AC)

noncomputable section

/-! ## Sign claims -/

/-- The claim `Nonnegative` of `Navier.Semantics.UnitSign`. -/
def Nonneg (p : ℚ[X]) : Prop := ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ aeval u p

/-- A claim `Nonneg` holds exactly when a unit-interval sign certificate replays. -/
theorem nonneg_iff_certificate (p : ℚ[X]) :
    Nonneg p ↔ ∃ c : Navier.Semantics.UnitSign.Certificate, c.Valid p :=
  (Navier.Semantics.UnitSign.nonnegative_iff p).symm

/-! ## Rational data -/

/-- A rational term: form `[[s₁₁, s₁₂], [s₁₂, s₂₂]]`, mass `base + slope·x`. -/
structure RatTerm where
  s₁₁ : ℚ
  s₁₂ : ℚ
  s₂₂ : ℚ
  base : ℚ
  slope : ℚ × ℚ

/-- A rational point read in `ℝ²`. -/
def toCoord (w : ℚ × ℚ) : Coord := ((w.1 : ℝ), (w.2 : ℝ))

/-- The convex hull of a generator list. -/
def hull (V : List (ℚ × ℚ)) : Set Coord := convexHull ℝ (toCoord '' {w | w ∈ V})

def dotQ (p w : ℚ × ℚ) : ℚ := p.1 * w.1 + p.2 * w.2

namespace RatTerm

def real (T : RatTerm) : Term :=
  ⟨⟨T.s₁₁, T.s₁₂, T.s₂₂⟩, T.base, ((T.slope.1 : ℝ), (T.slope.2 : ℝ))⟩

def mass (T : RatTerm) (w : ℚ × ℚ) : ℚ := T.base + dotQ T.slope w

def PosSemidef (T : RatTerm) : Prop := 0 ≤ T.s₁₁ ∧ 0 ≤ T.s₂₂ ∧ T.s₁₂ ^ 2 ≤ T.s₁₁ * T.s₂₂

theorem real_mass (T : RatTerm) (w : ℚ × ℚ) : T.real.mass (toCoord w) = (T.mass w : ℝ) := by
  simp only [real, Term.mass, mass, dotQ, toCoord, dot]
  push_cast
  ring

theorem real_posSemidef {T : RatTerm} (h : T.PosSemidef) : T.real.form.PosSemidef := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [real]
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃

/-- `zᵀSz` on a polynomial pair. -/
def quad (T : RatTerm) (z : ℚ[X] × ℚ[X]) : ℚ[X] :=
  C T.s₁₁ * z.1 ^ 2 + 2 * C T.s₁₂ * z.1 * z.2 + C T.s₂₂ * z.2 ^ 2

/-- `S z` on a polynomial pair. -/
def apply (T : RatTerm) (z : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] :=
  (C T.s₁₁ * z.1 + C T.s₁₂ * z.2, C T.s₁₂ * z.1 + C T.s₂₂ * z.2)

end RatTerm

/-- The model. Paths run on `[0, horizon]` and meet the hull of `touch` at `contact`. -/
structure Model (ι : Type) where
  terms : ι → RatTerm
  start : ℚ × ℚ
  finish : ℚ × ℚ
  contact : ℚ
  horizon : ℚ
  first : List (ℚ × ℚ)
  second : List (ℚ × ℚ)
  touch : List (ℚ × ℚ)

variable {ι : Type} [Fintype ι]

/-- The perspective integrand of the model. Division by a vanishing mass gives `0` in Lean; the
checks of `Certificate.Valid` require positive masses at the state generators. -/
def Model.integrand (M : Model ι) (x v : Coord) : ℝ :=
  DualArc.integrand (fun i => (M.terms i).real) x v

/-! ## Certificates -/

/-- One piece in local time `u ∈ [0, 1]`. -/
structure Piece (ι : Type) where
  stop : ℚ
  costate : ℚ[X] × ℚ[X]
  tests : ι → ℚ[X] × ℚ[X]
  envelope : ℚ[X]

instance : Inhabited (Piece ι) := ⟨⟨0, (0, 0), fun _ => (0, 0), 0⟩⟩

structure Certificate (ι : Type) where
  pieces : List (Piece ι)
  cut : ℕ

namespace Certificate

variable (c : Certificate ι)

def length : ℕ := c.pieces.length

def piece (j : ℕ) : Piece ι := c.pieces.getD j default

/-- Partition times: `0`, then the right endpoints. -/
def time (j : ℕ) : ℚ := if j = 0 then 0 else (c.piece (j - 1)).stop

def duration (j : ℕ) : ℚ := c.time (j + 1) - c.time j

/-- Generators of the state set of piece `j`. -/
def slab (M : Model ι) (j : ℕ) : List (ℚ × ℚ) := if j < c.cut then M.first else M.second

/-- Generators charged at cut `j`. -/
def cutSet (M : Model ι) (j : ℕ) : List (ℚ × ℚ) :=
  if j < c.cut then M.first else if j = c.cut then M.touch else M.second

end Certificate

/-- Both coordinates at `u`. -/
def evalPair (u : ℚ) (P : ℚ[X] × ℚ[X]) : ℚ × ℚ := (P.1.eval u, P.2.eval u)

/-- The largest value of `q·w` over a list; `0` for the empty list, whose hull is empty. -/
def support (V : List (ℚ × ℚ)) (q : ℚ × ℚ) : ℚ :=
  V.foldr (fun w m => max (dotQ q w) m) (dotQ q (V.headD 0))

/-- `∫₀¹ p`, summed over the support of `p`. -/
def mean (p : ℚ[X]) : ℚ := p.sum fun n a => a / (n + 1)

@[simp] theorem mean_C (q : ℚ) : mean (C q) = q := by
  simp [mean, sum_C_index]

@[simp] theorem mean_zero : mean 0 = 0 := by
  simp [mean]

@[simp] theorem mean_one : mean 1 = 1 := by
  rw [← C_1, mean_C]

@[simp] theorem mean_ofNat (n : ℕ) [n.AtLeastTwo] : mean (OfNat.ofNat n) = OfNat.ofNat n := by
  rw [← map_ofNat C n, mean_C]

namespace Piece

variable (terms : ι → RatTerm) (p : Piece ι)

/-- `2∑ Sᵢzᵢ - P`; `Valid` asks both coordinates nonnegative on `[0, 1]`. -/
def rateTest : ℚ[X] × ℚ[X] :=
  (2 * ∑ i, ((terms i).apply (p.tests i)).1 - p.costate.1,
    2 * ∑ i, ((terms i).apply (p.tests i)).2 - p.costate.2)

/-- `d Q - P_u'·w - d ∑ mᵢ(w) zᵢᵀSᵢzᵢ`. -/
def vertexTest (d : ℚ) (w : ℚ × ℚ) : ℚ[X] :=
  C d * p.envelope - (C w.1 * derivative p.costate.1 + C w.2 * derivative p.costate.2) -
    C d * ∑ i, C ((terms i).mass w) * (terms i).quad (p.tests i)

end Piece

namespace Certificate

variable (M : Model ι) (c : Certificate ι)

/-- The costate jump at cut `j`. -/
def jump (j : ℕ) : ℚ × ℚ :=
  evalPair 0 (c.piece j).costate - evalPair 1 (c.piece (j - 1)).costate

/-- The exact rational price. -/
def price : ℚ :=
  dotQ (evalPair 1 (c.piece (c.length - 1)).costate) M.finish -
    dotQ (evalPair 0 (c.piece 0).costate) M.start -
    (∑ j ∈ Finset.range c.length, c.duration j * mean (c.piece j).envelope) -
    ∑ j ∈ Finset.Ico 1 c.length, support (c.cutSet M j) (c.jump j)

/-- The checks of the bounded language. -/
structure Valid : Prop where
  psd : ∀ i, (M.terms i).PosSemidef
  mass_pos : ∀ w ∈ M.first ++ M.second, ∀ i, 0 < (M.terms i).mass w
  cut_pos : 0 < c.cut
  cut_lt : c.cut < c.length
  steps : ∀ j < c.length, c.time j < c.time (j + 1)
  at_contact : c.time c.cut = M.contact
  at_horizon : c.time c.length = M.horizon
  rate_tests : ∀ j < c.length,
    Nonneg ((c.piece j).rateTest M.terms).1 ∧ Nonneg ((c.piece j).rateTest M.terms).2
  vertex_tests : ∀ j < c.length, ∀ w ∈ c.slab M j,
    Nonneg ((c.piece j).vertexTest M.terms (c.duration j) w)

/-- Every rate test vanishes identically, `P = 2∑ Sᵢzᵢ`: the envelope then covers every rate, as in
an `H`-only dual. -/
def Free : Prop := ∀ j < c.length, (c.piece j).rateTest M.terms = (0, 0)

end Certificate

/-! ## Evaluation -/

/-- Both coordinates at a real point. -/
def realPair (u : ℝ) (P : ℚ[X] × ℚ[X]) : Coord := (aeval u P.1, aeval u P.2)

theorem aeval_rat (p : ℚ[X]) (x : ℚ) : aeval (x : ℝ) p = ((Polynomial.eval x p : ℚ) : ℝ) := by
  have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) x p
  simpa using h

theorem realPair_rat (P : ℚ[X] × ℚ[X]) (x : ℚ) : realPair x P = toCoord (evalPair x P) := by
  simp only [realPair, toCoord, evalPair, aeval_rat]

theorem dot_toCoord (p w : ℚ × ℚ) : dot (toCoord p) (toCoord w) = (dotQ p w : ℝ) := by
  simp only [dot, toCoord, dotQ]
  push_cast
  ring

theorem toCoord_sub (p q : ℚ × ℚ) : toCoord (p - q) = toCoord p - toCoord q := by
  simp only [toCoord, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub]
  rfl

theorem aeval_quad (T : RatTerm) (z : ℚ[X] × ℚ[X]) (u : ℝ) :
    aeval u (T.quad z) = T.real.form.eval (realPair u z) := by
  simp only [RatTerm.quad, RatTerm.real, Form.eval, realPair, map_add, map_mul, map_pow,
    aeval_C, eq_ratCast, map_ofNat]

theorem aeval_rateTest (terms : ι → RatTerm) (p : Piece ι) (u : ℝ) :
    -realPair u ((p.rateTest terms).1, (p.rateTest terms).2) =
      testResidual (fun i => (terms i).real) (realPair u p.costate)
        (fun i => realPair u (p.tests i)) := by
  simp only [Piece.rateTest, testResidual, realPair, RatTerm.apply, RatTerm.real, Form.apply,
    map_sub, map_mul, map_add, map_sum, aeval_C, eq_ratCast, map_ofNat]
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_sum, Prod.snd_sum] <;> ring

theorem aeval_vertexTest (terms : ι → RatTerm) (p : Piece ι) (d : ℚ) (w : ℚ × ℚ) (u : ℝ) :
    aeval u (p.vertexTest terms d w) =
      d * aeval u p.envelope - dot (realPair u (derivative p.costate.1,
        derivative p.costate.2)) (toCoord w) -
        d * testValue (fun i => (terms i).real) (fun i => realPair u (p.tests i)) (toCoord w) := by
  simp only [Piece.vertexTest, testValue, map_sub, map_mul, map_add, map_sum, aeval_C,
    eq_ratCast, aeval_quad, RatTerm.real_mass]
  simp only [dot, realPair, toCoord]
  ring

theorem aeval_mean (p : ℚ[X]) : ∫ u in (0 : ℝ)..1, aeval u p = (mean p : ℝ) := by
  simp only [aeval_def, eval₂_eq_sum, mean, Polynomial.sum]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i (u : ℝ) => (algebraMap ℚ ℝ) (p.coeff i) * u ^ i)
    (fun i _ => by apply Continuous.intervalIntegrable; fun_prop)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero, eq_ratCast]
  ring

theorem le_support {V : List (ℚ × ℚ)} {w : ℚ × ℚ} (hw : w ∈ V) (q : ℚ × ℚ) :
    dotQ q w ≤ support V q := by
  unfold support
  generalize dotQ q (V.headD 0) = init
  induction V with
  | nil => simp at hw
  | cons a V ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hw with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- A charge dominates the jump on the hull of its generators. -/
theorem support_hull {V : List (ℚ × ℚ)} (q : ℚ × ℚ) :
    ∀ x ∈ hull V, dot (toCoord q) x ≤ (support V q : ℝ) := by
  refine hull_le (φ := dot (toCoord q)) (fun x y a b _ => by rw [dot_add, dot_smul, dot_smul]) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [dot_toCoord]
  exact_mod_cast le_support hw q

/-! ## Physical time on a piece -/

/-- A polynomial in local time read in physical time on `[a, a + d]`. -/
def onPiece (a d : ℝ) (P : ℚ[X] × ℚ[X]) (s : ℝ) : Coord := realPair ((s - a) / d) P

theorem onPiece_ac (a d : ℝ) (P : ℚ[X] × ℚ[X]) (b : ℝ) : AC (onPiece a d P) a b := by
  have one (p : ℚ[X]) : AbsolutelyContinuousOnInterval (fun s => aeval ((s - a) / d) p) a b := by
    have smooth : ContDiff ℝ 1 (fun s => aeval ((s - a) / d) p) :=
      (p.contDiff_aeval 1).comp ((contDiff_id.sub contDiff_const).div_const d)
    obtain ⟨_, hl⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc a b)
      isCompact_uIcc
    exact hl.absolutelyContinuousOnInterval
  exact ⟨one P.1, one P.2⟩

theorem rate_onPiece (a d : ℝ) (P : ℚ[X] × ℚ[X]) (s : ℝ) :
    rate (onPiece a d P) s =
      d⁻¹ • realPair ((s - a) / d) (derivative P.1, derivative P.2) := by
  have one (p : ℚ[X]) : deriv (fun s => aeval ((s - a) / d) p) s =
      d⁻¹ * aeval ((s - a) / d) (derivative p) := by
    have h := (Polynomial.hasDerivAt_aeval p ((s - a) / d)).comp s
      (((hasDerivAt_id' s).sub_const a).div_const d)
    have e : (fun s => aeval ((s - a) / d) p) = (fun x => aeval x p) ∘ fun x => (x - a) / d := rfl
    rw [e, h.deriv]
    ring
  simp only [rate, onPiece, realPair, one, Prod.smul_mk, smul_eq_mul]

theorem integral_onPiece {a d : ℝ} (hd : 0 < d) (p : ℚ[X]) :
    ∫ s in a..a + d, aeval ((s - a) / d) p = d * mean p := by
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub (fun u => aeval u p) hd.ne' (a / d)]
  have h₁ : (a + d) / d - a / d = 1 := by
    field_simp
    ring
  rw [h₁, sub_self, aeval_mean, smul_eq_mul]

/-! ## Soundness -/

namespace Certificate

variable {M : Model ι} {c : Certificate ι}

/-- The costate of piece `j` in physical time. -/
def costateAt (c : Certificate ι) (j : ℕ) : ℝ → Coord :=
  onPiece (c.time j) (c.duration j) (c.piece j).costate

/-- The envelope of piece `j` in physical time. -/
def envelopeAt (c : Certificate ι) (j : ℕ) (s : ℝ) : ℝ :=
  aeval ((s - c.time j) / c.duration j) (c.piece j).envelope

omit [Fintype ι] in
theorem time_zero (c : Certificate ι) : c.time 0 = 0 := by simp [time]

theorem Valid.duration_pos (hc : c.Valid M) {j : ℕ} (hj : j < c.length) :
    (0 : ℝ) < c.duration j := by
  have := hc.steps j hj
  simp only [duration]
  exact_mod_cast sub_pos.2 this

omit [Fintype ι] in
theorem time_succ (c : Certificate ι) (j : ℕ) :
    (c.time (j + 1) : ℝ) = c.time j + c.duration j := by
  simp only [duration]
  push_cast
  ring

omit [Fintype ι] in
theorem costateAt_left (c : Certificate ι) (j : ℕ) :
    c.costateAt j (c.time j) = toCoord (evalPair 0 (c.piece j).costate) := by
  simp only [costateAt, onPiece, sub_self, zero_div]
  simpa using realPair_rat (c.piece j).costate 0

omit [Fintype ι] in
theorem costateAt_right (c : Certificate ι) {j : ℕ} (hd : (c.duration j : ℝ) ≠ 0) :
    c.costateAt j (c.time (j + 1)) = toCoord (evalPair 1 (c.piece j).costate) := by
  simp only [costateAt, onPiece, time_succ, add_sub_cancel_left, div_self hd]
  simpa using realPair_rat (c.piece j).costate 1

theorem Valid.wet_slab (hc : c.Valid M) (j : ℕ) :
    ∀ x ∈ toCoord '' {w | w ∈ c.slab M j}, x ∈ wet (fun i => (M.terms i).real) := by
  rintro _ ⟨w, hw, rfl⟩ i
  rw [RatTerm.real_mass]
  have hw' : w ∈ M.first ++ M.second := by
    simp only [slab, Set.mem_setOf_eq] at hw
    split_ifs at hw <;> simp [hw]
  exact_mod_cast hc.mass_pos w hw' i

/-- The envelope of a valid piece in local time `u ∈ [0, 1]`, for forward rates. -/
theorem Valid.envelope_local (hc : c.Valid M) {j : ℕ} (hj : j < c.length) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ hull (c.slab M j), ∀ v ∈ forward,
      dot (((c.duration j : ℝ))⁻¹ • realPair u (derivative (c.piece j).costate.1,
        derivative (c.piece j).costate.2)) x + dot (realPair u (c.piece j).costate) v -
        M.integrand x v ≤ aeval u (c.piece j).envelope := by
  have hd := hc.duration_pos hj
  refine envelope_of_tests (terms := fun i => (M.terms i).real)
    (fun i => RatTerm.real_posSemidef (hc.psd i)) (hc.wet_slab j)
    (z := fun i => realPair u ((c.piece j).tests i)) ?_ ?_
  · rw [← aeval_rateTest]
    obtain ⟨h₁, h₂⟩ := hc.rate_tests j hj
    exact ⟨neg_nonpos.2 (h₁ u hu), neg_nonpos.2 (h₂ u hu)⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h := hc.vertex_tests j hj w hw u hu
    rw [aeval_vertexTest] at h
    rw [smul_dot]
    have e : ((c.duration j : ℝ))⁻¹ * dot (realPair u (derivative (c.piece j).costate.1,
        derivative (c.piece j).costate.2)) (toCoord w) =
        (dot (realPair u (derivative (c.piece j).costate.1,
        derivative (c.piece j).costate.2)) (toCoord w)) / c.duration j := by ring
    rw [e, div_add' _ _ _ hd.ne', div_le_iff₀ hd]
    linarith

/-- The envelope of a valid piece for forward rates. -/
theorem Valid.envelope (hc : c.Valid M) {j : ℕ} (hj : j < c.length) {s : ℝ}
    (hs : s ∈ Ioo (c.time j : ℝ) (c.time (j + 1))) :
    ∀ x ∈ hull (c.slab M j), ∀ v ∈ forward,
      dot (rate (c.costateAt j) s) x + dot (c.costateAt j s) v - M.integrand x v ≤
        c.envelopeAt j s := by
  have hd := hc.duration_pos hj
  have hu : (s - c.time j) / c.duration j ∈ Icc (0 : ℝ) 1 := by
    rw [time_succ] at hs
    refine ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩
  intro x hx v hv
  rw [costateAt, rate_onPiece]
  exact hc.envelope_local hj hu x hx v hv

/-- The envelope of a free piece for every rate. -/
theorem Valid.envelope_free (hc : c.Valid M) (hf : c.Free M) {j : ℕ} (hj : j < c.length)
    {s : ℝ} (hs : s ∈ Ioo (c.time j : ℝ) (c.time (j + 1))) :
    ∀ x ∈ hull (c.slab M j), ∀ v : Coord,
      dot (rate (c.costateAt j) s) x + dot (c.costateAt j s) v - M.integrand x v ≤
        c.envelopeAt j s := by
  have hd := hc.duration_pos hj
  set u := (s - c.time j) / c.duration j
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    rw [time_succ] at hs
    refine ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩
  have key := envelope_of_tests_free (terms := fun i => (M.terms i).real)
    (fun i => RatTerm.real_posSemidef (hc.psd i)) (hc.wet_slab j)
    (P := realPair u (c.piece j).costate)
    (P' := ((c.duration j : ℝ))⁻¹ • realPair u (derivative (c.piece j).costate.1,
      derivative (c.piece j).costate.2))
    (z := fun i => realPair u ((c.piece j).tests i)) (q := c.envelopeAt j s) ?_ ?_
  · intro x hx v
    rw [costateAt, rate_onPiece]
    exact key x hx v
  · rw [← aeval_rateTest, hf j hj]
    simp [realPair]
  · rintro _ ⟨w, hw, rfl⟩
    have h := hc.vertex_tests j hj w hw u hu
    rw [aeval_vertexTest] at h
    rw [smul_dot, envelopeAt]
    have e : ((c.duration j : ℝ))⁻¹ * dot (realPair u (derivative (c.piece j).costate.1,
        derivative (c.piece j).costate.2)) (toCoord w) =
        (dot (realPair u (derivative (c.piece j).costate.1,
        derivative (c.piece j).costate.2)) (toCoord w)) / c.duration j := by ring
    rw [e, div_add' _ _ _ hd.ne', div_le_iff₀ hd]
    linarith

/-- Soundness from the piece envelopes, for any rate set `R` the envelopes cover. -/
theorem Valid.price_le (hc : c.Valid M) {R : Set Coord}
    (env : ∀ j < c.length, ∀ s ∈ Ioo (c.time j : ℝ) (c.time (j + 1)), ∀ x ∈ hull (c.slab M j),
      ∀ v ∈ R, dot (rate (c.costateAt j) s) x + dot (c.costateAt j s) v - M.integrand x v ≤
        c.envelopeAt j s)
    {r : ℝ → Coord} (hr : AC r 0 M.horizon) (start : r 0 = toCoord M.start)
    (finish : r M.horizon = toCoord M.finish)
    (first : ∀ t ∈ Icc (0 : ℝ) M.contact, r t ∈ hull M.first)
    (second : ∀ t ∈ Icc (M.contact : ℝ) M.horizon, r t ∈ hull M.second)
    (touch : r M.contact ∈ hull M.touch)
    (rates : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) M.horizon), rate r t ∈ R)
    (finite : IntegrableOn (fun t => M.integrand (r t) (rate r t)) (Ioc 0 (M.horizon : ℝ))) :
    (c.price M : ℝ) ≤ ∫ t in (0 : ℝ)..M.horizon, M.integrand (r t) (rate r t) := by
  have hk := hc.cut_pos
  have hkN := hc.cut_lt
  have t0 : ((c.time 0 : ℚ) : ℝ) = 0 := by simp [time_zero]
  have tk : ((c.time c.cut : ℚ) : ℝ) = M.contact := by rw [hc.at_contact]
  have tN : ((c.time c.length : ℚ) : ℝ) = M.horizon := by rw [hc.at_horizon]
  have mono : ∀ j < c.length, ((c.time j : ℚ) : ℝ) ≤ c.time (j + 1) := fun j hj => by
    exact_mod_cast (hc.steps j hj).le
  have h0k : (0 : ℝ) ≤ M.contact := by
    rw [← t0, ← tk]
    exact chain_le (t := fun j => (c.time j : ℝ)) mono (Nat.zero_le c.cut) hkN.le
  have hkT : (M.contact : ℝ) ≤ M.horizon := by
    rw [← tk, ← tN]
    exact chain_le (t := fun j => (c.time j : ℝ)) mono hkN.le le_rfl
  have jumpEq (j : ℕ) (hj : j ∈ Finset.Ico 1 c.length) :
      c.costateAt j (c.time j) - c.costateAt (j - 1) (c.time j) = toCoord (c.jump j) := by
    simp only [Finset.mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h₂ := (hc.duration_pos (j := i) (by omega)).ne'
    rw [Nat.add_sub_cancel, costateAt_left, costateAt_right c h₂, jump, Nat.add_sub_cancel,
      toCoord_sub]
  have charge (j : ℕ) (hj : j ∈ Finset.Ico 1 c.length) (V : List (ℚ × ℚ)) (hV : c.cutSet M j = V) :
      ∀ x ∈ hull V, dot (c.costateAt j (c.time j) - c.costateAt (j - 1) (c.time j)) x ≤
        ((support (c.cutSet M j) (c.jump j) : ℚ) : ℝ) := by
    rw [jumpEq j hj, hV]
    exact support_hull _
  have h := weak_duality (L := M.integrand) (R₁ := R) (R₂ := R) (K₁ := hull M.first)
    (K₂ := hull M.second) (Z := hull M.touch) hk hkN (t := fun j => (c.time j : ℝ))
    (P := c.costateAt) (Q := c.envelopeAt)
    (c := fun j => ((support (c.cutSet M j) (c.jump j) : ℚ) : ℝ)) mono
    (fun j _ => onPiece_ac _ _ _ _)
    (fun j _ => by
      unfold envelopeAt
      exact ((Polynomial.continuous_aeval (c.piece j).envelope).comp
        ((continuous_id.sub continuous_const).div_const _)).intervalIntegrable _ _)
    (fun j hj s hs x hx v hv => by
      have := env j (by omega) s hs
      simp only [slab, hj, if_true] at this
      exact this x hx v hv)
    (fun j hj hj' s hs x hx v hv => by
      have := env j hj' s hs
      simp only [slab, show ¬ j < c.cut by omega, if_false] at this
      exact this x hx v hv)
    (fun j hj hj' => charge j (by simp only [Finset.mem_Ico]; omega) _
      (by simp [cutSet, hj']))
    (fun j hj hj' => charge j (by simp only [Finset.mem_Ico]; omega) _
      (by simp [cutSet, show ¬ j < c.cut by omega, show j ≠ c.cut by omega]))
    (charge c.cut (by simp only [Finset.mem_Ico]; omega) _ (by simp [cutSet]))
    (by rw [t0, tN]; exact hr) (by rw [t0, tk]; exact first) (by rw [tk, tN]; exact second)
    (by rw [tk]; exact touch)
    (ae_restrict_of_ae_restrict_of_subset (by rw [t0, tk]; exact Ioc_subset_Ioc le_rfl hkT)
      rates)
    (ae_restrict_of_ae_restrict_of_subset (by rw [tk, tN]; exact Ioc_subset_Ioc h0k le_rfl)
      rates)
    (by rw [t0, tN]; exact finite)
  have hN : 0 < c.length := by omega
  have e₁ : c.length - 1 + 1 = c.length := by omega
  have endRight : c.costateAt (c.length - 1) (c.time c.length) =
      toCoord (evalPair 1 (c.piece (c.length - 1)).costate) := by
    have := costateAt_right c (j := c.length - 1) (hc.duration_pos (by omega)).ne'
    rwa [e₁] at this
  have endLeft : c.costateAt 0 (c.time 0) = toCoord (evalPair 0 (c.piece 0).costate) :=
    costateAt_left c 0
  have integrals : ∀ j ∈ Finset.range c.length,
      ∫ s in (c.time j : ℝ)..c.time (j + 1), c.envelopeAt j s =
        ((c.duration j * mean (c.piece j).envelope : ℚ) : ℝ) := by
    intro j hj
    rw [time_succ, Rat.cast_mul]
    exact integral_onPiece (hc.duration_pos (Finset.mem_range.1 hj)) _
  simp only [endRight, endLeft, Finset.sum_congr rfl integrals] at h
  rw [t0, tN, start, finish] at h
  have goal : (c.price M : ℝ) = dot (toCoord (evalPair 1 (c.piece (c.length - 1)).costate))
      (toCoord M.finish) - dot (toCoord (evalPair 0 (c.piece 0).costate)) (toCoord M.start) -
      (∑ j ∈ Finset.range c.length, ((c.duration j * mean (c.piece j).envelope : ℚ) : ℝ)) -
      ∑ j ∈ Finset.Ico 1 c.length, ((support (c.cutSet M j) (c.jump j) : ℚ) : ℝ) := by
    simp only [price, dot_toCoord]
    push_cast
    ring
  rw [goal]
  exact h

/-- Headline soundness. A valid certificate prices from below every absolutely continuous path on
`[0, T]` from `start` to `finish` with states in the hull of `first` up to `τ` and of `second`
afterwards, `r(τ)` in the hull of `touch`, forward rates almost everywhere and integrable action.
Nothing is assumed about how the evidence was found. -/
theorem Valid.lower (hc : c.Valid M) {r : ℝ → Coord} (hr : AC r 0 M.horizon)
    (start : r 0 = toCoord M.start) (finish : r M.horizon = toCoord M.finish)
    (first : ∀ t ∈ Icc (0 : ℝ) M.contact, r t ∈ hull M.first)
    (second : ∀ t ∈ Icc (M.contact : ℝ) M.horizon, r t ∈ hull M.second)
    (touch : r M.contact ∈ hull M.touch)
    (forwardRates : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) M.horizon),
      0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => M.integrand (r t) (rate r t)) (Ioc 0 (M.horizon : ℝ))) :
    (c.price M : ℝ) ≤ ∫ t in (0 : ℝ)..M.horizon, M.integrand (r t) (rate r t) :=
  hc.price_le (R := forward) (fun _ hj _ hs => hc.envelope hj hs) hr start finish first second
    touch forwardRates finite

/-- A free certificate prices every path of the class from below, whatever the rate signs. -/
theorem Valid.relaxed_lower (hc : c.Valid M) (hf : c.Free M) {r : ℝ → Coord}
    (hr : AC r 0 M.horizon) (start : r 0 = toCoord M.start)
    (finish : r M.horizon = toCoord M.finish)
    (first : ∀ t ∈ Icc (0 : ℝ) M.contact, r t ∈ hull M.first)
    (second : ∀ t ∈ Icc (M.contact : ℝ) M.horizon, r t ∈ hull M.second)
    (touch : r M.contact ∈ hull M.touch)
    (finite : IntegrableOn (fun t => M.integrand (r t) (rate r t)) (Ioc 0 (M.horizon : ℝ))) :
    (c.price M : ℝ) ≤ ∫ t in (0 : ℝ)..M.horizon, M.integrand (r t) (rate r t) :=
  hc.price_le (R := univ) (fun _ hj _ hs x hx v _ => hc.envelope_free hf hj hs x hx v) hr start
    finish first second touch (ae_of_all _ fun _ => mem_univ _) finite

end Certificate

/-! ## Brackets and budgets -/

/-- The forward class of the model: the hypotheses of `Valid.lower`, and `0 < τ < T`, which a
valid certificate implies (`Valid.ordered`). -/
structure Model.Admissible (M : Model ι) (r : ℝ → Coord) : Prop where
  ac : AC r 0 M.horizon
  start : r 0 = toCoord M.start
  finish : r M.horizon = toCoord M.finish
  first : ∀ t ∈ Icc (0 : ℝ) M.contact, r t ∈ hull M.first
  second : ∀ t ∈ Icc (M.contact : ℝ) M.horizon, r t ∈ hull M.second
  touch : r M.contact ∈ hull M.touch
  forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) M.horizon), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2
  finite : IntegrableOn (fun t => M.integrand (r t) (rate r t)) (Ioc 0 (M.horizon : ℝ))
  ordered : 0 < M.contact ∧ M.contact < M.horizon

/-- The rate-relaxed class: the forward condition dropped. -/
structure Model.Relaxed (M : Model ι) (r : ℝ → Coord) : Prop where
  ac : AC r 0 M.horizon
  start : r 0 = toCoord M.start
  finish : r M.horizon = toCoord M.finish
  first : ∀ t ∈ Icc (0 : ℝ) M.contact, r t ∈ hull M.first
  second : ∀ t ∈ Icc (M.contact : ℝ) M.horizon, r t ∈ hull M.second
  touch : r M.contact ∈ hull M.touch
  finite : IntegrableOn (fun t => M.integrand (r t) (rate r t)) (Ioc 0 (M.horizon : ℝ))
  ordered : 0 < M.contact ∧ M.contact < M.horizon

theorem Model.Admissible.relaxed {M : Model ι} {r : ℝ → Coord} (h : M.Admissible r) :
    M.Relaxed r :=
  ⟨h.ac, h.start, h.finish, h.first, h.second, h.touch, h.finite, h.ordered⟩

/-- A model without `0 < τ < T` admits no path, forward or rate-relaxed. -/
theorem Model.not_relaxed {M : Model ι} (h : ¬ (0 < M.contact ∧ M.contact < M.horizon))
    (r : ℝ → Coord) : ¬ M.Relaxed r :=
  fun hr => h hr.ordered

theorem Model.not_admissible {M : Model ι} (h : ¬ (0 < M.contact ∧ M.contact < M.horizon))
    (r : ℝ → Coord) : ¬ M.Admissible r :=
  fun hr => M.not_relaxed h r hr.relaxed

/-- The action of a path over the horizon. -/
def Model.action (M : Model ι) (r : ℝ → Coord) : ℝ :=
  ∫ t in (0 : ℝ)..M.horizon, M.integrand (r t) (rate r t)

/-- The actions of the forward class. -/
def Model.actions (M : Model ι) : Set ℝ := {a | ∃ r, M.Admissible r ∧ M.action r = a}

/-- The actions of the rate-relaxed class. -/
def Model.relaxedActions (M : Model ι) : Set ℝ := {a | ∃ r, M.Relaxed r ∧ M.action r = a}

namespace Certificate

variable {M : Model ι} {c : Certificate ι}

theorem Valid.time_lt (hc : c.Valid M) {i j : ℕ} (hij : i + 1 ≤ j) (hj : j ≤ c.length) :
    c.time i < c.time j := by
  induction j, hij using Nat.le_induction with
  | base => exact hc.steps i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (hc.steps j (by omega))

/-- A valid certificate forces `0 < τ < T`. -/
theorem Valid.ordered (hc : c.Valid M) : 0 < M.contact ∧ M.contact < M.horizon := by
  have h₁ := hc.time_lt (i := 0) (j := c.cut) hc.cut_pos hc.cut_lt.le
  have h₂ := hc.time_lt (i := c.cut) (j := c.length) hc.cut_lt le_rfl
  rw [time_zero, hc.at_contact] at h₁
  rw [hc.at_contact, hc.at_horizon] at h₂
  exact ⟨h₁, h₂⟩

theorem Valid.le_action (hc : c.Valid M) {r : ℝ → Coord} (hr : M.Admissible r) :
    (c.price M : ℝ) ≤ M.action r :=
  hc.lower hr.ac hr.start hr.finish hr.first hr.second hr.touch hr.forward hr.finite

/-- A free certificate prices every path of the rate-relaxed class from below. -/
theorem Valid.le_relaxed (hc : c.Valid M) (hf : c.Free M) {r : ℝ → Coord} (hr : M.Relaxed r) :
    (c.price M : ℝ) ≤ M.action r :=
  hc.relaxed_lower hf hr.ac hr.start hr.finish hr.first hr.second hr.touch hr.finite

/-- A valid certificate and a checked path of upper price `U` bracket the infimum. -/
theorem Valid.bracket (hc : c.Valid M) {r₀ : ℝ → Coord} (hr₀ : M.Admissible r₀) {U : ℝ}
    (hU : M.action r₀ ≤ U) : (c.price M : ℝ) ≤ sInf M.actions ∧ sInf M.actions ≤ U := by
  have ne : M.actions.Nonempty := ⟨_, r₀, hr₀, rfl⟩
  constructor
  · refine le_csInf ne ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hc.le_action hr
  · have bdd : BddBelow M.actions := by
      refine ⟨(c.price M : ℝ), ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact hc.le_action hr
    exact (csInf_le bdd ⟨r₀, hr₀, rfl⟩).trans hU

/-- A price above a budget refutes affordability: every admissible path costs more. A price
equal to the budget gives only `budget ≤ action` and decides neither way
(`Obstruction.budget_undecided`). -/
theorem Valid.refutes (hc : c.Valid M) {B : ℝ} (hB : B < c.price M) {r : ℝ → Coord}
    (hr : M.Admissible r) : B < M.action r :=
  hB.trans_le (hc.le_action hr)

end Certificate

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc
