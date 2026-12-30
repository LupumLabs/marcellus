import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffLaw
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxSites
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxField

/-! # Interval bounds between the two maxima

Eight vertical strips cover the closed square of half-width δ. The top and
bottom have opposite signs for the angular equation. Along its tangent field
the second derivative of G is strictly positive throughout the square.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffBounds

open Set RidgeBoxRange RidgeBoxTest RidgeBoxValid RidgeBoxSites RidgeBoxField RidgeExampleData
open RidgeDiff RidgeDiffLaw

set_option autoImplicit false

theorem law : Law bands reals Covers (fun A _ => 0 < A.lo) := by
  refine ⟨?_, ?_, ?_, Covers.add, Covers.sub, Covers.neg, Covers.mul, Covers.recip, ?_⟩
  · norm_num [bands, reals, Covers, scale, exactInt]
  · norm_num [bands, reals, Covers, scale, exactInt]
  · norm_num [bands, reals, Covers, scale]
  intro A x h hp
  have hu : 0 < A.hi := by
    exact_mod_cast (mul_pos (h.pos hp) scale_real).trans_le h.2
  have hi := h.recip hp
  exact hi.mul (hi.root (Int.ediv_nonneg (mul_pos scale_pos scale_pos).le hu.le))

theorem inputs (i) : Same Covers (data i) (source i) :=
  ⟨(fit i).a, (fit i).c, (fit i).q⟩

def sideBand : Band := ⟨-32768, 32768⟩
def bottomBand : Band := ⟨-32768, -32768⟩
def topBand : Band := ⟨32768, 32768⟩

def safe (A C : Band) : Bool :=
  decide (∀ i, 0 < (radius A C (data i)).lo)

def pass (A : Band) : Bool :=
  safe A sideBand && safe A bottomBand && safe A topBand &&
    decide (0 < (DDG bands data A sideBand).lo) &&
    decide ((rows bands data A bottomBand).B.hi < 0) &&
    decide (0 < (rows bands data A topBand).B.lo)

def check : ℕ → Band → Bool
  | 0, A => pass A
  | n + 1, A => check n (lower A) && check n (upper A)

private theorem split {n : ℕ} {A : Band}
    (hl : check n (lower A) = true) (hu : check n (upper A) = true) :
    check (n + 1) A = true := by rw [check, hl, hu, Bool.and_true]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4096 in
theorem verified : check 3 sideBand = true := by
  apply split <;> apply split <;> apply split
  all_goals as_aux_lemma => decide +kernel

private theorem leaf {x : ℝ} {A : Band} {n : ℕ} (hx : Covers A x) (h : check n A = true) :
    ∃ C : Band, Covers C x ∧ pass C = true := by
  induction n generalizing A with
  | zero => exact ⟨A, hx, h⟩
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rcases le_total (x * scale) (((A.lo + A.hi) / 2 : ℤ) : ℝ) with l | u
    · exact ih (A := lower A) ⟨hx.1, l⟩ h.1
    · exact ih (A := upper A) ⟨u, hx.2⟩ h.2

noncomputable def narrow : Set ℝ := Icc (-δ) δ

variable {x y : ℝ}

private theorem covers (hx : x ∈ narrow) : Covers sideBand x := by
  norm_num [Covers, scale, sideBand]
  norm_num [narrow, δ] at hx
  constructor <;> linarith

theorem ddg (hx : x ∈ narrow) (hy : y ∈ narrow) :
    0 < DDG reals source x y := by
  obtain ⟨A, hA, ok⟩ := leaf (covers hx) verified
  simp only [pass, safe, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact (law.DDG inputs hA (covers hy) ok.1.1.1.1.1).pos ok.1.1.2

theorem edges (hx : x ∈ narrow) : B source x (-δ) < 0 ∧ 0 < B source x δ := by
  obtain ⟨A, hA, ok⟩ := leaf (covers hx) verified
  simp only [pass, safe, Bool.and_eq_true, decide_eq_true_eq] at ok
  have bot : Covers bottomBand (-δ) := by norm_num [Covers, bottomBand, scale, δ]
  have top : Covers topBand δ := by norm_num [Covers, topBand, scale, δ]
  rw [← angular_eq, ← angular_eq]
  exact ⟨(law.row inputs hA bot ok.1.1.1.1.2).B.negative ok.1.2,
    (law.row inputs hA top ok.1.1.1.2).B.pos ok.2⟩

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffBounds
