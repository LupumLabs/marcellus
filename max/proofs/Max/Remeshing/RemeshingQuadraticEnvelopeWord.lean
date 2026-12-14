import Max.Remeshing.RemeshingProjectionNested

/-! # Word bounds from finite payoff envelopes

Each edge bounds every pulled-back target piece by some source piece at the
current state. The choice may depend on both the state and the multiplier.
-/

namespace Max.RemeshingQuadraticEnvelope

open RemeshingProjectionNested (Accepts)

set_option autoImplicit false

variable {X L N P : Type*}

/-- Apply letters in visit order. -/
def run (step : L → X → X) : List L → X → X
  | [], x => x
  | l :: w, x => run step w (step l x)

/-- A terminal payoff can be bounded by tracing a dominating piece back through a path. -/
theorem payoff_le_piece (step : L → X → X) (piece : N → P → X → ℝ → ℝ)
    (payoff : X → ℝ → ℝ) {edge : N → L → N → Prop} {accept : N → Prop}
    (jump : ∀ n l m, edge n l m → ∀ i x lam, ∃ j, piece m i (step l x) lam ≤ piece n j x lam)
    (terminal : ∀ n, accept n → ∀ x lam, ∃ i, payoff x lam ≤ piece n i x lam)
    {n : N} {w : List L} (hw : Accepts edge accept n w) (x : X) (lam : ℝ) :
    ∃ i, payoff (run step w x) lam ≤ piece n i x lam := by
  induction w generalizing n x with
  | nil => exact terminal n hw x lam
  | cons l w ih =>
    obtain ⟨m, he, ht⟩ := hw
    obtain ⟨i, hi⟩ := ih ht (step l x)
    obtain ⟨j, hj⟩ := jump n l m he i x lam
    exact ⟨j, hi.trans hj⟩

/-- An anchor cap bounds the signed read change of every accepted word. The loss
is the full energy drop in the units of `energy`. -/
theorem read_sq_le_of_accepted (step : L → X → X) (piece : N → P → X → ℝ → ℝ)
    (energy read : X → ℝ) {c : ℝ} {edge : N → L → N → Prop} {accept : N → Prop}
    {start : N} (jump : ∀ n l m, edge n l m →
      ∀ i x lam, ∃ j, piece m i (step l x) lam ≤ piece n j x lam)
    (cap : ∀ i x lam, piece start i x lam ≤ energy x + 2 * lam * read x + c * lam ^ 2)
    (terminal : ∀ n, accept n → ∀ x lam, ∃ i, energy x + 2 * lam * read x ≤ piece n i x lam)
    {w : List L} (hw : Accepts edge accept start w) (x : X) :
    (read (run step w x) - read x) ^ 2 ≤ c * (energy x - energy (run step w x)) := by
  have bound (lam : ℝ) :
      0 ≤ c * (lam * lam) + (2 * (read x - read (run step w x))) * lam +
        (energy x - energy (run step w x)) := by
    obtain ⟨i, hi⟩ := payoff_le_piece step piece (fun x lam => energy x + 2 * lam * read x)
      jump terminal hw x lam
    linarith only [hi.trans (cap i x lam)]
  have nonpos := discrim_le_zero bound
  unfold discrim at nonpos
  linarith only [nonpos]

private theorem allWords (w : List L) :
    Accepts (fun (_ : Unit) (_ : L) (_ : Unit) => True) (fun _ => True) () w := by
  induction w with
  | nil => trivial
  | cons _ _ ih => exact ⟨(), trivial, ih⟩

/-- A single accepting node with every letter enabled covers every word. -/
theorem read_sq_le_of_word (step : L → X → X) (q : P → X → ℝ → ℝ)
    (energy read : X → ℝ) {c : ℝ} (jump : ∀ l i x lam, ∃ j, q i (step l x) lam ≤ q j x lam)
    (cap : ∀ i x lam, q i x lam ≤ energy x + 2 * lam * read x + c * lam ^ 2)
    (terminal : ∀ x lam, ∃ i, energy x + 2 * lam * read x ≤ q i x lam) (w : List L) (x : X) :
    (read (run step w x) - read x) ^ 2 ≤ c * (energy x - energy (run step w x)) :=
  read_sq_le_of_accepted step (fun (_ : Unit) => q) energy read
    (fun _ l _ _ => jump l) cap (fun _ _ => terminal) (allWords w) x

end Max.RemeshingQuadraticEnvelope
