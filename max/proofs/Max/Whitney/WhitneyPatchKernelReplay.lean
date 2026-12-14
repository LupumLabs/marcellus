import Max.Whitney.WhitneyPatchWordReplay

/-! Execute the captured fixed-width Whitney vertex, edge curl and quadrature operators.
Every successful composite result carries its native word and exact rational interpretation. -/

namespace Max.WhitneyPatchKernelReplay

open Aeneas Aeneas.Std Result Matrix
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)
open MaxEllipsoidCurlSource.patch_curl.geometry.kernel
open EllipsoidCurlWordReplay (Valid value)
open EllipsoidCurlVerifiedChecks (Exact)

set_option autoImplicit false

private abbrev V := Aeneas.Std.Array Rational 3#usize
private abbrev Four (α : Type) := Aeneas.Std.Array α 4#usize
private abbrev Edge := Aeneas.Std.Array Usize 2#usize
private abbrev Run {α : Type} (op : Result α) := {r // r = op}

private theorem addStep (x y : Rational) : x.add y = (Exact.addRun x y).val := (Exact.addRun x y).property.symm
private theorem subStep (x y : Rational) : x.sub y = (Exact.subRun x y).val := (Exact.subRun x y).property.symm
private theorem mulStep (x y : Rational) : x.mul y = (Exact.mulRun x y).val := (Exact.mulRun x y).property.symm

-- The projections replace only checked arithmetic by its already-proved, kernel-reducible execution.
local macro "replay " t:tactic : tactic => `(tactic| (refine' ⟨_, Eq.symm ?_⟩; swap; $t; rfl))

private def whitneyRun (a b c d : Rational) : Run (whitney_component a b c d) := by
  replay simp only [whitney_component, mulStep, subStep]

private theorem whitneyStep (a b c d : Rational) : whitney_component a b c d = (whitneyRun a b c d).val :=
  (whitneyRun a b c d).property.symm

private def curlRun (a b c d : Rational) : Run (curl_component a b c d) := by
  replay simp only [curl_component, mulStep, subStep, Rational.from_word, Rational.reduce,
    EllipsoidCurlVerifiedChecks.gcd_replay, MaxEllipsoidCurlSource.ellipsoid_curl.kernel.reduce_words,
    EllipsoidCurlVerifiedChecks.div_replay]

private theorem curlStep (a b c d : Rational) : curl_component a b c d = (curlRun a b c d).val :=
  (curlRun a b c d).property.symm

private def vertexRun (a b : Rational) (u v t : V) : Run (sample_vertex a b u v t) := by
  replay simp only [sample_vertex, whitneyStep, addStep]

private theorem vertexStep (a b : Rational) (u v t : V) : sample_vertex a b u v t = (vertexRun a b u v t).val :=
  (vertexRun a b u v t).property.symm

private def samplesRun (edge : Edge) (g : Four V) (b : Four (Four Rational)) : Run (edge_samples edge g b) := by
  replay simp only [edge_samples, vertexStep]

private def edgeRun (edge : Edge) (g : Four V) : Run (edge_curl edge g) := by
  replay simp only [edge_curl, curlStep]

private def dotRun (u v : V) : Run (dot u v) := by replay simp only [dot, addStep, mulStep]

private theorem dotStep (u v : V) : dot u v = (dotRun u v).val := (dotRun u v).property.symm

private def integralRun (l r : EdgeSamples) (m : Rational) : Run (integrated_dot l r m) := by
  replay simp only [integrated_dot, dotStep, addStep, mulStep]

/-- Check the returned word itself against the requested geometric quantity. -/
private def verifyWord (q : ℚ) (w : Rational) : Option (Exact q) :=
  if h : 0 < w.denominator.val ∧ value w = q then some ⟨w, h.1, h.2⟩ else none

private theorem verifyWord_success {q : ℚ} {w : Rational} {v : Exact q}
    (h : verifyWord q w = some v) : w = v.word := by
  unfold verifyWord at h
  split at h
  · exact congrArg Exact.word (Option.some.inj h)
  · cases h

/-- Evaluate the scalar operator with its directed endpoint order. -/
def sample {la lb ga gb : ℚ} (a : Exact la) (b : Exact lb) (u : Exact ga) (v : Exact gb) :
    Option (Exact (la * gb - lb * ga)) :=
  match h : (whitneyRun a.word b.word u.word v.word).val with
  | .ok (some w) =>
    let run := (whitneyRun a.word b.word u.word v.word).property.symm.trans h
    let spec := WhitneyPatchWordReplay.whitney_component_sound run
    some ⟨w, spec.1, by simpa only [a.exact, b.exact, u.exact, v.exact] using spec.2⟩
  | _ => none

theorem sample_success {la lb ga gb : ℚ} {a : Exact la} {b : Exact lb} {u : Exact ga} {v : Exact gb}
    {out : Exact (la * gb - lb * ga)} (h : sample a b u v = some out) :
    whitney_component a.word b.word u.word v.word = .ok (some out.word) := by
  unfold sample at h
  split at h
  · rename_i w run
    cases Option.some.inj h
    exact (whitneyRun _ _ _ _).property.symm.trans run
  · cases h

private def pack3 {α : Type} (f : Fin 3 → Option α) : Option (Aeneas.Std.Array α 3#usize) := do
  return Aeneas.Std.Array.make 3#usize [← f 0, ← f 1, ← f 2]

private def pack4 {α : Type} (f : Fin 4 → Option α) : Option (Four α) := do
  return Aeneas.Std.Array.make 4#usize [← f 0, ← f 1, ← f 2, ← f 3]

private def at3 {α : Type} (v : Aeneas.Std.Array α 3#usize) (k : Fin 3) : α :=
  v.val.get ⟨k.val, by rw [v.property]; exact k.isLt⟩

private def at4 {α : Type} (v : Four α) (j : Fin 4) : α :=
  v.val.get ⟨j.val, by rw [v.property]; exact j.isLt⟩

private def index (i : Fin 4) := Usize.ofNat i.val (by have := i.isLt; scalar_tac)
private def edge (a b : Fin 4) : Edge := Aeneas.Std.Array.make 2#usize [index a, index b]
private def words {g : Fin 4 → Fin 3 → ℚ} (f : ∀ i k, Option (Exact (g i k))) : Option (Four V) :=
  pack4 fun i => pack3 fun k => (f i k).map Exact.word

/-- Run the native tail/head selection and all three signed curl components. -/
def capturedCurl (q : ℚ) (a b : Fin 4) (g : Four V) (k : Fin 3) : Option (Exact q) :=
  match (edgeRun (edge a b) g).val with
  | .ok (some w) => verifyWord q (at3 w k)
  | _ => none

theorem capturedCurl_success {q : ℚ} {a b : Fin 4} {g : Four V} {k : Fin 3} {v : Exact q}
    (h : capturedCurl q a b g k = some v) :
    ∃ w, edge_curl (edge a b) g = .ok (some w) ∧ at3 w k = v.word := by
  unfold capturedCurl at h
  split at h
  · rename_i w run
    exact ⟨w, (edgeRun _ _).property.symm.trans run, verifyWord_success h⟩
  · cases h

def edgeCurl {g : Fin 4 → Fin 3 → ℚ} (gr : ∀ i k, Option (Exact (g i k)))
    (a b : Fin 4) (k : Fin 3) : Option (Exact (2 * crossProduct (g a) (g b) k)) := do
  capturedCurl _ a b (← words gr) k

theorem edgeCurl_success {g : Fin 4 → Fin 3 → ℚ} {gr : ∀ i k, Option (Exact (g i k))}
    {a b : Fin 4} {k : Fin 3} {out : Exact (2 * crossProduct (g a) (g b) k)}
    (h : edgeCurl gr a b k = some out) :
    ∃ gs w, words gr = some gs ∧ edge_curl (edge a b) gs = .ok (some w) ∧ at3 w k = out.word := by
  cases hw : words gr with
  | none => simp [edgeCurl, hw] at h
  | some gs =>
    obtain ⟨w, run, value⟩ := capturedCurl_success (by simpa [edgeCurl, hw] using h)
    exact ⟨gs, w, rfl, run, value⟩

private def Represents (v : Fin 4 → Fin 3 → ℚ) (s : EdgeSamples) : Prop :=
  (∀ i k, Valid (at3 (at4 s.vertices i) k) ∧ value (at3 (at4 s.vertices i) k) = v i k) ∧
    ∀ k, Valid (at3 s.sum k) ∧ value (at3 s.sum k) = (∑ i, v i) k

private instance (v : Fin 4 → Fin 3 → ℚ) (s : EdgeSamples) : Decidable (Represents v s) := by
  unfold Represents Valid
  infer_instance

/-- The actual four native vertex vectors and their accumulated native sum. -/
structure Samples (v : Fin 4 → Fin 3 → ℚ) where
  raw : EdgeSamples
  exact : Represents v raw

private def verifySamples (v : Fin 4 → Fin 3 → ℚ) (s : EdgeSamples) : Option (Samples v) :=
  if h : Represents v s then some ⟨s,h⟩ else none

def capturedSamples (v : Fin 4 → Fin 3 → ℚ) (a b : Fin 4) (g : Four V) (bary : Four (Four Rational)) :
    Option (Samples v) :=
  match (samplesRun (edge a b) g bary).val with
  | .ok (some s) => verifySamples v s
  | _ => none

theorem capturedSamples_success {v : Fin 4 → Fin 3 → ℚ} {a b : Fin 4} {g : Four V} {bary : Four (Four Rational)}
    {out : Samples v} (h : capturedSamples v a b g bary = some out) :
    edge_samples (edge a b) g bary = .ok (some out.raw) := by
  unfold capturedSamples at h
  split at h
  · rename_i s run
    unfold verifySamples at h
    split at h
    · cases Option.some.inj h
      exact (samplesRun _ _ _).property.symm.trans run
    · cases h
  · cases h

def edgeSamples {g : Fin 4 → Fin 3 → ℚ} {b : Fin 4 → Fin 4 → ℚ}
    (gr : ∀ i k, Option (Exact (g i k))) (ba : ∀ j i, Option (Exact (b j i))) (tail head : Fin 4) :
    Option (Samples (fun j k => b j tail * g head k - b j head * g tail k)) := do
  let bary ← pack4 fun j => pack4 fun i => (ba j i).map Exact.word
  capturedSamples _ tail head (← words gr) bary

theorem edgeSamples_success {g : Fin 4 → Fin 3 → ℚ} {b : Fin 4 → Fin 4 → ℚ}
    {gr : ∀ i k, Option (Exact (g i k))} {ba : ∀ j i, Option (Exact (b j i))} {a c : Fin 4}
    {out : Samples (fun j k => b j a * g c k - b j c * g a k)} (h : edgeSamples gr ba a c = some out) :
    ∃ gs ls, words gr = some gs ∧
      (pack4 fun j => pack4 fun i => (ba j i).map Exact.word) = some ls ∧
      edge_samples (edge a c) gs ls = .ok (some out.raw) := by
  cases hl : pack4 (fun j => pack4 fun i => (ba j i).map Exact.word) with
  | none => simp [edgeSamples, hl] at h
  | some ls =>
    cases hg : words gr with
    | none => simp [edgeSamples, hl, hg] at h
    | some gs =>
      exact ⟨gs, ls, rfl, rfl, capturedSamples_success (by simpa [edgeSamples, hl, hg] using h)⟩

/-- Integrate the returned words using the captured order of the five dot products. -/
def pieceDot {l r : Fin 4 → Fin 3 → ℚ} {m : ℚ} (left : Samples l) (right : Samples r) (measure : Exact m) :
    Option (Exact (m * ((∑ i, l i) ⬝ᵥ (∑ i, r i) + ∑ i, l i ⬝ᵥ r i))) :=
  match (integralRun left.raw right.raw measure.word).val with
  | .ok (some w) => verifyWord _ w
  | _ => none

theorem pieceDot_success {l r : Fin 4 → Fin 3 → ℚ} {m : ℚ} {left : Samples l} {right : Samples r}
    {measure : Exact m} {out : Exact (m * ((∑ i, l i) ⬝ᵥ (∑ i, r i) + ∑ i, l i ⬝ᵥ r i))}
    (h : pieceDot left right measure = some out) : integrated_dot left.raw right.raw measure.word = .ok (some out.word) := by
  unfold pieceDot at h
  split at h
  · rename_i w run
    rw [← verifyWord_success h]
    exact (integralRun _ _ _).property.symm.trans run
  · cases h

private def collected {v : Fin 4 → Fin 3 → ℚ} (f : ∀ i k, Option (Exact (v i k))) : Option (Samples v) := do
  let totals ← pack3 fun k => (Exact.sum (fun i => f i k)).map Exact.word
  verifySamples v ⟨← words f, totals⟩

def integratedDot {l r : Fin 4 → Fin 3 → ℚ} {m : ℚ}
    (left : ∀ i k, Option (Exact (l i k))) (right : ∀ i k, Option (Exact (r i k))) (measure : Exact m) :
    Option (Exact (m * ((∑ i, l i) ⬝ᵥ (∑ i, r i) + ∑ i, l i ⬝ᵥ r i))) := do
  pieceDot (← collected left) (← collected right) measure

/-- info: 'Max.WhitneyPatchKernelReplay.sample_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_success

/-- info: 'Max.WhitneyPatchKernelReplay.edgeSamples_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeSamples_success

/-- info: 'Max.WhitneyPatchKernelReplay.edgeCurl_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeCurl_success

/-- info: 'Max.WhitneyPatchKernelReplay.pieceDot_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceDot_success

end Max.WhitneyPatchKernelReplay
