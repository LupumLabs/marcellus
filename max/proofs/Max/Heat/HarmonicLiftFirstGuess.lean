import Max.Heat.HarmonicLiftExtraction
import Max.Heat.RollingNormalization

/-!
# The residual one digit past a checkpoint

An optimum for a nested residual need not start by checking the smallest
or the largest block. Exactly one digit past a checkpoint there is a
simpler decision. Charge the digit already guessed and test a positive
schedule at the previous checkpoint. Its first width always covers that
digit. No sibling symmetry or optimal-policy transport is required.
-/

namespace Max.HarmonicLiftExtraction

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRolling
open Block

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k e d : ℕ} {M R S : Block n}
  {w : Word → ℕ}

/-- Complete a partially guessed width. The mixed state is still
charged at R, while only the remaining d guesses are paid for. -/
theorem resume (sel : Selects ask n) (mr : M.p <+: R.p) (rs : R.p <+: S.p)
    (state : Checkpoint M.p R.p M.h R.h 3 w) (inside : ∀ x, 2 < w x → x ∈ S.leaves)
    (le : d ≤ S.h) (room : 2*M.h ≤ e*(e-1)) (outer : M.h+1 ≤ k)
    (inner : R.h+e ≤ k) (suffix : Fits R.h (S.h-d) k) :
    Wins ask (k+1+d) 0 w := by
  have sr := height rs
  have rm := height mr
  apply guess (t := 2) sel S.size le state.cap inside
  intro p hp v subw guessed
  let T : Block n := ⟨p, S.h-d, by have := S.size; omega⟩
  have rt : T.h ≤ R.h := by change S.h-d ≤ _; omega
  have old (x) (hx : 1 < v x) : x ∈ R.leaves := state.heavy x (hx.trans_le (subw x))
  have live (x) (hx : 0 < v x) : x ∈ M.leaves := state.live x (hx.trans_le (subw x))
  have fallback (z : Word → ℕ) (subv : z ≤ v) (cap : ∀ x, z x ≤ 2) : Wins ask k 0 z :=
    (mixed_budget sel M.size R.size rm room
      ⟨cap, fun x hx => live x (hx.trans_le (subv x)),
        fun x hx => old x (hx.trans_le (subv x))⟩).pad (by omega)
  by_cases nested : R.p <+: T.p
  case neg =>
    apply (fallback v le_rfl _).pad (Nat.le_succ k)
    intro x
    by_contra! high
    have new : x ∈ T.leaves := guessed x high
    exact nested (List.prefix_of_prefix_length_le (pre (old x (by omega))) (pre new)
      (by have := R.size; have := T.size; omega))
  obtain ⟨q, test⟩ := sel T.p (by have := T.size; omega)
  have region (x) (hx : 0 < v x) : ask q x ↔ x ∈ T.leaves :=
    (test x (len (live x hx))).trans (prefix_iff ((len (live x hx)).trans T.size.symm))
  apply step q
  intro b
  have subb : update ask v q b ≤ v := update_le _ _
  by_cases yes : b
  · apply wins sel suffix R.size T.size rt
    refine ⟨fun x => ((subb.trans subw) x).trans (state.cap x), ?_, ?_⟩
    · intro x hx
      by_cases hit : ask q x
      · exact sub nested ((region x (hx.trans_le (subb x))).mp hit)
      simp [update, hit, yes] at hx
      exact old x (by omega)
    intro x hx
    by_cases hit : ask q x
    · exact (region x (lt_trans Nat.zero_lt_one (hx.trans_le (subb x)))).mp hit
    simp [update, hit, yes] at hx
    exact guessed x (by omega)
  apply fallback _ subb
  intro x
  by_cases high : 2 < v x
  · have hit := (region x (by omega)).mpr (guessed x high)
    have := (subw x).trans (state.cap x)
    simp [update, hit, yes]
    omega
  exact (subb x).trans (le_of_not_gt high)

/-- Every positive first width can absorb one digit already guessed. -/
theorem one_guess (sel : Selects ask n) (mr : M.p <+: R.p) (rs : R.p <+: S.p)
    (one : S.h+1 = R.h) (state : Checkpoint M.p R.p M.h R.h 3 w)
    (inside : ∀ x, 2 < w x → x ∈ S.leaves) (fit : Fits M.h R.h (k+1)) :
    Wins ask k 0 w := by
  generalize hm : M.h = m, hr : R.h = r, hk : k+1 = j at fit
  cases fit with
  | stop | last => omega
  | @step m r j c e pos size room outer inner next =>
    subst m r j
    rw [show R.h-c = S.h-(c-1) by omega] at next
    exact (resume sel mr rs state inside (by omega) room (by omega) (by omega) next).pad (by omega)

/-- For an arbitrary positive number of guesses, the same schedule
test gives two bounds. They coincide after exactly one guess. -/
theorem bounds (model : Represented ask n) (sel : Selects ask n)
    (mr : M.p <+: R.p) (rs : R.p <+: S.p) (lt : S.h < R.h)
    (state : Checkpoint M.p R.p M.h R.h 3 w) (inside : ∀ x, 2 < w x → x ∈ S.leaves)
    (live : M.Holds 0 w) (heavy : R.Holds 1 w) (fresh : S.Holds 2 w) :
    (Wins ask k 0 w → M.h+2 ≤ k ∧ Fits M.h R.h (k+(R.h-S.h))) ∧
    (Fits M.h R.h (k+1) → Wins ask k 0 w) := by
  constructor
  · intro win
    have rm := height mr
    have cost := fresh_cost model (mr.trans rs) (by omega) live fresh win
    exact ⟨cost, (extract model k mr rs live heavy fresh win).normalize rm (by omega)⟩
  obtain ⟨L, _, rl, _, ls, lh, _⟩ := fork rs lt
  exact one_guess sel mr rl lh state (fun x hx => sub ls (inside x hx))

/-- When a positive schedule fits at outer height plus three, every
proper fresh subblock costs exactly outer height plus two. -/
theorem floor_iff (model : Represented ask n) (sel : Selects ask n)
    (mr : M.p <+: R.p) (rs : R.p <+: S.p) (lt : S.h < R.h)
    (state : Checkpoint M.p R.p M.h R.h 3 w) (inside : ∀ x, 2 < w x → x ∈ S.leaves)
    (live : M.Holds 0 w) (heavy : R.Holds 1 w) (fresh : S.Holds 2 w)
    (cheap : Fits M.h R.h (M.h+3)) : Wins ask k 0 w ↔ M.h+2 ≤ k := by
  have test := bounds (k := M.h+2) model sel mr rs lt state inside live heavy fresh
  have rm := height mr
  exact ⟨fresh_cost model (mr.trans rs) (by omega) live fresh, (test.2 cheap).pad⟩

/-- Exact unrestricted criterion for S(m,r,r-1), including the case of
a single fresh word. All blocks may be embedded at arbitrary prefixes. -/
theorem one_guess_iff (model : Represented ask n) (sel : Selects ask n)
    (mr : M.p <+: R.p) (rs : R.p <+: S.p) (one : S.h+1 = R.h)
    (state : Checkpoint M.p R.p M.h R.h 3 w) (inside : ∀ x, 2 < w x → x ∈ S.leaves)
    (live : M.Holds 0 w) (heavy : R.Holds 1 w) (fresh : S.Holds 2 w) :
    Wins ask k 0 w ↔ Fits M.h R.h (k+1) := by
  have test := bounds (k := k) model sel mr rs (by omega) state inside live heavy fresh
  rw [show R.h-S.h = 1 by omega] at test
  exact ⟨fun win => (test.1 win).2, test.2⟩

/-- At a checkpoint, a strategy beginning with *any specified* immediate
child wins exactly when its rejection wins. This is also exactly the
positive schedule test. On acceptance, truthful outsiders can disappear,
so only the upper witnesses are used for that branch. -/
theorem child_test {T : Block n} {q : Q}
    (model : Represented ask n) (sel : Selects ask n) (mr : M.p <+: R.p)
    (rt : R.p <+: T.p) (one : T.h+1 = R.h)
    (state : Checkpoint M.p R.p M.h R.h 3 w) (live : M.Holds 0 w) (fresh : R.Holds 2 w)
    (test : ∀ x : Word, x.length = n → (ask q x ↔ x ∈ T.leaves)) :
    (Wins ask k 0 (update ask w q False) ↔ Fits M.h R.h (k+1)) ∧
    ((∀ b, Wins ask k 0 (update ask w q b)) ↔ Fits M.h R.h (k+1)) := by
  obtain ⟨L, S, _, rs, lt, lh, sh, dis, cover⟩ := fork rt (by omega)
  have eq : L.p = T.p := lt.eq_of_length (by have := L.size; have := T.size; omega)
  have size : L.h = T.h := by omega
  have id : L = T := by cases L; cases T; congr
  subst L
  have bound (b : Prop) : Checkpoint M.p R.p M.h R.h 3 (update ask w q b) :=
    ⟨fun x => (update_le q b x).trans (state.cap x),
      fun x hx => state.live x (hx.trans_le (update_le q b x)),
      fun x hx => state.heavy x (hx.trans_le (update_le q b x))⟩
  have agree (b : Prop) (x) (hx : 2 < update ask w q b x) : ask q x = b := by
    have := state.cap x
    by_contra ne
    rw [update, if_neg ne] at hx
    omega
  have miss (x) (hx : 2 < update ask w q False x) : x ∈ S.leaves := by
    have inside : x ∈ R.leaves := (bound False).heavy x (by omega)
    exact (cover inside).resolve_left fun h =>
      (agree False x hx).mp ((test x (len inside)).mpr h)
  have keep (x) (hx : x ∈ S.leaves) : ask q x = False :=
    eq_false fun yes => Set.disjoint_left.mp dis ((test x (len hx)).mp yes) hx
  have onS : S.Holds 2 w := fun x hx => fresh x (sub rs hx)
  have support : M.Holds 0 (update ask w q False) := by
    intro x hx
    by_cases yes : ask q x
    · exact (fresh.pay q False).lower x (sub rt ((test x (len hx)).mp yes))
    simpa [update, yes] using live x hx
  have no := one_guess_iff (k := k) model sel mr rs sh (bound False) miss support
    (fresh.pay q False) (onS.keep keep)
  refine ⟨no, fun both => no.mp (both False), fun fit b => ?_⟩
  by_cases yes : b
  · apply one_guess sel mr rt one (bound b) _ fit
    intro x hx
    have inside : x ∈ R.leaves := (bound b).heavy x (by omega)
    exact (test x (len inside)).mp ((agree b x hx).mpr yes)
  rw [eq_false yes]
  exact no.mpr fit

end Max.HarmonicLiftExtraction
