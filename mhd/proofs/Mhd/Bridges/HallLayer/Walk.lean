import Mhd.Generated.HallWalk
import Mhd.Hall.Layer.Chain

/-! The centered traversal orders all successful steps and checks each finished chain. -/

namespace Mhd.LayerCertificate.Walk

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallWalk.walk
open Mhd.HallLayer.Chain

variable {S E T U : Type} {R : S → ℕ → ℕ → S → Prop} {F : ℕ → S → Prop}
  {n start limit : Usize} {initial out : S}
  {fs : core.ops.function.Fn T (S × Usize × Usize) (core.result.Result S E)}
  {fg : core.ops.function.Fn U (Usize × S) (core.result.Result Unit E)}
  {step : T} {finish : U}

structure Complete (n : ℕ) (initial : S) (R : S → ℕ → ℕ → S → Prop) (F : ℕ → S → Prop)
    (start : ℕ) (out : S) : Prop where
  valid : Valid n start
  finish : F start out
  trace : ∃ state : ℕ → S, state 0 = initial ∧ state (count n) = out ∧
    ∀ i < count n, R (state i) i (center n start i) (state (i+1))

private theorem bind_success {α β : Type} {r : Result α} {f : α → Result β} {b : β} :
    (do let a ← r; f a) = ok b ↔ ∃ a, r = ok a ∧ f a = ok b := by
  cases r <;> simp

private theorem unroll {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (run : loop body x = ok y) :
    ∃ r, body x = ok r ∧ match r with
      | .done z => z = y
      | .cont w => loop body w = ok y := by
  rw [loop.eq_1] at run
  cases h : body x with
  | ok r =>
    refine ⟨r, rfl, ?_⟩
    cases r <;> simpa only [h, ok.injEq] using run
  | _ => simp [h] at run

private theorem added {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have hv := UScalar.add_equiv x y
  rw [h] at hv
  exact hv.2.1

private theorem doubled {i z : Usize} (h : 2#usize * i = ok z) : z.val = 2 * i.val := by
  have hv := UScalar.mul_equiv 2#usize i
  change UScalar.mul 2#usize i = ok z at h
  rw [h] at hv
  exact hv.2.1

private theorem suffix
    (step_ok : ∀ s i j t, fs.call step (s, i, j) = ok (.Ok t) → R s i.val j.val t)
    (finish_ok : ∀ a s, fg.call finish (a, s) = ok (.Ok ()) → F a.val s)
    (hl : limit.val = count n.val) (s : S) (i : Usize) (hi : i.val ≤ limit.val)
    (run : scan_loop fs fg n start limit s step finish i = ok (.Ok out)) :
    F start.val out ∧ ∃ state : ℕ → S, state i.val = s ∧ state limit.val = out ∧
      ∀ k, i.val ≤ k → k < limit.val →
        R (state k) k (center n.val start.val k) (state (k+1)) := by
  unfold scan_loop at run
  obtain ⟨r, body, rest⟩ := unroll run
  change scan_loop.body fs fg n start limit step finish s i = ok r at body
  unfold scan_loop.body at body
  by_cases lt : i < limit
  · rw [if_pos lt, bind_success] at body
    obtain ⟨a, ha, body⟩ := body
    rw [bind_success] at body
    obtain ⟨b, hb, body⟩ := body
    rw [bind_success] at body
    obtain ⟨c, hc, body⟩ := body
    have ilt : i.val < limit.val := lt
    have hn : n.val ≠ 0 := by unfold count at hl; split at hl <;> omega
    obtain ⟨j, hj, vj⟩ := spec_imp_exists (Usize.rem_spec c hn)
    have vc : j.val = center n.val start.val i.val := by
      rw [vj, added hc, added hb, doubled ha]
      rfl
    rw [hj, bind_tc_ok, bind_success] at body
    obtain ⟨resp, call, body⟩ := body
    cases resp with
    | Err e => cases body; cases rest
    | Ok t =>
      rw [bind_success] at body
      obtain ⟨u, hu, body⟩ := body
      cases body
      have vu : u.val = i.val + 1 := added hu
      obtain ⟨hf, state, first, last, steps⟩ :=
        suffix step_ok finish_ok hl t u (by omega) rest
      refine ⟨hf, fun k ↦ if k = i.val then s else state k, if_pos rfl,
        (if_neg (by omega : limit.val ≠ i.val)).trans last, ?_⟩
      intro k hk hkl
      dsimp only
      rw [if_neg (by omega : k + 1 ≠ i.val)]
      rcases hk.eq_or_lt with rfl | hk'
      · rw [if_pos rfl, ← vu, first, ← vc]
        exact step_ok _ _ _ _ call
      · rw [if_neg (by omega : k ≠ i.val)]
        exact steps k (by omega) hkl
  · rw [if_neg lt, bind_success] at body
    obtain ⟨resp, call, body⟩ := body
    have he : i.val = limit.val := le_antisymm hi (le_of_not_gt lt)
    cases resp with
    | Err e => cases body; cases rest
    | Ok u =>
      cases body
      change core.result.Result.Ok s = core.result.Result.Ok out (E := E) at rest
      cases rest
      exact ⟨finish_ok _ _ call, fun _ ↦ out, rfl, rfl, fun _ _ _ ↦ by omega⟩
termination_by limit.val - i.val
decreasing_by omega

variable {cs : core.marker.Copy S} {cf : core.marker.Copy T} {cg : core.marker.Copy U}
  {chains : WalkResult S}

private theorem scan_spec
    (step_ok : ∀ s i j t, fs.call step (s, i, j) = ok (.Ok t) → R s i.val j.val t)
    (finish_ok : ∀ a s, fg.call finish (a, s) = ok (.Ok ()) → F a.val s)
    (hs : Valid n.val start.val) (hl : limit.val = count n.val)
    (run : scan cs fs fg n start limit initial step finish = ok (.Ok out)) :
    Complete n.val initial R F start.val out := by
  obtain ⟨hf, state, first, last, steps⟩ :=
    suffix step_ok finish_ok hl initial 0#usize (Nat.zero_le _) run
  rw [hl] at last steps
  exact ⟨hs, hf, state, first, last, fun i ↦ steps i (Nat.zero_le _)⟩

/-- The callbacks need only justify a single successful call. The extracted walk
supplies the anchors, chain lengths, center indices and complete state traces. -/
theorem spec
    (run : walk cs fs cf fg cg n initial step finish = ok (.Ok chains))
    (step_ok : ∀ s i j t, fs.call step (s, i, j) = ok (.Ok t) → R s i.val j.val t)
    (finish_ok : ∀ a s, fg.call finish (a, s) = ok (.Ok ()) → F a.val s) :
    match chains with
    | .Even a b => n.val % 2 = 0 ∧ Complete n.val initial R F 0 a ∧ Complete n.val initial R F 1 b
    | .Odd a => n.val % 2 ≠ 0 ∧ Complete n.val initial R F 0 a := by
  simp only [walk, core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok,
    show (2#usize).val = 2 from rfl, beq_iff_eq] at run
  by_cases even : n.val % 2 = 0
  · obtain ⟨m, hm, vm⟩ := spec_imp_exists (Usize.div_spec n (y := 2#usize) (by decide))
    have hl : m.val = count n.val := by rw [count, if_pos even]; exact vm
    rw [if_pos even, hm, bind_tc_ok, bind_success] at run
    obtain ⟨r, first, run⟩ := run
    cases r with
    | Err _ => cases run
    | Ok a =>
      rw [bind_success] at run
      obtain ⟨r, second, run⟩ := run
      cases r with
      | Err _ => cases run
      | Ok b =>
        cases run
        exact ⟨even, scan_spec step_ok finish_ok (.inl rfl) hl first,
          scan_spec step_ok finish_ok (.inr ⟨even, rfl⟩) hl second⟩
  · rw [if_neg even, bind_success] at run
    obtain ⟨r, first, run⟩ := run
    cases r with
    | Err _ => cases run
    | Ok a =>
      cases run
      exact ⟨even, scan_spec step_ok finish_ok (.inl rfl) (by rw [count, if_neg even]) first⟩

end Mhd.LayerCertificate.Walk
