import Mhd.Bridges.HallLayer.Fine

/-! Rounding uncertainty for exact input bands is bounded independently of chain length. -/

namespace Mhd.LayerCertificate.Primitive.Fine

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallRounding.rounding
open Mhd.Generated.HallPrimitive
open Mhd.Generated.HallWalk.walk (WalkResult)
open Mhd.HallLayer

variable {p : Profile} {H : ℝ → ℝ} {a : Range}

private theorem narrow {l u d : U128} (pos : 0 < d.val) (bound : d.val ≤ 2^96)
    (ord : l.val ≤ u.val) (fit : u.val ≤ (2^64 - 1) * d.val)
    (run : Mhd.Generated.HallRefine.refine.refine l u d = ok (a.lower, a.upper))
    (small : l.val = u.val ∨ u.val * 2^32 < d.val) : a.upper.val ≤ a.lower.val + 1 := by
  obtain ⟨_, _, eq, h⟩ := refine_spec pos bound ord fit
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (eq.symm.trans run))
  rw [h.upper, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
  have lt : 2^32 * l.val < (a.lower.val + 1) * d.val :=
    (Nat.div_lt_iff_lt_mul pos).mp (by rw [← h.lower]; omega)
  rcases small with e | tiny
  · rw [e] at lt; omega
  · rw [Nat.succ_mul]; omega

private theorem exact_link (same : ∀ i < p.bins.val, p.lo i = p.hi i)
    {j : U32} (hj : j.val < p.n.val) {l u : U128} {d : U64}
    (h : raw p j = ok (l, u, d)) : l.val = u.val := by
  obtain ⟨w, hw, _, _, _, fits⟩ :=
    window_spec p.n p.bins p.periods p.phase j p.extent p.count p.repeats p.origin hj
  obtain ⟨x, hx, vx⟩ := integral_spec p.lower p.extent fits
  obtain ⟨y, hy, vy⟩ := integral_spec p.upper p.extent fits
  simp only [raw, integrals, hw, hx, hy, bind_tc_ok] at h
  cases h
  have hn : 0 < p.n.val := by have := p.extent; omega
  rw [vx, vy, p.lowSize, p.highSize,
    Reciprocal.primitive_sub_eq_sum p.count hn, Reciprocal.primitive_sub_eq_sum p.count hn]
  exact Finset.sum_congr rfl fun _ _ ↦ same _ (Nat.mod_lt _ p.count)

private theorem narrow_step {s t : State} {buf : ℕ → U64} {site : ℕ}
    (same : ∀ i < p.bins.val, p.lo i = p.hi i) (mat : Material p H)
    (hs : site < p.n.val) (h : step p buf s site t) :
    Rounding.high t - Rounding.low t ≤ Rounding.high s - Rounding.low s + 2 := by
  obtain ⟨j, hj, a, b, ⟨x, l, u, d, hw, hc, ha⟩, ⟨m, n, k, hr, hb⟩, run⟩ := h
  have r := (ratioWord_spec hw hc).2
  have live := narrow r.den_pos r.bound r.ordered r.fits ha
    (r.sharp.imp_right And.right)
  have hv : j.val < p.n.val := hj.symm ▸ hs
  have exactRef := exact_link same hv hr
  obtain ⟨_, _, _, eq, pos, _, ord, fit, _⟩ := integrals_spec p mat.band j hv
  rw [hr] at eq
  cases eq
  have vd := U64.cast_U128_val_eq k
  have bd : k.val < 2^64 := k.hmax
  have ref := narrow (by rw [vd]; exact pos) (by rw [vd]; omega)
    ord (by rw [vd]; exact fit) hb (.inl exactRef)
  obtain ⟨el, eu, _, _⟩ := Rounding.step_of_push run
  omega

/-- For singleton input bands, each link adds at most two fine ticks of
width. Even after projecting to whole units, every prefix spans at most
three units on any supported grid. This bounds width, not material drift. -/
theorem width {buf : ℕ → U64} {limit start : ℕ} {chains : WalkResult State} {s : State}
    (scan : Scan p buf limit chains) (sel : Reported chains start s)
    (mat : Material p H) (same : ∀ i < p.bins.val, p.lo i = p.hi i) :
    ∃ state : ℕ → State, state 0 = Rounding.initial ∧ state (Chain.count p.n.val) = s ∧
      (∀ i < Chain.count p.n.val, step p buf (state i)
        (Chain.center p.n.val start i) (state (i+1))) ∧
      ∀ j ≤ Chain.count p.n.val,
        Rounding.high (state j) - Rounding.low (state j) ≤ 2 * (j : ℤ) ∧
        (report (state j)).upper.val - (report (state j)).lower.val ≤ 3 := by
  obtain ⟨_, _, state, first, last, steps⟩ := Walked.complete scan sel
  refine ⟨state, first, last, steps, ?_⟩
  intro j hj
  induction j with
  | zero => rw [first]; norm_num [report, Rounding.high, Rounding.low, Rounding.initial]
  | succ j ih =>
    have prev := (ih (by omega)).1
    have next := narrow_step same mat (Chain.link p.extent start j).isLt (steps j hj)
    obtain ⟨_, _, _, _, _, _, run⟩ := steps j hj
    obtain ⟨_, l, _, u⟩ := (Rounding.step_of_push run).rounded
    have hn : p.n.val < 2^32 := p.n.hmax
    dsimp only [report]
    unfold Chain.count at hj
    split at hj <;> omega

end Mhd.LayerCertificate.Primitive.Fine
