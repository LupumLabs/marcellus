import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinChoice

/-! # One pair of original zeros independent of the selected column

The rising and falling halves need not meet at a common parameter
across the columns. Their two outer zeros agree because the time
functions are positive multiples of the same negative field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRows

open TwinJet TwinLayout TwinModel Filter Topology Set TwinHill TwinBox TwinWindow TwinChoice

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {r ε δ τ a b z u : ℝ} {g h : Fin m} {i j : Fin k}

theorem near_right (n : Near g u) : u < 2 := by linarith [n.2,nonpos g]

theorem far (n : Near g u) (j : Fin k) : 0 < label j-u :=
  sub_pos.mpr ((near_right n).trans (right j))

theorem safe (w : Ready m k τ r ε δ) (g : Fin m) (j : Fin k) (hu : u ∈ Icc (-r) r) :
    Safe g j (δ,ε,u) := w.ok g j δ ε u w.d w.e hu

theorem same (w : Ready m k τ r ε δ) (hu : u ∈ Icc (-r) r)
    (e : graph g i δ ε u = 0) (j : Fin k) : graph g j δ ε u = 0 := by
  have a := far (safe w g i hu).near i
  change -((label i-atRow g (δ,ε,u))^2/2) * start k g (δ,ε,u) = 0 at e
  have eq := (mul_eq_zero.mp e).resolve_left
    (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ a.ne') (by norm_num)))
  rw [graph,slice,turn,eq,mul_zero]

theorem move_pair (w : Ready m k τ r ε δ)
    (q : Pair (graph g i δ ε) r a b) (j : Fin k) : Pair (graph g j δ ε) r a b :=
  ⟨q.left,q.right,q.low,q.high,same w q.left q.first j,same w q.right q.last j⟩

theorem high (w : Ready m k τ r ε δ) (p : Peak (graph g j δ ε) r z) :
    0 < graph g j δ ε z ∧ graph g j δ ε z < 1/2 ∧ graph g j δ ε z < τ :=
  ⟨(w.signs g j).pos.trans_le (p.top (middle w.wide)),(safe w g j p.mem).early,
    w.small g j z p.mem⟩

theorem ordered_time (w : Ready m k τ r ε δ)
    (p : Peak (graph g j δ ε) r z) (q : Peak (graph h j δ ε) r u)
    (lt : level g j ε < level h j ε) :
    graph g j δ ε z < graph h j δ ε u :=
  (w.order g h j lt z p.mem).trans_le (q.top (middle w.wide))

theorem time_injective (w : Ready m k τ r ε δ)
    (p : Peak (graph g j δ ε) r z) (q : Peak (graph h j δ ε) r u)
    (eq : graph g j δ ε z = graph h j δ ε u) : g = h := by
  rcases lt_trichotomy (level g j ε) (level h j ε) with lt|same|gt
  · exact ((ordered_time w p q lt).ne eq).elim
  · exact levels j w.lift same
  exact ((ordered_time w q p gt).ne eq.symm).elim

structure Row (g : Fin m) (r ε δ a b : ℝ) (z : Fin k → ℝ) : Prop where
  zeros : ∀ j : Fin k, Pair (graph g j δ ε) r a b
  turns : ∀ j : Fin k, Peak (graph g j δ ε) r (z j)

theorem rows [NeZero k] (w : Ready m k τ r ε δ) :
    ∃ (a b : Fin m → ℝ) (z : Fin m → Fin k → ℝ), ∀ g, Row g r ε δ (a g) (b g) (z g) := by
  have d := chart w.ok w.d w.e
  choose a b h using fun g : Fin m => pair w.wide (d g 0) (w.signs g 0)
  choose z p using fun (g : Fin m) (j : Fin k) => peak w.wide (d g j) (w.signs g j)
  exact ⟨a,b,z,fun g => ⟨move_pair w (h g),p g⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRows
