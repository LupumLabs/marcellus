import Max.Hypotheses.PolyMax.Scratch.SignSpread.TracePhysical
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldArrival

/-! # The local trace signature at physical reversal time

For a reached fold the real count near its position drops from two to
zero, with one point at the critical time. The same theorem with the
opposite orientation gives a birth. These are local fiber counts, so
neither of the two points is presumed to come from time zero.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceReversal

open Electrostatics Challenge Folds Set Filter Topology Prepared Transport

set_option autoImplicit false
noncomputable section


open FoldHeight FoldDetRate TraceSignature TracePhysical

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v y : Space} {t : unitInterval} {d : ℝ}

def physical (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (s : unitInterval)
    (R : ℝ) (x : Space) := {z | z ∈ Metric.ball x R ∧ Equilibrium p (move q i s) z}

theorem at_time (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (s : unitInterval)
    (R : ℝ) (x : Space) : physical p q i s R x = sheet p q i (time q i s) R x := by
  ext z
  simp only [physical,sheet,mem_setOf_eq,PhysicalSheet.unique,Prepared.path]

def Local (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space)
    (t : unitInterval) (d R : ℝ) : Prop :=
  ∀ᶠ s : unitInterval in 𝓝 t,
    let a := d*((t:ℝ)-(s:ℝ))
    (physical p q i s R x).encard + sigNeg (form a) = sigPos (form a) ∧
    (physical p q i s R x).encard = if 0 < a then 2 else if a < 0 then 0 else 1

theorem count (live : q i ≠ 0) (crit : Critical (line p q i (time q i t)) x v)
    (fold : Fold (line p q i) (time q i t) x v)
    (orient : d * q i * radial p i x v * cubic p (move q i t) x v < 0) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), Local p q i x t d R := by
  let b := d/(2*q i)
  have dir : b * radial p i x v * cubic p (line p q i (time q i t)).2 x v < 0 := by
    rw [Prepared.path]
    apply neg_of_mul_neg_left _ (by positivity : 0 ≤ 2 * q i ^ 2)
    exact lt_of_eq_of_lt (by unfold b; dsimp; field_simp) orient
  have ct : Continuous (time q i) := by unfold time; fun_prop
  filter_upwards [TracePhysical.count crit fold dir] with R h
  unfold Local
  filter_upwards [ct.continuousAt.eventually h] with s k
  have e : b * (time q i s - time q i t) = d*((t:ℝ)-(s:ℝ)) := by
    unfold b time
    field_simp
    ring
  rw [at_time,← e]
  exact k

theorem death (live : q i ≠ 0) (a : EndMap.Ends p q i y t x)
    (crit : Critical (line p q i (time q i t)) x v)
    (fold : Fold (line p q i) (time q i t) x v) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), Local p q i x t 1 R :=
  count live crit fold (by rw [one_mul]; exact FoldArrival.sign live a crit fold)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceReversal
