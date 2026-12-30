import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Seed

/-! # Separation of the regular branches across all rescaling charts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {b : Fin n → ℂ}

namespace Chart

/-- Pole orders of the inverse distances along a chart. -/
def order : Chart n → Fin n → ℕ
  | site i => fun k => if k = i then 3 else 0
  | cut s => fun k => if k ∈ s then 2 else 0

theorem order_injective : Function.Injective (order (n := n)) := by
  rintro (i|s) (j|t) eq
  · have h := congrFun eq i
    by_cases e : i = j
    · exact congrArg site e
    simp [order, e] at h
  · have h := congrFun eq i
    by_cases e : i ∈ t <;> simp [order, e] at h
  · have h := congrFun eq j
    by_cases e : j ∈ s <;> simp [order, e] at h
  · refine congrArg cut (Finset.ext fun i => ?_)
    have h := congrFun eq i
    by_cases e : i ∈ s <;> by_cases f : i ∈ t <;> simp_all [order]

theorem factor_order (c : Chart n) (p : Fin n → Space) (t : ℂ) (k : Fin n) :
    (c.scale p t).factor k = t ^ c.order k := by
  cases c <;> simp only [scale, order] <;> split <;> simp

end Chart

namespace Seed

def lift (p : Fin n → Space) (s : Seed n) (g : ℂ → Lift.Point n) (t : ℂ) :
    Lift.Point n := (s.chart.scale p t).decode (g t)

variable {s r : Seed n} {g f : ℂ → Lift.Point n}

theorem Branch.roots (h : Branch p j b s g) (hs : Valid p j s) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Simple (Lift.system p (strengths j b t)) (lift p s g t) := by
  filter_upwards [self_mem_nhdsWithin, h.simple.filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact Chart.simple hs.weak ht ht'

private theorem le_order (h : Branch p j b s g) (k : Branch p j b r f) (hr : Valid p j r)
    (often : ∃ᶠ t in 𝓝[≠] (0 : ℂ), lift p s g t = lift p r f t) (i : Fin n) :
    r.chart.order i ≤ s.chart.order i := by
  by_contra! lt
  have lim (u : Seed n) (y : ℂ → Lift.Point n) (hy : Branch p j b u y) :
      Tendsto (fun t => invDist (y t) i) (𝓝[≠] (0 : ℂ)) (𝓝 (invDist u.point i)) :=
    (tendsto_pi_nhds.mp hy.limit (.inr i)).mono_left nhdsWithin_le_nhds
  have pow : Tendsto (fun t : ℂ => t ^ (r.chart.order i - s.chart.order i))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_pos_of_lt lt).ne'] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0 : ℂ)))).pow
        (r.chart.order i - s.chart.order i)
  have van := pow.mul (lim s g h)
  rw [zero_mul] at van
  apply hr.nz i
  refine tendsto_nhds_unique_of_frequently_eq (lim r f k) van ?_
  apply (often.and_eventually (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin)).mono
  rintro t ⟨eq, ne⟩
  have e := congrArg (fun y => invDist y i) eq
  change invDist (g t) i / (s.chart.scale p t).factor i =
    invDist (f t) i / (r.chart.scale p t).factor i at e
  rw [Chart.factor_order, Chart.factor_order,
    show t^r.chart.order i = t^(r.chart.order i-s.chart.order i) * t^s.chart.order i by
      rw [← pow_add, Nat.sub_add_cancel lt.le]] at e
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ ne))] at e
  rw [← e]
  field_simp

theorem Branch.separate (h : Branch p j b s g) (k : Branch p j b r f)
    (hs : Valid p j s) (hr : Valid p j r) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), lift p s g t = lift p r f t → s = r := by
  by_cases same : s = r
  · exact Eventually.of_forall fun _ _ => same
  suffices d : ∀ᶠ t in 𝓝[≠] (0 : ℂ), lift p s g t ≠ lift p r f t from
    d.mono fun _ h e => False.elim (h e)
  by_contra bad
  have often : ∃ᶠ t in 𝓝[≠] (0 : ℂ), lift p s g t = lift p r f t := bad
  have ec : s.chart = r.chart := Chart.order_injective (funext fun i =>
    le_antisymm (le_order k h hs (often.mono fun _ e => e.symm) i) (le_order h k hr often i))
  have ep : s.point = r.point := by
    refine tendsto_nhds_unique_of_frequently_eq (h.limit.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (k.limit.mono_left nhdsWithin_le_nhds) ?_
    apply (often.and_eventually (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin)).mono
    rintro t ⟨e, ne⟩
    apply Function.LeftInverse.injective (show Function.LeftInverse
      (r.chart.scale p t).encode (r.chart.scale p t).decode from
        (r.chart.regular p ne).encode_decode)
    simpa only [lift, ec] using e
  apply same
  cases s
  cases r
  exact (Seed.mk.injEq ..).mpr ⟨ec, ep⟩

end Seed

end
end Max.Hypotheses.PolyMax.ComplexDegree
