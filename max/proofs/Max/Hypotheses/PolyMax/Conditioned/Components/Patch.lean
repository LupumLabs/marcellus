import Max.Hypotheses.PolyMax.Conditioned.Components.Wall
import Max.Hypotheses.PolyMax.Conditioned.Separator

/-! # Components meeting the low-field core of a patch -/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts Parabolic Set MvPolynomial

set_option autoImplicit false
noncomputable section


variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Space} {τ : ℝ} {c : Chart Space}

/-- Witnesses stay a factor of sixteen below the ambient component threshold. -/
def core (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) : Set Space :=
  {x | (∀ i, x ≠ p i) ∧ ‖field p q x‖ ≤ τ / 16 * scale p q x}

theorem scale_eq (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    scale p q x =
      (Finset.univ.inf' Finset.univ_nonempty fun i => dist x (p i)) * slope p q x := by
  simp [scale, slope, weight, abs_div, abs_pow, abs_of_nonneg dist_nonneg]

private theorem lower (j : Fin n) (active : ∃ i, q i ≠ 0) (hx : x ∈ core p q τ)
    (ht : 0 < τ) : ‖field p q x‖ ≤ τ / 16 * (dist x (p j) * slope p q x) := by
  refine hx.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [scale_eq]
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j))
    (slope_pos active hx.1).le

private theorem upper (h : Domain p c x) (active : ∃ i, q i ≠ 0)
    (near : ∀ i, dist x c.center ≤ 2 * dist x (p i)) (ht : 0 < τ)
    (low : ‖field p q x‖ < τ / 2 * (dist x c.center * slope p q x)) :
    x ∈ smallField p q τ := by
  refine ⟨h.away,low.trans_le ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
  rw [scale_eq,hi]
  calc
    _ ≤ τ / 2 * (2 * dist x (p i) * slope p q x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (near i)
        (slope_pos active h.away).le) (by positivity)
    _ = _ := by ring

theorem Patch.count_core (u : Patch) (center : ∃ i, p i = c.center)
    (active : ∃ i, q i ≠ 0) (L : ℕ) (fine : ((2 : ℝ)^L)⁻¹ ≤ τ)
    (good : ∀ x ∈ u.region c, Domain p c x ∧ ∀ i, dist x c.center ≤ 2 * dist x (p i))
    {T : Finset Space} (mem : ∀ x ∈ T, x ∈ u.region c) (low : ∀ x ∈ T, x ∈ core p q τ)
    (sep : InjOn (connectedComponentIn (smallField p q τ)) (T : Set Space)) :
    T.card ≤ (degree L + 4)^3 := by
  obtain ⟨i,hi⟩ := center
  have ht : 0 < τ := lt_of_lt_of_le (by positivity) fine
  obtain ⟨Q,deg,test⟩ := separator c active p L fine
  let U := point c.center ⁻¹' u.region c ∩ {z | 0 < eval z Q}
  have sub : point c.center '' U ⊆ smallField p q τ := by
    rintro _ ⟨z,⟨hz,pass⟩,rfl⟩
    obtain ⟨h,near⟩ := good _ hz
    exact upper h active near ht ((test z h).2 pass)
  choose z eq using fun x : T => Parabolic.surjective c.center x.val
  have inside (x : T) : point c.center (z x) ∈ u.region c := eq x ▸ mem _ x.property
  have pass (x : T) : 0 < eval (z x) Q := by
    apply (test _ (good _ (inside x)).1).1
    rw [eq x,← hi]
    exact lower i active (low _ x.property) ht
  have hu (x : T) : z x ∈ U := ⟨inside x,pass x⟩
  suffices Function.Injective (fun x : T => connectedComponentIn U (z x)) by
    simpa using u.count c deg inside pass this
  intro x y h
  have hy : z y ∈ connectedComponentIn U (z x) := by
    rw [show connectedComponentIn U (z x) = connectedComponentIn U (z y) from h]
    exact mem_connectedComponentIn (hu y)
  have here := connectedComponentIn_mono _ sub
    ((Parabolic.continuous c.center).mapsTo_connectedComponentIn (hu x) hy)
  rw [eq x,eq y] at here
  exact Subtype.ext (sep x.property y.property (connectedComponentIn_eq here))

end
end Max.Hypotheses.PolyMax.Conditioned
