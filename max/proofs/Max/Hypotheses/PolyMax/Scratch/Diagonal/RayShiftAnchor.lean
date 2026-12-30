import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCluster

/-! # Rational anchor and paired expansion of the exact field

At every off-site point of the positive half-space the shifted
pairs together with the rational anchor reproduce all three
physical components. On the cone, vanishing of the first 2n
positive moments reduces the exact field to the anchor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftAnchor

open Finset Electrostatics RayRationalFrame RayShiftFrame RayShiftNodes
open RayShiftMoment Conditioned.InvCube
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {x : Space} {β : ℝ}

def anchor (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (k : Fin 3) (x : Space) :=
  ∑ i, q i * (x-p i) k / H p f i x ^ 3

variable [NeZero n]

theorem value_eq (pos : 0 < height p f x) (sm : Small β) (off : ∀ i, x ≠ p i)
    (b : Bool) (i : Fin n) :
    value (node p f β (i,b) x) =
      span p f β i x^3 / RayShiftMove.endAt p f b i x^3 := by
  have sp := spos pos sm i
  have ep : 0 < RayShiftMove.endAt p f b i x := by
    cases b
    · exact positive pos i
    exact dist_pos.mpr (off i)
  have eq : rate p f (i,b) x / factor p f β i x =
      RayShiftMove.endAt p f b i x / span p f β i x := by
    have a := positive pos i
    have c := fpos pos sm i
    cases b <;> simp only [rate,RayShiftMove.endAt,span,Bool.false_eq_true,if_false,if_true] <;>
      field_simp
  simp only [node,eq,div_pow,value_scaled (pow_pos ep 2),Real.sqrt_sq sp.le,Real.sqrt_sq ep.le]

theorem expand (q : Fin n → ℝ) (pos : 0 < height p f x) (sm : Small β)
    (off : ∀ i, x ≠ p i) (k : Fin 3) :
    field p q x k = anchor p q f k x +
      ∑ l, RayShiftMoment.coeff p q f β k l x * value (node p f β l x) := by
  rw [field,WithLp.ofLp_sum,Finset.sum_apply,anchor,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,PiLp.smul_apply,smul_eq_mul,weight,value_eq pos sm off,
    value_eq pos sm off]
  have sp := spos pos sm i
  have hp := positive pos i
  have rp := dist_pos.mpr (off i)
  simp only [RayShiftMoment.coeff,RayShiftMove.endAt,if_true,Bool.false_eq_true,if_false]
  field_simp
  ring

theorem vanish (h : Fits p f x) (sm : Small β)
    (flat : ∀ r, moment p q f β r x = 0) (k : Fin 3) :
    field p q x k = anchor p q f k x := by
  have off (i) := dist_pos.mp (rpos h i)
  rw [expand q h.pos sm off,add_eq_left]
  apply RaySeriesEstimate.zero
  · intro j _
    obtain ⟨lo,hi⟩ := interval h sm j
    exact ⟨by linarith only [lo],by linarith only [hi]⟩
  intro t ht
  simp only [Token,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ht
  exact flat (k,⟨t,by omega⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftAnchor
