import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rim
import Max.Hypotheses.PolyMax.Offplane.Three.Moment.Fold

/-!
# The triangle of three like charges: the law of the sites seen from a point

Three sites s of space, not on one line, with copy p in the complex plane (`Disc.copy`), and a
parameter x with positive weights λ. Write Pᵢ for the point of the copy minus site i,
rᵢ = |Pᵢ|, Π for the power of the point (`Triangle.power`) and Ξ for the map to the disc
(`Disc.map`).

`Triangle.law s x` is the family of the numbers λᵢ rᵢ² / Π. They are positive
(`Triangle.law_pos`) and of sum 1 (`Triangle.law_sum`). For the mean E with these weights and
the numbers 1/Pᵢ,

  E (1/P) = 0, E |1/P|² = 1/Π and E (1/P)² = conj Ξ / Π

(`Triangle.law_mean`, `Triangle.law_size`, `Triangle.law_square`).

`Triangle.frame s x ψ` is the family of the numbers √Π e^{iψ/2} / Pᵢ. If Ξ = e^{iψ}/3 at x,
the law and the frame are a law at a fold: mean 0, second moment 1/3 and mean squared
modulus 1 (`Triangle.fold_law`, `Moment.Fold`). This holds at the point of parameter ψ of the
frontier curve (`Triangle.fold_curve`).
-/


namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- The weight of site i times the squared distance of the point from it, divided by the
power of the point. -/
def law (s : Fin 3 → Space) (x : ℝ × ℝ) (i : Fin 3) : ℝ :=
  weights x i * ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2 / power s x

/-- For sites not on one line and positive weights the numbers of the law are positive. -/
theorem law_pos (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) (i : Fin 3) :
    0 < law s x i :=
  div_pos (mul_pos (hx i) (pow_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (Disc.away (Disc.area_copy line) hx i))) 2)) (power_pos_of_pos line hx)

/-- For sites not on one line and positive weights the numbers of the law have sum 1. -/
theorem law_sum (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    ∑ i, law s x i = 1 := by
  simp only [law,← Finset.sum_div,← Disc.power_copy line]
  exact div_self (power_pos_of_pos line hx).ne'

/-- One term of the law over P is λ conj P / Π. -/
private lemma term (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) (i : Fin 3) :
    (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) =
      (weights x i : ℂ) * conj (Disc.point (Disc.copy s) x - Disc.copy s i) / power s x := by
  have hP : Disc.point (Disc.copy s) x - Disc.copy s i ≠ 0 :=
    sub_ne_zero.mpr (Disc.away (Disc.area_copy line) hx i)
  have hQ : (power s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (power_pos_of_pos line hx).ne'
  rw [law]
  push_cast
  rw [← Complex.mul_conj']
  field_simp

/-- For sites not on one line and positive weights the mean of 1/P for the law is 0. -/
theorem law_mean (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    ∑ i, (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) = 0 := by
  simp only [term line hx,← Finset.sum_div]
  have k := congrArg conj (Disc.point_sub (Disc.copy s) x)
  simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at k
  rw [k,zero_div]

/-- For sites not on one line and positive weights the mean of 1/|P|² for the law is the
inverse of the power. -/
theorem law_size (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    ∑ i, law s x i / ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2 = 1 / power s x := by
  have e (i : Fin 3) : law s x i / ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2 =
      weights x i / power s x := by
    have hn : ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Disc.away (Disc.area_copy line) hx i))
    have hQ := (power_pos_of_pos line hx).ne'
    rw [law]
    field_simp
  simp only [e,← Finset.sum_div,weights_sum]

/-- For sites not on one line and positive weights the mean of 1/P² for the law is the
conjugate of the map to the disc divided by the power. -/
theorem law_square (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    ∑ i, (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2 =
      conj (Disc.map (Disc.copy s) x) / power s x := by
  have e (i : Fin 3) : (law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2 =
      conj ((weights x i : ℂ) * ((Disc.point (Disc.copy s) x - Disc.copy s i) /
        conj (Disc.point (Disc.copy s) x - Disc.copy s i))) / power s x := by
    have hP : Disc.point (Disc.copy s) x - Disc.copy s i ≠ 0 :=
      sub_ne_zero.mpr (Disc.away (Disc.area_copy line) hx i)
    rw [pow_two,← div_div,term line hx,map_mul,map_div₀,Complex.conj_conj,Complex.conj_ofReal]
    field_simp
  simp only [e,← Finset.sum_div,← map_sum]
  rfl

/-- The numbers √Π e^{iψ/2} / P, with Π the power of the point and P the point of the copy
minus a site. -/
def frame (s : Fin 3 → Space) (x : ℝ × ℝ) (ψ : ℝ) (i : Fin 3) : ℂ :=
  (Real.sqrt (power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) /
    (Disc.point (Disc.copy s) x - Disc.copy s i)

/-- For sites not on one line and positive weights at a parameter where the map to the disc
is e^{iψ}/3, the law and the frame have mean 0, second moment 1/3 and mean squared modulus
1. -/
theorem fold_law (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) {ψ : ℝ}
    (hΞ : Disc.map (Disc.copy s) x = ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) :
    Moment.Fold (law s x) (frame s x ψ) := by
  have hQ := power_pos_of_pos line hx
  have hQ' : (power s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  obtain ⟨v,hv⟩ : ∃ v : ℂ,
      v = (Real.sqrt (power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := ⟨_,rfl⟩
  have fr (i : Fin 3) : frame s x ψ i = v / (Disc.point (Disc.copy s) x - Disc.copy s i) := by
    rw [frame,hv]
  have v2 : v ^ 2 = (power s x : ℂ) * Complex.exp (ψ * Complex.I) := by
    rw [hv,mul_pow,← Complex.ofReal_pow,Real.sq_sqrt hQ.le,← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have vn : ‖v‖ ^ 2 = power s x := by
    rw [hv,norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hQ.le]
  refine ⟨law_pos line hx,law_sum line hx,?_,?_,?_⟩
  · have e (i : Fin 3) : (law s x i : ℂ) * frame s x ψ i =
        v * ((law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i)) := by
      rw [fr]
      ring
    simp only [e,← Finset.mul_sum,law_mean line hx,mul_zero]
  · have e (i : Fin 3) : (law s x i : ℂ) * frame s x ψ i ^ 2 =
        v ^ 2 * ((law s x i : ℂ) / (Disc.point (Disc.copy s) x - Disc.copy s i) ^ 2) := by
      rw [fr,div_pow]
      ring
    have one : Complex.exp (ψ * Complex.I) * Complex.exp (ψ * -Complex.I) = 1 := by
      rw [← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero]
    simp only [e,← Finset.mul_sum,law_square line hx]
    rw [v2,hΞ,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_I]
    have r : (power s x : ℂ) * Complex.exp (ψ * Complex.I) *
        (((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * -Complex.I) / power s x) =
        ((1 / 3 : ℝ) : ℂ) * (Complex.exp (ψ * Complex.I) * Complex.exp (ψ * -Complex.I)) := by
      field_simp
    rw [r,one]
    push_cast
    ring
  · have e (i : Fin 3) : law s x i * ‖frame s x ψ i‖ ^ 2 =
        ‖v‖ ^ 2 * (law s x i / ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 2) := by
      rw [fr,norm_div,div_pow]
      ring
    simp only [e,← Finset.mul_sum,law_size line hx]
    rw [vn]
    field_simp

/-- For sites not on one line, at the point of parameter ψ of the frontier curve the law and
the frame have mean 0, second moment 1/3 and mean squared modulus 1. -/
theorem fold_curve (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    Moment.Fold (law s (Disc.curve (Disc.copy s) (1 / 3) ψ))
      (frame s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ) :=
  fold_law line (curve_inside line ψ) (map_curve line ψ)

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
