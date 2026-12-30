import Max.Hypotheses.PolyMax.Basic

/-! # Physical coordinates and positive inverse distances -/

namespace Max.Hypotheses.PolyMax.Lift

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

abbrev Coord (ι : Type*) := Fin 3 ⊕ ι

def point (y : Coord ι → ℝ) : Space :=
  WithLp.toLp 2 (fun j => y (.inl j))

def encode (p : ι → Space) (x : Space) : Coord ι → ℝ :=
  Sum.elim (fun j => x j) fun i => (dist x (p i))⁻¹

theorem point_encode (p : ι → Space) (x : Space) : point (encode p x) = x := rfl

theorem point_continuous : Continuous (point (ι := ι)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply (Sum.inl j : Coord ι))

end
end Max.Hypotheses.PolyMax.Lift
