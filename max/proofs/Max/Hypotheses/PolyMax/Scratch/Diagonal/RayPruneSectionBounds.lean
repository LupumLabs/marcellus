import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHarmonic

/-! # A single source bound on an entire open shell

For D the offset of a source from c, the charge coefficient
is D/R on the inside and (4R/D)⁴ on the outside. The inner
coefficient vanishes at the centre. These are the endpoint
maxima over all test radii in the closed interval [R,4R].
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBounds

open RayPruneSectionRadii RayPruneSectionModel RayPruneSection

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c a : Space} {R t : ℝ}

def Clear (c : Space) (R : ℝ) (a : Space) :=
  2 * dist c a ≤ R ∨ 8*R ≤ dist c a

def spend (c : Space) (R : ℝ) (a : Space) :=
  if 2 * dist c a ≤ R then dist c a / R else (4*R / dist c a)^4

def fee (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) :=
  ∑ i, |q i| * spend c R (p i)

theorem classified (rp : 0 < R) (h : Clear c R a) (lo : R ≤ t) (hi : t ≤ 4*R) :
    (2 * dist c a ≤ t ↔ 2 * dist c a ≤ R) ∧ Split c t a := by
  rcases h with inn | ext
  · exact ⟨iff_of_true (inn.trans lo) inn,Or.inl (inn.trans lo)⟩
  exact ⟨iff_of_false (by linarith) (by linarith),Or.inr (by linarith)⟩

theorem fixed (rp : 0 < R) (clear : ∀ i, Clear c R (p i))
    (lo : R ≤ t) (hi : t ≤ 4*R) (q : Fin n → ℝ) :
    net p q c t = net p q c R ∧ outer p q c t = outer p q c R := by
  have e (i) := (classified rp (clear i) lo hi).1
  simp only [net,outer,e,and_self]

theorem endpoint (rp : 0 < R) (h : Clear c R a) (lo : R ≤ t) (hi : t ≤ 4*R) :
    t^4 * rate c t a ≤ spend c R a := by
  have tp := rp.trans_le lo
  rw [rate,spend]
  split
  next ha =>
    rw [near (ha.trans lo),show t^4 * (dist c a / t^5) = dist c a / t by field_simp]
    exact div_le_div_of_nonneg_left dist_nonneg rp lo
  next ha =>
    have outside := h.resolve_left ha
    have dp : 0 < dist c a := by linarith only [rp,outside]
    rw [far tp (by linarith only [hi,outside]),
      show t^4 * (dist c a / dist c a^5) = (t/dist c a)^4 by field_simp]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hi dp.le) _

theorem bound (rp : 0 < R) (clear : ∀ i, Clear c R (p i))
    (lo : R ≤ t) (hi : t ≤ 4*R) (q : Fin n → ℝ) :
    t^4 * bill p q c t ≤ fee p q c R := by
  rw [bill,fee,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (endpoint rp (clear i) lo hi) (abs_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBounds
