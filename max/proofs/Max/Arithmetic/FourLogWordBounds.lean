import Max.Arithmetic.FourLogProducer

/-! Exact word bounds for producing and replaying six-minor certificates. -/

namespace Max.Arithmetic

open FourLogDescent FourLogMinors FourLogProducer

set_option autoImplicit false

namespace FourLogWidth

def fits (z : ℤ) : Prop := -(2 ^ 127) ≤ z ∧ z < 2 ^ 127

instance (z : ℤ) : Decidable (fits z) := inferInstanceAs (Decidable (_ ∧ _))

end FourLogWidth

namespace FourLogReplay

open FourLogWidth

/-- The input fields of a Rust terms value. -/
@[mk_iff] structure Storable (s : Terms) : Prop where
  x : fits s.x
  y : fits s.y
  u : ∀ i, fits (s.u i)
  v : ∀ i, fits (s.v i)

instance (s : Terms) : Decidable (Storable s) := by
  rw [storable_iff]
  infer_instance

/-- Only products and ordered minor differences need signed range checks.
Reconstruction sums are already encoded and height summands are nonnegative. -/
@[mk_iff] structure Safe (H : Fin 4 → ℕ) (s : Terms) : Prop where
  first : cost H s.u < 2 ^ 128
  second : cost H s.v < 2 ^ 128
  left : ∀ i, fits (s.x * s.u i)
  right : ∀ i, fits (s.y * s.v i)
  cross : ∀ i j, i ≠ j → fits (s.u i * s.v j)
  det : ∀ i j, i < j → fits (minor s.u s.v i j)

instance (h : Fin 4 → ℕ) (s : Terms) : Decidable (Safe h s) := by
  rw [safe_iff]
  infer_instance

/-- The relation and budget are supplied separately as Rust words. -/
@[mk_iff] structure Ready (h : Fin 4 → ℕ) (s : Terms) : Prop where
  store : Storable s
  safe : Safe h s

instance (h : Fin 4 → ℕ) (s : Terms) : Decidable (Ready h s) := by
  rw [ready_iff]
  infer_instance

/-- Only the signed differences of products depend on column order. -/
def Ordered (t : Terms) : Prop := ∀ i j, i < j → fits (minor t.u t.v i j)

instance (t : Terms) : Decidable (Ordered t) := by
  unfold Ordered
  infer_instance

theorem Ready.swap {t : Terms} {h : Fin 4 → ℕ} (hr : Ready h t)
    (hd : Ordered t.swap) : Ready h t.swap := by
  obtain ⟨⟨hx, hy, hu, hv⟩, ⟨ha, hb, hl, hr, hc, _⟩⟩ := hr
  refine ⟨⟨hy, hx, hv, hu⟩, ⟨hb, ha, hr, hl, ?_, hd⟩⟩
  intro i j hij
  change fits (t.v i * t.u j)
  rw [mul_comm]
  exact hc j i hij.symm

theorem swap_ready_iff {t : Terms} {h : Fin 4 → ℕ} (hr : Ready h t) :
    Ready h t.swap ↔ ∀ i j, i < j → minor t.u t.v i j ≠ -(2 ^ 127) := by
  have sign (i j) : minor t.swap.u t.swap.v i j = - minor t.u t.v i j := by
    simp only [Terms.swap, minor]
    ring
  constructor
  · intro hs i j hij
    have hd := hs.safe.det i j hij
    rw [sign, fits] at hd
    omega
  · intro hn
    apply hr.swap
    intro i j hij
    have hd := hr.safe.det i j hij
    have ne := hn i j hij
    rw [sign, fits]
    unfold fits at hd
    omega

end FourLogReplay

end Max.Arithmetic
