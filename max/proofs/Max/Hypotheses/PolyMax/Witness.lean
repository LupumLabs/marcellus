import Max.Hypotheses.PolyMax.Witness.Basic
import Max.Hypotheses.PolyMax.Witness.Complete
import Max.Hypotheses.PolyMax.Witness.Sound
import Max.Hypotheses.PolyMax.Discrete
import Max.Hypotheses.PolyMax.OneSite

/-! # The finite certificate formulation of Polynomial Maxwell

A failed count has an integer configuration and a finite list of
disjoint rational root boxes as a witness. There is no quantitative
claim about the precision needed to find such a witness.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics

set_option autoImplicit false

variable {n m : ℕ}

/-- Soundness at the exact sites and strengths in the certificate. -/
theorem Certificate.Valid.roots {C : Certificate n m} (h : C.Valid) :
    ∃ x : Fin m → Space, Function.Injective x ∧
      ∀ j, Nondegenerate (latticeSite ∘ C.sites) (fun i => (C.charges i : ℝ)) (x j) :=
  Witness.sound (p := C.sites) (q := C.charges) (boxes := C.boxes) h.2.2.2.1 h.2.2.2.2

theorem Certificate.Valid.le {C : Certificate n m} (h : C.Valid)
    {B : ℕ → ℕ} (count : IsolatedBound B) : m ≤ B n := by
  letI : NeZero n := ⟨h.1.ne'⟩
  obtain ⟨x,inj,reg⟩ := h.roots
  simpa using (isolated_iff_integer B).mp count C.sites C.charges x h.2.1 h.2.2.1 inj reg

/-- A finite isolated count admits a certificate, retaining the sign of
each strength. Its sites and strength magnitudes may change. -/
theorem certificate_of_isolated (hn : 0 < n) {p : Fin n → Space} {q : Fin n → ℝ}
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (a : Fin m ↪ isolatedLocus p q) :
    ∃ C : Certificate n m, C.Valid ∧ ∀ i, 0 < (C.charges i : ℝ) * q i := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨v,hv,_,_,y,hy,reg⟩ := oneSiteRegularization p q hp hq 0 1 zero_lt_one
  obtain ⟨r,inj,sign,z,hz,roots⟩ :=
    (eventually_rounded hv hq (hy.comp a.injective) (fun j => reg (a j))).exists
  obtain ⟨boxes,pass,sep⟩ := Witness.complete (p := roundedSite r ∘ v)
    (q := roundedCharge r ∘ q) hz roots
  have nz (i) : roundedCharge r (q i) ≠ 0 := by
    intro e
    exact (sign i).ne' (by rw [e, Int.cast_zero, zero_mul])
  exact ⟨⟨roundedSite r ∘ v,roundedCharge r ∘ q,boxes⟩,⟨hn,inj,nz,pass,sep⟩,sign⟩

/-- It suffices to exclude a finite rational certificate for exactly
one more root than the proposed upper bound. -/
theorem isolated_iff_certificate (B : ℕ → ℕ) : IsolatedBound B ↔ CertificateBound B := by
  constructor
  · exact fun h _ _ valid => (Nat.lt_succ_self _).not_ge (valid.le h)
  intro bound n hn p q hp hq S sub
  by_contra! lt
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (B n + 1)) ≤ Fintype.card S by simpa using lt)
  let i : S ↪ isolatedLocus p q :=
    ⟨fun x => ⟨x.val,sub x.property⟩,fun _ _ e =>
      Subtype.ext (congrArg (fun z : isolatedLocus p q => z.val) e)⟩
  obtain ⟨C,valid,_⟩ := certificate_of_isolated hn hp hq (f.trans i)
  exact bound n C valid

theorem polynomial_iff_certificate :
    PolynomialMaxwell ↔ ∃ C d : ℕ, CertificateBound (fun n => C * n ^ d) :=
  exists_congr fun _ => exists_congr fun _ => isolated_iff_certificate _

end Max.Hypotheses.PolyMax
