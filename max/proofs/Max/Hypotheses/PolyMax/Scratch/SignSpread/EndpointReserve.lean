import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointPalette

/-! # A full second event test at the same bit depth

The reserve for joint companions is large enough for a second test
at 2^(2e) bits. Its absolute constant changes the population threshold.
No exponent in the simultaneous restriction needs to decrease.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointReserve

open Filter Electrostatics Challenge Cube Rates EndMap EventBarrier EventTrim

set_option autoImplicit false
noncomputable section

open EndpointTest EndpointPalette

variable {n d e : ℕ}

theorem extra (A : ℕ) (n : ℕ) :
    2*A*n*(2^(2*e)+1)^3*n ≤ A*n*(2^e+1)^3*(51*n^5*(2^e)^4) := by
  have a : 1 ≤ 2^e := Nat.one_le_two_pow
  have le : 2^(2*e)+1 ≤ (2^e+1)*2^e := by
    rw [Nat.mul_comm 2 e,pow_mul,sq,add_mul,one_mul]
    omega
  calc
    _ ≤ 2*A*n*((2^e+1)*2^e)^3*n := by gcongr
    _ = A*n*(2^e+1)^3*(2*n*(2^e)^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) n))
      (Nat.pow_le_pow_right a (by decide)))

def Reserve (P : Test) (n d : ℕ) (tag : Symbol n) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    let e := depth n d
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
        (c : Fin n → Fin 16),
      Prepared.Data p q ∧ L.card = labels n d ∧ 51*n^5*(2^e)^4 < T.card ∧
      Local.Together p q T e ∧ Many.Block p q L T ∧
      ∀ x ∈ T, ∀ i ∈ L, (∃ t, FoldCap.Hits p q i t x) ∧
        ¬Easy p q i (2^(2*e)) x ∧ ¬Meets P p q i (2^(2*e)) x ∧ read tag p q i x = c i

/-- The complete reserve extraction retains a subset of the input rows on
the supplied configuration. Any additional pointwise condition survives. -/
theorem extract (P : Test) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {L : Vertex n} {T : Finset Space}, Prepared.Data p q →
      2^(8*depth n d) < T.card → Many.Block p q L T →
      ∃ A ⊆ T, 51*n^5*(2^depth n d)^4 < A.card ∧ Local.Together p q A (depth n d) ∧
        ∀ x ∈ A, ∀ i ∈ L, (∃ t, FoldCap.Hits p q i t x) ∧
          ¬Easy p q i (2^(2*depth n d)) x ∧ ¬Meets P p q i (2^(2*depth n d)) x := by
  obtain ⟨C,select⟩ := TubeRows.cluster
  filter_upwards [Rate.poly (TubeBudget.price (C+P.factor) 51) (64*d) (3+3) (by omega),
    eventually_ge_atTop 2] with n rates hn
  intro _ p q L T data big block
  let e := depth n d
  obtain ⟨U,sub,loss,hit⟩ := Trim.rectangle data block
  obtain ⟨V,sub',paid,hard⟩ := EventTrim.discard data L U (2^(2*e))
  obtain ⟨W,inc,cost,avoid⟩ := EndpointTest.discard P hn data L V (2^(2*e))
  have old : Many.Block p q L W := fun x hx => block x (sub (sub' (inc hx)))
  have fit := (TubeBudget.room (C+P.factor) 51 3 (e := e) rates).trans_lt big
  have small : L.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have spent := paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
  have pay := extra (e := e) P.factor n
  simp only [Nat.add_mul,show 3+2 = 5 from rfl] at fit
  obtain ⟨A,inside,many,one⟩ := select (p := p) ⟨0,data.active 0⟩ (T := W)
    (fun x hx => (old x hx).1.1) e (51*n^5*(2^e)^4) (by omega)
  refine ⟨A,inside.trans (inc.trans (sub'.trans sub)),many,one,?_⟩
  exact fun x hx i hi => ⟨hit x (sub' (inc (inside hx))) i hi,
    hard x (inc (inside hx)) i hi,avoid x (inside hx) i hi⟩

theorem reserve (P : Test) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → ∀ tag : Symbol n, Reserve P n d tag := by
  filter_upwards [EndpointPalette.population hd,extract P hd,eventually_ge_atTop 1]
    with n get select hn
  intro high tag
  obtain ⟨p,q,L,T,c,data,len,big,block,mono⟩ := get high tag
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨A,sub,many,one,rest⟩ := select data big block
  refine ⟨hn,p,q,L,A,c,data,len,many,one,fun x hx => block _ (sub hx),?_⟩
  intro x hx i hi
  obtain ⟨hit,hard,avoid⟩ := rest x hx i hi
  exact ⟨hit,hard,avoid,mono x (sub hx) i hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointReserve
