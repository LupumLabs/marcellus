import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeRows
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventRestriction

/-! # A reserve of starts for simultaneous terminal restrictions

Write A = 2^e. We can clear all resolved ends at A² bits, restrict
the starts to one component at A bits, and still keep more than
D n^(u+2) A⁴ starts for any fixed D and u. This pays for later
losses depending on more than one reversal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeBudget

open Filter Electrostatics Challenge Cube Rates EndMap EventBarrier EventTrim

set_option autoImplicit false
noncomputable section


variable {n d e : ℕ}

def price (C D : ℕ) := 8*C*D + 2 + 16*factor

theorem room (C D u : ℕ) (h : price C D*n^(u+3) ≤ 2^e) :
    C*n*(2^e+1)^3*(D*n^(u+2)*(2^e)^4) + 2*n + 2*factor*n*(2^(2*e)+1)^3*n
      ≤ 2^(8*e) := by
  let A : ℕ := 2^e
  have a : 1 ≤ A := Nat.one_le_two_pow
  have b : 2^e+1 ≤ 2*A := by change A+1 ≤ _; omega
  have c : 2^(2*e)+1 ≤ 2*A^2 := by
    rw [mul_comm 2 e,pow_mul]
    have : 1 ≤ A^2 := Nat.one_le_pow _ _ a
    change A^2+1 ≤ _
    omega
  have x : n ≤ n^(u+3) := Nat.le_self_pow (by omega) _
  have y : n^2 ≤ n^(u+3) := by
    rcases eq_zero_or_pos n with rfl|pos
    · simp
    exact Nat.pow_le_pow_right pos (by omega)
  calc
    _ ≤ C*n*(2*A)^3*(D*n^(u+2)*A^4) + 2*n + 2*factor*n*(2*A^2)^3*n := by
      gcongr
    _ = 8*C*D*n^(u+3)*A^7 + 2*n + 16*factor*n^2*A^6 := by
      rw [show u+3=u+2+1 by omega,pow_succ n]
      ring
    _ ≤ 8*C*D*n^(u+3)*A^7 + 2*n^(u+3)*A^7 + 16*factor*n^(u+3)*A^7 := by
      refine Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_
      · exact (Nat.mul_le_mul_left 2 x).trans (Nat.le_mul_of_pos_right _ (by positivity))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ y) (Nat.pow_le_pow_right a (by decide))
    _ = price C D*n^(u+3)*A^7 := by unfold price; ring
    _ ≤ A*A^7 := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_comm 8 e,pow_mul]; change A*A^7=A^8; ring

def Reserve (n d D u : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    let e := depth n d
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ D*n^(u+2)*(2^e)^4 < T.card ∧
      Local.Together p q T e ∧ Many.Block p q L T ∧
      ∀ x ∈ T, ∀ i ∈ L, (∃ t, FoldCap.Hits p q i t x) ∧ ¬Easy p q i (2^(2*e)) x

theorem reserve (hd : 0 < d) (D u : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Reserve n d D u := by
  obtain ⟨C,select⟩ := TubeRows.cluster
  filter_upwards [Rich.population hd,Rate.poly (price C D) (64*d) (u+3) (by omega),
    eventually_ge_atTop 1] with n get rates hn
  intro high
  obtain ⟨p,q,L,T,data,len,big,block⟩ := get high
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨U,sub,loss,hit⟩ := Trim.rectangle data block
  obtain ⟨V,sub',paid,hard⟩ := discard data L U (2^(2*depth n d))
  have old : Many.Block p q L V := fun x hx => block x (sub (sub' hx))
  have fit := (room C D u (e := depth n d) rates).trans_lt big
  have small : L.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have spent := paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
  obtain ⟨A,inc,many,one⟩ := select (p := p) ⟨0,data.active 0⟩ (T := V)
    (fun x hx => (old x hx).1.1) (depth n d) (D*n^(u+2)*(2^depth n d)^4) (by omega)
  refine ⟨hn,p,q,L,A,data,len,many,one,fun x hx => old _ (inc hx),?_⟩
  exact fun x hx i hi => ⟨hit x (sub' (inc hx)) i hi,hard x (inc hx) i hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeBudget
