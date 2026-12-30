import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrice
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeRestriction

/-! # A joint obstruction in terms of first derivatives at actual events

At each endpoint a unit spatial direction exists along which all
four normalized responses are below the specified threshold. The
derivative includes the variation of the demanded strength. This
direction can differ between endpoints. The common starts, labels,
companions and the two physical tests at the endpoints all refer
to one array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldObstruction

open Electrostatics Challenge Filter Rates Cube TubeJoint FoldPrice EventZeros

set_option autoImplicit false
noncomputable section

open Resolution.BranchFlatPopulation

variable {n d e B : ℕ}

def bits (e : ℕ) := 2^(2*e-2)

theorem slack (big : B+2 ≤ e) : 2*bits e+B ≤ 2^(2*e) := by
  have le := Nat.lt_two_pow_self (n := 2*e-2)
  have eq : (2:ℕ)^(2*e) = 2^(2*e-2)*4 := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 2 ≤ 2*e by omega),pow_add]
    norm_num
  unfold bits
  omega

theorem weak :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {x : Space} {e : ℕ}, Prepared.Data p q → Vanishing p q i x →
      EventRestriction.Narrow p q i (2^(2*e)) x → B+2 ≤ e →
      bits e < cost p q i x ∧ Weak p q i x (bits e) := by
  obtain ⟨A,thin⟩ := FoldPrice.narrow
  refine ⟨A,?_⟩
  intro n _ p q i x e data z small big
  have reg : FoldInjective.Regular p q i x := fun v h => (data.simple i _).fold x v h
  have h := thin (data.active i) z reg small
  have le := slack big
  have bound : bits e < cost p q i x := by omega
  exact ⟨bound,(weak_iff (data.active i) z reg).mp bound⟩

def Witness (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    let e := depth n d
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
        (g : Space → Fin n → unitInterval) (f : Space → Fin n → Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^e < T.card ∧ Local.Together p q T e ∧
      Arrivals p q L T g f e ∧ ∀ x ∈ T, Nondegenerate p q x ∧
        Exceptional p q x (EventRestriction.cap e) (EventRestriction.scale e) ∧
        ∀ i ∈ L, Incidence.InteriorFold p q i (g x i) ∧
          EventRestriction.Narrow p q i (2^(2*e)) (f x i) ∧
          bits e < cost p q i (f x i) ∧ Weak p q i (f x i) (bits e)

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Witness n d := by
  obtain ⟨A,test⟩ := weak
  filter_upwards [TubeRestriction.necessary hd,eventually_ge_atTop ((A+2)*(64*d))]
    with n get big
  intro high
  obtain ⟨hn,p,q,L,T,g,f,data,len,many,one,arrive,roots⟩ := get high
  letI : NeZero n := ⟨hn.ne'⟩
  refine ⟨hn,p,q,L,T,g,f,data,len,many,one,arrive,?_⟩
  intro x hx
  obtain ⟨reg,hard,rows⟩ := roots x hx
  refine ⟨reg,hard,?_⟩
  intro i hi
  obtain ⟨fold,thin⟩ := rows i hi
  have room : A+2 ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr big
  exact ⟨fold,thin,test data (event.mp (arrive.ends x hx i hi).1).1 thin room⟩

theorem forget (h : Witness n d) : TubeRestriction.Witness n d := by
  obtain ⟨hn,p,q,L,T,g,f,data,len,many,one,arrive,roots⟩ := h
  exact ⟨hn,p,q,L,T,g,f,data,len,many,one,arrive,fun x hx =>
    ⟨(roots x hx).1,(roots x hx).2.1,fun i hi =>
      ⟨((roots x hx).2.2 i hi).1,((roots x hx).2.2 i hi).2.1⟩⟩⟩

def Exclusion : Prop := ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Witness n d

theorem criterion : Exclusion ↔ Rate.Subexp := by
  constructor
  · intro h d hd
    filter_upwards [h d hd,necessary hd] with n out get
    exact le_of_not_gt fun high => out (get high)
  intro h d hd
  filter_upwards [TubeRestriction.criterion.mpr h d hd] with n out
  exact fun bad => out (forget bad)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldObstruction
