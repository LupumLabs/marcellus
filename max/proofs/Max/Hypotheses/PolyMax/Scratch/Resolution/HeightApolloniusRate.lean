import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusInspect

/-! # A necessary static ambiguity of every excessive physical table

For each fixed d the same maximizing table eventually passes all
budgets through 2^(floor(n/(64d))/128), with the exponent rounded
down. This includes every subexponential choice of the degree.
The label selected by each test may vary. The physical observations
for that label are always the actual positions reached before charge
deletion. Only deterministic menus defined on the static column, or
pairs of rational responses with equal squares there, are compared.
Excluding these strengthened tables is equivalent to the general
subexponential bound and remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRate

open SignSpread SignSpread.DeleteWitness SignSpread.Rates
open HeightApolloniusInspect HeightApolloniusAnchors HeightApolloniusAnchorCost
open HeightApolloniusRich HeightApolloniusExponent Filter

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {A : Table n}

def Tests (A : Table n) (e b : ℕ) :=
  Local A e b ∧ Global A e b ∧ Companions A e b ∧ Inspect A e b

def Strong (A : Table n) (d : ℕ) :=
  ArcRate.Rich A d ∧ ∀ b ≤ 2^(depth n d/128), Tests A (depth n d) b

def Slow (B : ℕ → ℕ) := ∀ d : ℕ, 0 < d → ∀ᶠ n in atTop, B n ≤ 2^(n/d)

theorem polynomial (C a : ℕ) : Slow (fun n => C*n^a) :=
  fun d hd => Rate.poly C d a hd

theorem every (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d → Strong A d := by
  filter_upwards [eventually_pay hd,ArcRate.pay hd,angles hd] with n he room angle
  intro inst a h
  have r := ArcRate.rich h room
  refine ⟨r,?_⟩
  intro b hb
  obtain ⟨m,c⟩ := mark h he.1 he.2 hb
  obtain ⟨l,g⟩ := preserve h ((by decide : 8 ≤ 2048).trans he.1) angle m c
  exact ⟨l,g,companions he.1 m r,inspect he.2 hb l⟩

theorem slow {B : ℕ → ℕ} (hd : 0 < d) (sub : Slow B) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      ∀ b ≤ B n, Tests A (depth n d) b := by
  filter_upwards [every hd,sub (64*d*128) (by omega)] with n strong bound
  intro inst a h b hb
  rw [← Nat.div_div_eq_div_mul] at bound
  exact (strong a h).2 b (hb.trans bound)

def Witness (n d : ℕ) (k : Fin 3) : Prop :=
  ∃ _ : NeZero n, ∃ A : Table n, Hard A d ∧ DeleteThree.Uniform A d k ∧ Strong A d

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, DeleteRate.Jump n d → ∃ k, Witness n d k := by
  filter_upwards [DeleteThree.necessary hd,every hd] with n get upgrade
  intro jump
  obtain ⟨k,hn,a,h,u⟩ := get jump
  letI : NeZero n := ⟨hn.ne'⟩
  exact ⟨k,inferInstance,a,h,u,upgrade a h⟩

/-- Open exclusion, separately for each mode of failure in the selected third of the labels. -/
def Exclude (k : Fin 3) := ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Witness n d k

theorem criterion : (∀ k, Exclude k) ↔ Rate.Subexp := by
  rw [← DeleteThree.criterion]
  constructor
  · intro no k d hd
    filter_upwards [no k d hd,every hd] with n absent upgrade
    rintro ⟨hn,a,h,u⟩
    letI : NeZero n := ⟨hn.ne'⟩
    exact absent ⟨inferInstance,a,h,u,upgrade a h⟩
  intro no k d hd
  filter_upwards [no k d hd] with n absent
  rintro ⟨inst,a,h,u,_⟩
  exact absent ⟨NeZero.pos n,a,h,u⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRate
