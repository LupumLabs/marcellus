import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRows

/-! # A finite positive array for all the reversals

Each cluster contributes three sites. The auxiliary anchor is distinct
from the k unit charges that can be reversed. All sites have third
coordinate zero. The coordinates and strengths are indexed by Fin
before taking any field or any connected component.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSites

open Electrostatics TwinModel TwinLayout TwinRows ReplaySites

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

abbrev Addr (m k : ℕ) := Option (Fin k) ⊕ Fin m × Fin 3
abbrev count (m k : ℕ) := 3*m+k+1

def idx (m k : ℕ) : Addr m k ≃ Fin (count m k) :=
  Fintype.equivFinOfCardEq (by simp [Addr,count]; omega)

variable {m k : ℕ} {δ ε u : ℝ} {g h : Fin m}

def button : Option (Fin k) → ℝ
  | none => 2
  | some j => label j

def triple (δ : ℝ) (g : Fin m) : Fin 3 → Space :=
  ![point (center g - δ),!₂[center g,δ,0],!₂[center g,-δ,0]]

def site (δ : ℝ) : Addr m k → Space
  | .inl j => point (button j)
  | .inr (g,i) => triple δ g i

def strength (δ ε : ℝ) : Addr m k → ℝ
  | .inl none => 1+ε
  | .inl (some _) => 1
  | .inr (g,_) => δ^2*mass k g

def sites (m k : ℕ) (δ : ℝ) := site δ ∘ (idx m k).symm
def charges (m k : ℕ) (δ ε : ℝ) := strength δ ε ∘ (idx m k).symm

def key (m : ℕ) (j : Fin k) := idx m k (.inl (some j))

theorem mark (j : Fin k) (m : ℕ) (δ : ℝ) : sites m k δ (key m j) = point (label j) := by
  simp [key,sites,site,button]

theorem unit (j : Fin k) (m : ℕ) (δ ε : ℝ) : charges m k δ ε (key m j) = 1 := by
  simp [key,charges,strength]

theorem keys (m k : ℕ) : Function.Injective (key (k := k) m) := by
  intro i j h
  simpa [key] using h

theorem plane (i : Fin (count m k)) (δ : ℝ) : sites m k δ i 2 = 0 := by
  cases h : (idx m k).symm i with
  | inl => simp [sites,h,site,point]
  | inr a =>
    obtain ⟨g,l⟩ := a
    fin_cases l <;> simp [sites,h,site,triple,point]

theorem positive (hd : 0 < δ) (he : 0 < ε) (i : Fin (count m k)) :
    0 < charges m k δ ε i := by
  change 0 < strength δ ε ((idx m k).symm i)
  rcases (idx m k).symm i with (_|j)|⟨g,l⟩
  · exact add_pos zero_lt_one he
  · exact zero_lt_one
  exact mul_pos (sq_pos_of_pos hd) (pos k g)

theorem side (hd : 0 < δ) (hs : δ < 1/4) (g : Fin m) (i : Fin 3) :
    Near g (triple δ g i 0) := by
  fin_cases i <;> norm_num [triple,point,Near]
  constructor <;> linarith

theorem distinct (hd : 0 < δ) (hs : δ < 1/4) (m k : ℕ) :
    Function.Injective (sites m k δ) := by
  have dis (j : Option (Fin k)) (g : Fin m) (i : Fin 3) : point (button j) ≠ triple δ g i := by
    intro eq
    have h := congrArg (fun z : Space => z 0) eq
    have lt := near_right (side hd hs g i)
    rw [first] at h
    cases j with
    | none => exact lt.ne h.symm
    | some j => exact (lt.trans (right j)).ne h.symm
  suffices Function.Injective (site (m := m) (k := k) δ) from
    this.comp (idx m k).symm.injective
  rintro (a|⟨g,i⟩) (b|⟨h,j⟩) eq
  · have x : button a = button b := congrArg (fun z : Space => z 0) eq
    cases a <;> cases b
    · rfl
    · exact ((right _).ne x).elim
    · exact ((right _).ne' x).elim
    congr 2
    exact labels x
  · exact (dis a h j eq).elim
  · exact (dis b g i eq.symm).elim
  change triple δ g i = triple δ h j at eq
  have left := side hd hs g i
  rw [eq] at left
  obtain rfl := separate left (side hd hs h j)
  have y := congrArg (fun z : Space => z 1) eq
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [triple,point] at y; linarith)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSites
