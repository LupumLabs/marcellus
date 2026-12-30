import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchors

/-! # The full precision test at each selected label

At a start x compare every deterministic polynomial menu on the
starting positions, and independently every such menu on the reached
positions of label i. One companion set agrees with x on all these
choices simultaneously. For two nonvanishing rational responses
having equal squares on a column, the relative sign also agrees.
No polynomial expression for the moving endpoint in the starting
coordinates is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusInspect

open SignSpread SignSpread.ArcColumn SignSpread.DeleteWitness
open HeightApolloniusWord HeightApolloniusAnchorRows HeightApolloniusAnchors
open HeightApolloniusPanel HeightApolloniusCluster HeightApolloniusAlternatives
open HeightApolloniusBlocks HeightApolloniusMarkers HeightApolloniusSigns Finset

set_option autoImplicit false
noncomputable section

variable {n e b : ℕ} {A : Table n} {W : Finset Space} {j : Option (Fin n)}
  {J : Finset (Option (Fin n))} {x y : Space} {S : Set Space}

def Agree (S : Set Space) (b : ℕ) (x y : Space) :=
  (∀ (ι : Type) (g : Space → ι), Codes S b g → g x = g y) ∧
    ∀ r : ℕ, 4*r ≤ b → ∀ f g : Space → ℝ, Choice S r f → Choice S r g →
      (∀ z ∈ S, f z ^ 2 = g z ^ 2) → (∀ z ∈ S, f z ≠ 0) → f x * g y = g x * f y

theorem lower {r : ℕ} (rb : r ≤ b) (h : United S b x y) : United S r x y := by
  have up (P) (a : HeightApolloniusCoprime.Equation S r P) :
      HeightApolloniusCoprime.Equation S b P := ⟨a.1,a.2.1.trans rb,a.2.2⟩
  rcases h with none | ⟨P,ir,hx,hy,div⟩
  · exact Or.inl fun ⟨Q,q⟩ => none ⟨Q,up Q q⟩
  exact Or.inr ⟨P,ir,hx,hy,fun Q q => div Q (up Q q)⟩

theorem agree {D : Option (Fin n) → Set Space} (h : Cluster A D b J W)
    (sub : W ⊆ A.T) (hj : j ∈ J) (dom : layer A j ⊆ D j) (hx : x ∈ W) (hy : y ∈ W) :
    Agree (D j) b (read A j x) (read A j y) := by
  constructor
  · intro ι g c
    obtain ⟨a,p⟩ := uniform h sub hj dom g c
    exact (p x hx).trans (p y hy).symm
  intro r rb f g l m sq live
  have low : Cluster A D (4*r) J W := by
    intro k hk
    obtain ⟨z,hz,u⟩ := h k hk
    exact ⟨z,hz,fun w hw => lower rb (u w hw)⟩
  rcases sign low sub hj dom f g l m sq live with yes | no
  · rw [yes x hx,yes y hy]
  rw [no x hx,no y hy,neg_mul,mul_neg]

def single (i : Fin n) : Test n := ({i},{none,some i})

theorem affordable (hn : n ≤ 2^(e/128)) (hb : b ≤ 2^(e/128)) :
    Family A e b (A.L.image single) := by
  constructor
  · have l : A.L.card ≤ n := by simpa using card_le_univ A.L
    exact card_image_le.trans (l.trans (hn.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have price : (max 1 b)^2 ≤ 2^(e/8) := by
    refine (Nat.pow_le_pow_left (max_le Nat.one_le_two_pow hb) 2).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [single]
  · simpa [single] using (TubeWidth.single n e).1
  · simp [single,cols,hi]
  simpa [single,HeightApolloniusRich.Fits] using price

def Inspect (A : Table n) (e b : ℕ) :=
  ∃ U ⊆ A.T, 2^(e/8)*(A.T \ U).card ≤ A.T.card ∧
    ∀ x ∈ U, ∀ i ∈ A.L, ∃ W ⊆ U, x ∈ W ∧ 2^(e/4) < W.card ∧ ArcJoint.Separate A W ∧
      ∀ y ∈ W, A.f y i ∈ EventTube.cell A.p A.q i (2^e) (A.f x i) ∧
        Agree (A.T : Set Space) b x y ∧
        Agree (layer A (some i)) b (A.f x i) (A.f y i)

theorem inspect (hn : n ≤ 2^(e/128)) (hb : b ≤ 2^(e/128)) (loc : Local A e b) :
    Inspect A e b := by
  obtain ⟨V,v,_,g,_,all⟩ := loc
  obtain ⟨U,u,cost,strong⟩ := all _ (affordable hn hb)
  refine ⟨U,u.trans v,cost,?_⟩
  intro z hz i hi
  obtain ⟨T,t,zt,big,live,sep,cl,_⟩ := strong z hz _ (mem_image_of_mem single hi)
  refine ⟨T,t,zt,big,sep,?_⟩
  intro w hw
  have near := live i (by simp [single]) w hw
  rw [show (single i).1.card = 1 by simp [single],(TubeWidth.single n e).2] at near
  have check (j) (hj : j ∈ (single i).2) :=
    agree cl (t.trans (u.trans v)) hj (Set.Subset.refl _) zt hw
  have starts : layer A none = (A.T : Set Space) := Set.image_id _
  exact ⟨near,starts ▸ check none (by simp [single]),check (some i) (by simp [single])⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusInspect
