import Max.Hypotheses.PolyMax.Offplane.Three.Lobe

/-! # The lobe of a triangle: the inverse of the map on its closure

Three sites s of space, not on one line, with copy p = `Disc.copy s` in the complex plane, and
Ξ = `Disc.map p`. Write K for the closure of the lobe (`Disc.lobe p`): it is the set of
parameters of the far region with ‖Ξ‖ ≤ 1/3 (`Disc.lobe_closure`), compact
(`Disc.lobe_compact`), and Ξ is injective on it (`Disc.injOn_far`). `Lobe.inverse s` is
`Function.invFunOn` of Ξ on K.

For sites not on one line:

* `Lobe.inverse_mem`, `Lobe.map_inverse`: for a nonempty lobe and ‖w‖ ≤ 1/3, the inverse at w
  lies in K and Ξ takes it to w.
* `Lobe.inverse_map`: at a point x of K, the inverse at Ξ x is x.
* `Lobe.inverse_continuousOn`: for a nonempty lobe, the inverse is continuous on the closed
  disc of radius 1/3.
* `Lobe.loop_eq`: for a nonempty lobe, the loop at ψ (`Disc.loop`) is the inverse at
  e^{iψ}/3.

Proofs. For a nonempty lobe Ξ maps K onto the closed disc of radius 1/3 (`Disc.image_far`),
which gives the first two. The third is injectivity on K. For the fourth let C be closed. The
points of the closed disc whose inverse lies in C are the images of the points of C ∩ K; this
set is compact, and Ξ is continuous on it, so its image is closed. The loop at ψ lies in K and
Ξ takes it to e^{iψ}/3 (`Disc.loop_mem`, `Lobe.map_loop`), so the third gives the fifth.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Set Triangle

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- For sites not on one line, the map is injective on the closure of the lobe. -/
private theorem injOn_closure (line : ¬Collinear ℝ (Set.range s)) :
    InjOn (Disc.map (Disc.copy s)) (closure (Disc.lobe (Disc.copy s))) := by
  rw [Disc.lobe_closure (Disc.area_copy line)]
  exact Disc.injOn_far (Disc.area_copy line)

/-- For sites not on one line, the map is continuous on the closure of the lobe. -/
private theorem continuousOn_closure (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (Disc.map (Disc.copy s)) (closure (Disc.lobe (Disc.copy s))) := by
  rw [Disc.lobe_closure (Disc.area_copy line)]
  exact (Disc.continuousOn_far (Disc.area_copy line)).mono fun _ h => h.1

/-- For sites not on one line and a nonempty lobe, the map takes the closure of the lobe onto
the closed disc of radius 1/3. -/
private theorem image_closure (line : ¬Collinear ℝ (Set.range s))
    (ne : (Disc.lobe (Disc.copy s)).Nonempty) :
    Disc.map (Disc.copy s) '' closure (Disc.lobe (Disc.copy s)) = Metric.closedBall 0 (1 / 3) := by
  rw [Disc.lobe_closure (Disc.area_copy line)]
  exact Disc.image_far (Disc.area_copy line) ne

/-- For sites not on one line, a nonempty lobe and ‖w‖ ≤ 1/3, w is the image of a point of the
closure of the lobe. -/
private theorem mem_image (line : ¬Collinear ℝ (Set.range s))
    (ne : (Disc.lobe (Disc.copy s)).Nonempty) {w : ℂ} (hw : ‖w‖ ≤ 1 / 3) :
    w ∈ Disc.map (Disc.copy s) '' closure (Disc.lobe (Disc.copy s)) := by
  rw [image_closure line ne]
  exact mem_closedBall_zero_iff.mpr hw

/-- For sites not on one line, a nonempty lobe and ‖w‖ ≤ 1/3, the inverse at w lies in the
closure of the lobe. -/
theorem inverse_mem (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 3) : inverse s w ∈ closure (Disc.lobe (Disc.copy s)) :=
  Function.invFunOn_mem (mem_image line ne hw)

/-- For sites not on one line, a nonempty lobe and ‖w‖ ≤ 1/3, the map takes the inverse at w
to w. -/
theorem map_inverse (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 3) : Disc.map (Disc.copy s) (inverse s w) = w :=
  Function.invFunOn_eq (mem_image line ne hw)

/-- For sites not on one line and a point x of the closure of the lobe, the inverse at the
image of x is x. -/
theorem inverse_map (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ closure (Disc.lobe (Disc.copy s))) :
    inverse s (Disc.map (Disc.copy s) x) = x :=
  (injOn_closure line).leftInvOn_invFunOn hx

/-- For sites not on one line and a nonempty lobe, the inverse is continuous on the closed disc
of radius 1/3. -/
theorem inverse_continuousOn (line : ¬Collinear ℝ (Set.range s))
    (ne : (Disc.lobe (Disc.copy s)).Nonempty) :
    ContinuousOn (inverse s) (Metric.closedBall 0 (1 / 3)) := by
  rw [← image_closure line ne]
  refine continuousOn_iff_isClosed.mpr fun C hC => ?_
  refine ⟨Disc.map (Disc.copy s) '' (C ∩ closure (Disc.lobe (Disc.copy s))),
    (((Disc.lobe_compact (Disc.area_copy line)).inter_left hC).image_of_continuousOn
      ((continuousOn_closure line).mono inter_subset_right)).isClosed,?_⟩
  ext w
  simp only [mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨hC,hw⟩
    obtain ⟨y,hy,rfl⟩ := hw
    exact ⟨⟨y,⟨by rwa [inverse_map line hy] at hC,hy⟩,rfl⟩,y,hy,rfl⟩
  · rintro ⟨⟨y,hy,rfl⟩,-⟩
    exact ⟨by rw [inverse_map line hy.2]; exact hy.1,y,hy.2,rfl⟩

/-- For sites not on one line and a nonempty lobe, the loop at ψ is the inverse at e^{iψ}/3. -/
theorem loop_eq (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (ψ : ℝ) : Disc.loop (Disc.copy s) ψ =
      inverse s (((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) := by
  have m := Disc.loop_mem (Disc.area_copy line) ne ψ
  have k : Disc.loop (Disc.copy s) ψ ∈ closure (Disc.lobe (Disc.copy s)) := by
    rw [Disc.lobe_closure (Disc.area_copy line)]
    exact ⟨m.1,m.2.le⟩
  rw [← map_loop line ne ψ,inverse_map line k]

end

end Max.Hypotheses.PolyMax.Offplane.Lobe
