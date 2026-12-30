import Orient.Rec.Packing

/-! Relative displacements pass to arbitrary conditional means. -/
noncomputable section
open LJ MeasureTheory Set Orient.Rec
open scoped Classical
namespace Orient.Record

abbrev Label (b : Record) := Fin b.fixed ⊕ Fin b.free

variable {p : Period} {b : Record} {ε η : ℝ} {x y : b.Space}

theorem rel_mean {Q : Measure b.Space} [IsProbabilityMeasure Q]
    (hi : Integrable id Q) (h : ∀ᵐ z ∂Q, b.rel p ε x z) :
    b.rel p ε x (∫ z, z ∂Q) := by
  have integ (i : b.Label) : Integrable (fun z => b.pos z i) Q := by
    cases i with
    | inl k => exact integrable_const _
    | inr k =>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b.free => Plane) k).integrable_comp hi
  have mean (i : b.Label) : (∫ z, b.pos z i ∂Q) = b.pos (∫ z, z ∂Q) i := by
    cases i with
    | inl k => simp [pos]
    | inr k =>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b.free => Plane) k).integral_comp_comm hi
  intro i j v
  have bound := norm_integral_le_of_norm_le_const (h.mono fun _ e => e i j v)
  have diff (k) : Integrable (fun z => b.pos z k - b.pos x k) Q :=
    (integ k).sub (integrable_const _)
  rw [integral_sub (diff i) (diff j),
    integral_sub (integ i) (integrable_const _),integral_sub (integ j) (integrable_const _),
    mean,mean] at bound
  simpa using bound

theorem rel_lower (h : b.rel p ε x y) (he : ε < 1) (i j : b.Label) :
    (1-ε)*sepDist p (b.pos x i) (b.pos x j) ≤ sepDist p (b.pos y i) (b.pos y j) := by
  apply le_ciInf
  intro v
  refine (mul_le_mul_of_nonneg_left (p.sep_le _ _ v) (sub_nonneg.mpr he.le)).trans ?_
  have a := norm_sub_le (b.pos y i - b.pos y j + p.shift v)
    ((b.pos y i - b.pos x i) - (b.pos y j - b.pos x j))
  rw [show b.pos y i - b.pos y j + p.shift v -
      ((b.pos y i - b.pos x i) - (b.pos y j - b.pos x j)) =
      b.pos x i - b.pos x j + p.shift v by abel] at a
  linarith [h i j v]

theorem rel_reverse (h : b.rel p ε x y) (h₀ : 0 ≤ ε) (he : ε < 1) :
    b.rel p (ε/(1-ε)) y x := by
  intro i j v
  let w := (b.pos y i-b.pos x i)-(b.pos y j-b.pos x j)
  rw [show b.pos x i-b.pos y i-(b.pos x j-b.pos y j) = -w by unfold w; abel,norm_neg,
    div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr he)]
  have a := norm_sub_le (b.pos y i - b.pos y j + p.shift v) w
  rw [show b.pos y i-b.pos y j+p.shift v-w = b.pos x i-b.pos x j+p.shift v by unfold w; abel] at a
  have u : ‖w‖ ≤ _ := h i j v
  linarith [mul_le_mul_of_nonneg_left a h₀]

def particle (b : Record) (p : Period) (x : b.Space) (i : b.Label) : Plane × Bits :=
  (p.wrap (b.pos x i),∅)

lemma placed_eq (p : Period) (x : b.Space) :
    b.placed p x = Finset.univ.image (b.particle p x) := by
  ext a
  simp only [placed,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr i,rfl⟩
  rintro ⟨i|i,rfl⟩
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨i,rfl⟩

lemma injective_of_card (h : (b.placed p x).card = b.fixed+b.free) :
    Function.Injective (b.particle p x) := by
  rw [placed_eq] at h
  have e : (Finset.univ.image (b.particle p x)).card = (Finset.univ : Finset b.Label).card := by
    simpa [Label] using h
  exact fun _ _ eq => (Finset.card_image_iff.mp e) (Finset.mem_univ _) (Finset.mem_univ _) eq

lemma apart_of_card (h : (b.placed p x).card = b.fixed+b.free)
    (s : separated p η (b.placed p x)) : Apart p η Finset.univ (b.pos x) := by
  intro i _ j _ ne
  rw [placed_eq] at s
  have a := s (b.particle p x i) (Finset.mem_image_of_mem (b.particle p x) (Finset.mem_univ i))
    (b.particle p x j) (Finset.mem_image_of_mem (b.particle p x) (Finset.mem_univ j))
    ((injective_of_card h).ne ne)
  simpa only [particle,p.sep_wrap] using a

lemma placed_of_apart (hη : 0 < η) (h : Apart p η Finset.univ (b.pos x)) :
    separated p η (b.placed p x) ∧ (b.placed p x).card = b.fixed+b.free := by
  have e (i j : b.Label) (ne : i ≠ j) :
      η < sepDist p (b.particle p x i).1 (b.particle p x j).1 := by
    simp only [particle,p.sep_wrap]
    exact h i (Finset.mem_univ _) j (Finset.mem_univ _) ne
  rw [placed_eq]
  constructor
  · intro a ha c hc ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    exact e i j (fun h => ne (congrArg _ h))
  have hi : Function.Injective (b.particle p x) := by
    intro i j eq
    by_contra ne
    have t := e i j ne
    rw [eq,p.sep_self] at t
    exact hη.not_ge t.le
  rw [Finset.card_image_of_injective _ hi]
  simp [Label]

lemma apart_free (h : Apart p η Finset.univ (b.pos x)) : Apart p η Finset.univ x :=
  fun i _ j _ ne => h (.inr i) (Finset.mem_univ _) (.inr j) (Finset.mem_univ _)
    (fun e => ne (Sum.inr.inj e))

end Orient.Record
