import Orient.Vib.Whiten

/-! The comparison with the conditional mean holds for every relative
period. In particular the cutoffs in the physical Taylor expansion are
identically one on the record. -/
noncomputable section
open LJ MeasureTheory Filter Topology Orient.Concrete
namespace Orient.Vib
variable {b : Record} {p : Period} {Q : Measure b.Space} {ε : ℝ}

lemma mean_pos [IsProbabilityMeasure Q] (i : Fin b.fixed ⊕ Fin b.free) (hi : Integrable id Q) :
    Integrable (fun x => b.pos x i) Q ∧
      (∫ x, b.pos x i ∂Q) = b.pos (∫ x, x ∂Q) i := by
  cases i with
  | inl i => simp [Record.pos]
  | inr i =>
    let L : b.Space →L[ℝ] Plane := ContinuousLinearMap.proj i
    exact ⟨L.integrable_comp hi,L.integral_comp_comm hi⟩

theorem relative_mean [IsProbabilityMeasure Q] (hi : Integrable id Q)
    (h : ∀ᵐ x ∂Q, b.rel p ε b.lift x) : b.rel p ε b.lift (∫ x, x ∂Q) := by
  intro i j v
  have a := mean_pos (b := b) i hi
  have c := mean_pos (b := b) j hi
  have e := norm_integral_le_of_norm_le_const (μ := Q)
    (f := fun x => b.pos x i - b.pos b.lift i - (b.pos x j - b.pos b.lift j))
    (h.mono fun _ hx => hx i j v)
  have u : Integrable (fun x => b.pos x i-b.pos b.lift i) Q := a.1.sub (integrable_const _)
  have w : Integrable (fun x => b.pos x j-b.pos b.lift j) Q := c.1.sub (integrable_const _)
  rw [integral_sub u w,
    integral_sub a.1 (integrable_const _),integral_sub c.1 (integrable_const _),a.2,c.2] at e
  simpa using e

lemma relative_reverse {x y : b.Space} (hx : b.rel p ε b.lift x) (hy : b.rel p ε b.lift y)
    (pos : 0 ≤ ε) (lt : ε < 1) : b.rel p (2*ε/(1-ε)) y x := by
  intro i j v
  let z := b.pos b.lift i - b.pos b.lift j + p.shift v
  let w := b.pos y i - b.pos y j + p.shift v
  let d (u : b.Space) := (b.pos u i-b.pos b.lift i)-(b.pos u j-b.pos b.lift j)
  have e : ‖z‖ ≤ ‖w‖ + ‖d y‖ := by
    have a : z = w-d y := by unfold w d z; abel
    conv_lhs => rw [a]
    exact norm_sub_le _ _
  have u : ‖d x‖ ≤ ε*‖z‖ := hx i j v
  have t : ‖d y‖ ≤ ε*‖z‖ := hy i j v
  have r : ‖z‖ ≤ ‖w‖/(1-ε) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have s := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2*ε)
  rw [show (b.pos x i-b.pos y i)-(b.pos x j-b.pos y j) = d x-d y by unfold d; abel]
  refine (norm_sub_le _ _).trans ?_
  change _ ≤ 2*ε/(1-ε)*‖w‖
  rw [div_mul_eq_mul_div]
  rw [← mul_div_assoc] at s
  linarith

lemma record_relative {r : Run} {B : Book} {j : ℕ} {γ : ℝ}
    (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (hb : b.lift ∈ B.piece r γ j p b) (hQ : OnPiece B r γ j p b Q)
    (pos : 0 ≤ r.a.ε) (lt : r.a.ε < 1) :
    ∀ x ∈ B.piece r γ j p b, b.rel p (2*r.a.ε/(1-r.a.ε)) (∫ x, x ∂Q) x := by
  obtain ⟨X,hX,e⟩ := hb
  change B.encode γ j p X = b at e
  have g := (enc γ hγ hγ' p).2 X hX
  rw [e] at g
  obtain ⟨_,_,_,_,_,_,_,_,w,_⟩ := g
  have := hQ.1
  have hy := relative_mean hQ.2.1 (hQ.2.2.mono w)
  exact fun x hx => relative_reverse (w x hx) hy pos lt

lemma full_cap {a : Params} {q z : Plane} (hβ : 0 < a.β) (ht : 0 < a.pairTol) (hz : z ≠ 0)
    (h : ‖q‖ ≤ a.pairTol*‖z‖) :
    cap (a.pairTol * Real.sqrt a.β * ‖z‖) ‖Real.sqrt a.β • q‖ = 1 := by
  have nz := norm_pos_iff.mpr hz
  apply fall_one (by linarith [show 0 < a.pairTol*Real.sqrt a.β*‖z‖ by positivity])
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg a.β)]

lemma full_shield {a : Params} {z q : Patch} (V : Finset Lattice) (hβ : 0 < a.β)
    (ht : 0 < a.pairTol) (sep : Apart 0 z (insert 0 V))
    (h : ∀ i ∈ insert 0 V, ∀ j ∈ insert 0 V, ‖q i-q j‖ ≤ a.pairTol*‖z i-z j‖) :
    shield a V z (Real.sqrt a.β • q) = 1 := by
  rw [shield,Finset.prod_eq_one,Real.sqrt_one]
  intro i hi
  apply Finset.prod_eq_one
  intro j hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
  exact full_cap hβ ht (norm_pos_iff.mp (sep i hi j hj ne.symm)) (h i hi j hj)

theorem full_pair {a : Params} {z q : Plane} (hβ : 0 < a.β) (ht : 0 < a.pairTol) (hz : z ≠ 0)
    (h : ‖q‖ ≤ a.pairTol*‖z‖) :
    pair a z (Real.sqrt a.β • q) =
      a.β*(Gen.V a.w.m a.w.n ‖z+q‖ - Gen.V a.w.m a.w.n ‖z‖ -
        (Real.sqrt a.β)⁻¹*deriv
          (fun t : ℝ => Gen.V a.w.m a.w.n ‖z+t • Real.sqrt a.β • q‖) 0) := by
  simp only [pair,full_cap hβ ht hz h,inv_smul_smul₀ (Real.sqrt_pos.mpr hβ).ne',
    zero_smul,add_zero,one_mul]
  ring

end Orient.Vib
