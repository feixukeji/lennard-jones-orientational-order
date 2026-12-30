import Orient.Couple.Curvature

/-! A polynomial second variation. Strict slack on the diagonal allows
compactness to handle all chords at once. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {K f D : Vec d → ℝ}

def tilt (f D : Vec d → ℝ) (t : ℝ) (x : Vec d) :=
  1 + t * f x + t^2 * D x

private def quad (f D : Vec d → ℝ) (t : ℝ) (x y : Vec d) :=
  D x + D y - f x * f y + t * (f x * D y - D x * f y) + t^2 * D x * D y

private theorem local_product (hk : SmoothEnergy K) (hf : ContDiff ℝ 1 f)
    (hc : Continuous D) {G : Vec d × Vec d → ℝ} (hG : Continuous G)
    (hd : ∀ x y v, (fderiv ℝ f x v)^2 ≤ G (x,y) * Hess K y v)
    (hslack : ∀ x, 2 * D x + max 0 (G (x,x)) < f x ^ 2) (x y : Vec d) :
    ∀ᶠ z : ℝ × Vec d × Vec d in 𝓝 (0,x,y),
      tilt f D z.1 z.2.1 * tilt f D (-z.1) z.2.2 ≤ 1 + gap K z.2.1 z.2.2 := by
  have hf' := hf.continuous
  have hk' := hk.1.continuous
  by_cases hxy : x = y
  · subst y
    let P := fun (z : ℝ × Vec d × Vec d) (u : ℝ × ℝ) =>
      quad f D z.1 z.2.1 z.2.2 +
        max 0 (G (chord z.2.1 z.2.2 u.1, chord z.2.1 z.2.2 u.2)) < 0
    have he : ∀ᶠ z in 𝓝 ((0:ℝ),x,x), ∀ u ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, P z u := by
      apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      intro u _
      unfold P quad chord
      apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      simp only [sub_self, smul_zero, add_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      linarith [hslack x]
    filter_upwards [he] with ⟨t,x,y⟩ ht
    obtain ⟨u,hu,h⟩ := chord_bound hk hf hd x y
    have hl := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (ht u hu).le
    dsimp only [tilt]
    dsimp only [quad] at hl
    linarith only [hl, h t]
  · apply Eventually.mono (ContinuousAt.eventually_lt (f := fun z : ℝ × Vec d × Vec d =>
      tilt f D z.1 z.2.1 * tilt f D (-z.1) z.2.2)
      (g := fun z => 1 + gap K z.2.1 z.2.2)
      (by unfold tilt; fun_prop) (by unfold gap; fun_prop) ?_) (fun _ h => h.le)
    simpa [tilt] using gap_pos hk hxy

theorem tilt_product (hk : SmoothEnergy K) (hf : ContDiff ℝ 1 f)
    (hc : Continuous D) {G : Vec d × Vec d → ℝ} (hG : Continuous G)
    (hd : ∀ x y v, (fderiv ℝ f x v)^2 ≤ G (x,y) * Hess K y v)
    (hslack : ∀ x, 2 * D x + max 0 (G (x,x)) < f x ^ 2)
    {S : Set (Vec d)} (hS : IsCompact S) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ S ×ˢ S,
      tilt f D t z.1 * tilt f D (-t) z.2 ≤ Real.exp (gap K z.1 z.2) := by
  apply (hS.prod hS).eventually_forall_of_forall_eventually
  rintro ⟨x,y⟩ _
  filter_upwards [local_product hk hf hc hG hd hslack x y] with z hz
  exact hz.trans (by rw [add_comm]; exact Real.add_one_le_exp _)

theorem tilt_pos (hf : Continuous f) (hc : Continuous D) {S : Set (Vec d)} (hS : IsCompact S) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ S, 1/2 ≤ tilt f D t x := by
  apply hS.eventually_forall_of_forall_eventually
  intro x _
  have ht : Continuous fun z : ℝ × Vec d => tilt f D z.1 z.2 := by unfold tilt; fun_prop
  exact (ht.continuousAt.eventually (lt_mem_nhds (show (1:ℝ)/2 < tilt f D 0 x by
    norm_num [tilt]))).mono fun _ h => h.le

end Orient.Couple
