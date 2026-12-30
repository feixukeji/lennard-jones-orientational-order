import SunHu.Statement

/-! The selection argument at the end of §9. It applies to the concrete
Gibbs specification, without assuming an extremal decomposition. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace SunHu

variable {p : Powers} {q β μ K c : ℝ} {P : Measure Config}

theorem choose_phase (g : GibbsState p.m p.n β μ P) (ts : TailStationary P)
    (hb : 0 < β) (hc : 0 < c) (hk : 0 < K) (scale : 8*K/c ≤ β)
    (rho : c ≤ ∫ X, N X ∂P) (a : BlockEstimate P (p.spacing μ) q (K/β)) :
    OrderAt p q β μ (8*K/c) ((c/2)^2) := by
  let F := h (p.spacing μ) q
  let H := P[F | tail]
  let D := P[N | tail]
  let u := 4*K/c/β
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    apply (div_le_iff₀ hb).mpr
    rw [one_mul]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) hc.le) scale
  have hu2 : 8*K/c/β = 2*u := by unfold u; ring
  let := g.prob
  have hn := count_L2 (p:=p) g ⟨g.prob,ts.shift⟩ hb
  have hf : MemLp F 2 P :=
    hn.mono' (meas_h _ _).aestronglyMeasurable (ae_of_all _ (norm_h _ _))
  have hni := hn.integrable (by norm_num)
  have hfi := hf.integrable (by norm_num)
  have de : (∫ x, D x ∂P) = ∫ x, N x ∂P := integral_condExp tail_le
  have hd : ∀ᵐ x ∂P, ‖H x‖ ≤ D x := dom_tail hfi hni (norm_h _ _)
  have tiny : (∫ x, D x ∂P) - (∫ x, ‖H x‖ ∂P) < u*(c/2) := by
    rw [de]
    have h := (norm_of_avg ts hf (local_h _ _)).const_sub (∫ X, N X ∂P)
    apply lt_of_le_of_lt (le_of_tendsto h a)
    unfold u
    field_simp
    linarith
  obtain ⟨z,hz⟩ := sector_exists (H:=H) (D:=D) integrable_condExp integrable_condExp
    (rho.trans de.ge) hu hu1 hc hd tiny
  let B := sector H D c u z
  have mb : MeasurableSet[tail] B :=
    sector_meas stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable _ _ _
  let Q := given P B
  have gQ : GibbsState p.m p.n β μ Q := conditioned g mb hz
  let : IsProbabilityMeasure Q := gQ.prob
  have tsQ : TailStationary Q := ts.given mb
  have k := count_L2 (p:=p) gQ ⟨gQ.prob,tsQ.shift⟩ hb
  have l : MemLp F 2 Q := k.mono' (meas_h _ _).aestronglyMeasurable (ae_of_all _ (norm_h _ _))
  have evt : ∀ᵐ x ∂Q, x ∈ sector Q[F | tail] Q[N | tail] c u z := by
    have b : ∀ᵐ x ∂Q, x ∈ B := given_ae mb (ae_of_all _ fun _ h => h)
    filter_upwards [b,given_condExp mb hz hfi,given_condExp mb hz hni] with x hx h₁ h₂
    change c/2 ≤ _ ∧ _ < _
    rw [←h₁,←h₂]
    exact hx
  obtain ⟨r,one,bulk⟩ := project_bound (P:=Q) integrable_condExp integrable_condExp evt
  rw [integral_condExp tail_le] at r
  rw [integral_condExp tail_le,integral_condExp tail_le] at one
  have rp : 0 < ∫ x, N x ∂Q := (half_pos hc).trans_le r
  refine ⟨Q,gQ,⟨gQ.prob,tsQ.shift⟩,mass Q F,mass Q countC,corr_limit tsQ l (local_h _ _),
    number_limit tsQ k,?_⟩
  have cd : (c/2)^2 ≤ mass Q countC := by
    rw [number_mass k]
    have e := integral_mono_ae (integrable_const ((c/2)^2)) (D_square k)
      (bulk.mono fun x hx => pow_le_pow_left₀ (half_pos hc).le hx.1 2)
    simpa using e
  have cp : 0 < mass Q countC := lt_of_lt_of_le (by positivity) cd
  refine ⟨cd,(le_div_iff₀ cp).mpr ?_,(div_le_iff₀ cp).mpr ?_,rp,(le_div_iff₀ rp).mpr ?_⟩
  · rw [hu2,number_mass k,←integral_const_mul]
    apply integral_mono_ae ((D_square k).const_mul _) (mass_sq _ l)
    filter_upwards [bulk] with x hx
    have pp := (half_pos hc).le.trans hx.1
    apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hu1) pp) hx.2 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (sq_nonneg _)
  · rw [number_mass k,one_mul]
    apply integral_mono_ae (mass_sq _ l) (D_square k)
    filter_upwards [dom_tail (l.integrable (by norm_num)) (k.integrable (by norm_num))
      (norm_h _ _)] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  · rw [hu2]
    apply le_trans _ one
    exact mul_le_mul_of_nonneg_right (by linarith) rp.le

theorem from_blocks {lo hi : ℝ} (data : BlockInput p lo hi q) :
    InRange p lo hi q := by
  obtain ⟨K,c,β₀,hK,hc,hβ,data⟩ := data
  refine ⟨8*K/c,(c/2)^2,max β₀ (8*K/c),by positivity,by positivity,by positivity,?_⟩
  intro β h μ hμ
  obtain ⟨P,hg,ts,ρ,blk⟩ := data β (le_max_left _ _ |>.trans h) μ hμ
  exact choose_phase hg ts (by linarith [le_max_left β₀ (8*K/c)]) hc hK
    ((le_max_right _ _).trans h) ρ blk

theorem theorem11_of_blocks
    (input : ∀ (p : Powers) (lo hi : ℝ), p.e < lo → lo ≤ hi →
      ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q ∈ Set.Ioc (0:ℝ) q₀, BlockInput p lo hi q) :
    Theorem11 := by
  intro p lo hi gap ord
  obtain ⟨q₀,hq,solve⟩ := input p lo hi gap ord
  exact ⟨q₀,hq,fun q h => from_blocks (solve q h)⟩

end SunHu
