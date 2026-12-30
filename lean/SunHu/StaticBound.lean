import SunHu.StaticTest
import SunHu.Extraction

/-! Squared relative length intensity in a stationary gas. The box and
thermodynamic limits both refer to the original DLR specification. -/
open LJ LJ.Low LJ.Local LJ.LowStatement MeasureTheory Filter Topology Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Thermal

variable {p : Powers} {P : Measure Config} {β μ q C : ℝ}

theorem side_limit (l : ℝ) : Tendsto (side l) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem pressure_limit (A : Pairs p) (bp : 0 < β) (μ : ℝ) :
    Tendsto (fun L => lX p.m p.n β μ (L-3)/L^2) atTop (𝓝 (β*pressure p.m p.n β μ)) := by
  have e : Tendsto (fun L : ℝ => (L-3)/L) atTop (𝓝 1) := by
    have u := (tendsto_inv_atTop_zero.const_mul (3:ℝ)).const_sub 1
    rw [mul_zero,sub_zero] at u
    apply u.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L h
    field_simp
  have v := ((((Ref.lX_rate p.n_gt p.hm bp A.ground_bound μ).comp
    (tendsto_atTop_add_const_right _ (-3) tendsto_id)).const_mul β).mul (e.pow 2))
  rw [one_pow,mul_one] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (3:ℝ)] with L h
  have a : 0 < L := by linarith
  have b : 0 < L-3 := by linarith
  simp only [Function.comp_apply,id_eq,←sub_eq_add_neg]
  field_simp

theorem per_area {l : ℝ} {A B : ℝ} (d : Pairs p) (bp : 0 < β) (μ K : ℝ)
    (h : ∀ᶠ s : ℕ in atTop,
      let L := side l s
      A*(s:ℝ)^2 + lX p.m p.n β μ (L-3) ≤ B*L^2+K*(GB.wL p.n L*L^2+4*(L*√L))) :
    A + β*pressure p.m p.n β μ ≤ B := by
  have t := side_limit l
  have f : Tendsto (fun s : ℕ => (s:ℝ)/side l s) atTop (𝓝 1) := by
    have v := (((tendsto_inv_atTop_zero.comp t).const_mul (2*margin l))).const_sub 1
    rw [mul_zero,sub_zero] at v
    apply v.congr'
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with s a
    change 1-2*margin l*(side l s)⁻¹ = (s:ℝ)/side l s
    field_simp
    unfold side
    ring
  have u := ((f.pow 2).const_mul A).add ((pressure_limit d bp μ).comp t)
  have v := (((GB.attr_rate p.n_gt).comp t).const_mul K).const_add B
  rw [one_pow,mul_one] at u
  rw [mul_zero,add_zero] at v
  apply le_of_tendsto_of_tendsto u v
  filter_upwards [h,t.eventually (eventually_gt_atTop 0)] with s m a
  simp only [Function.comp_apply]
  dsimp only at m
  field_simp
  linarith

theorem specification (A : Pairs p) (e : Estimate p β μ C)
    (g : GibbsState p.m p.n β μ P) (st : Stationary P) (bp : 0 < β)
    (b : 0 ≤ q) (sm : q ≤ 1/50) :
    (∫ X, strain (p.spacing μ) q X ∂P) ≤ ((2*C+1)/price A)/β := by
  obtain ⟨D,dp,hD⟩ := GB.V_ge p.n_gt p.hm
  obtain ⟨K,k,h⟩ := GB.attr_small p.n_gt p.hm g st bp dp
  let t := p.reference μ
  let l := p.spacing μ
  have tp : 0 < t := by
    unfold t Powers.reference
    split
    · next h => exact zero_lt_one.trans (p.reference_unique h).choose_spec.1.1
    · exact one_pos
  let a := β*price A
  have ap : 0 < a := mul_pos bp (price_pos A)
  have key : a*(∫ X, strain l q X ∂P) + β*pressure p.m p.n β μ ≤ C+e.Z+1 := by
    apply per_area (l:=l) A bp μ (β*K)
    filter_upwards [(side_limit l).eventually e.energy,(side_limit l).eventually e.upper,
      (side_limit l).eventually (eventually_gt_atTop 0)] with s energy upper pos
    let L := side l s
    have lp : 0 < L := pos
    obtain ⟨i,r⟩ := block_mean g st bp l b s
    have u := GB.wL_pos p.n L
    have v := dlr_test A g bp dp hD lp
      (f:=fun X => a*block l q s X) (measurable_const.mul (block_meas l q s))
      (i.const_mul a) (fun _ => mul_nonneg ap.le (block_nn _ _ _ _))
      (W:=fun j x => log β*j-β/8*U p t x) (C:=C*L^2) upper
      (Z:=(e.Z+1)*L^2) (fun S j x inj m => by
        have m₁ : ∀ i, x i ∈ squareBox L := by
          intro i v
          have w : 0 ≤ x i v ∧ x i v < 0+L := m i v
          exact ⟨w.1,by linarith [w.2]⟩
        apply le_trans _ (energy j x inj m₁)
        apply add_le_add_right
        have w := mul_le_mul_of_nonneg_left (charge A tp b sm inj s S) bp.le
        rw [←mul_assoc,←mul_div_assoc,mul_div_right_comm] at w
        exact w) (by positivity) (h L lp.le)
    rw [integral_const_mul,r] at v
    change a*(∫ X, strain l q X ∂P)*(s:ℝ)^2 + lX p.m p.n β μ (L-3) ≤
      (C+e.Z+1)*L^2+β*K*(GB.wL p.n L*L^2+4*(L*√L))
    linarith
  rw [le_div_iff₀ bp,le_div_iff₀ (price_pos A)]
  unfold a l at key
  linarith [e.free]

theorem static (A : Pairs p) {lo hi : ℝ} (e : p.e < lo) (ord : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ μ ∈ Set.Icc lo hi,
      ∀ q ∈ Set.Icc (0:ℝ) (1/50), StaticBound p q β μ C := by
  obtain ⟨C,c,t⟩ := estimates A e ord
  refine ⟨(2*C+1)/price A,div_pos (by positivity) (price_pos A),?_⟩
  filter_upwards [t,eventually_gt_atTop 0] with β f bp μ m q b P g st
  exact specification A (f μ m).some g st bp b.1 b.2

end SunHu.Thermal
