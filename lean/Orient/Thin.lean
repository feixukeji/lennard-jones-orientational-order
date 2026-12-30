import Orient.Thin.MarkedSum
import Orient.Thin.Grid

/-! Priority thinning and the remaining analytic estimate for the
logarithm of the rejected-particle partition function. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped ENNReal
namespace Orient
open Thin

theorem thinningCoupling (w : Window) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
      ∀ β, 1 ≤ β → ∀ μ ∈ Icc w.lo w.hi, ∀ V : Config → ℝ, PlaneRegular η V →
      let U := correction w β μ η V
      Regular η 5 U ∧
      (∀ q X, U q X = U q (X.image fun a => (a.1,∅))) ∧
      ∀ p : Period, 5 ≤ p.L →
      (∀ X, separated (some p) η X → 0 ≤ U (some p) X ∧
        U (some p) X ≤ X.card * ballVol η * Real.exp (-2*β)) ∧
      ∃ J : Measure (Config × Config),
        J.map Prod.fst = p.raw w.m w.n β μ ∧ J.map Prod.snd = thinned w β μ η p U ∧
        (∀ᵐ z ∂J, z.2.val ⊆ z.1.val) ∧
        (∀ᵐ z ∂J, separated (some p) η (plain z.2 p)) ∧
        (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
          ENNReal.ofReal (p.area * Real.exp (-β)) * J univ := by
  obtain ⟨η₀,h₀,h₁,hr⟩ := repulsion w
  refine ⟨η₀,h₀,fun η hη hη' β hb μ hμ V hV =>
    ⟨regular w (by linarith) hη (hη'.trans h₁) μ le_rfl hV,
      correction_bits w β μ η V,fun p hp => ?_⟩⟩
  have h : Repels w η := fun ht ht' => hr ht (ht'.trans hη')
  exact ⟨fun _ hx => correction_bound w h (by linarith : 4 < p.L) (by linarith)
      hμ.2 hη (hη'.trans h₁) V hx,
    joint w β μ η p,coupling w β μ η p h (by linarith) hb hμ.2 hη (hη'.trans h₁) V⟩

theorem thinningFirst (w : Window) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ β, 4 ≤ β → ∀ μ ∈ Icc w.lo w.hi,
      let U := canonical w β μ η
      Regular η 5 U ∧ opBound η 5 U 1 (C * Real.exp (-β)) true ∧
      (∀ q X, U q X = U q (X.image fun a => (a.1,∅))) ∧
      ∀ p : Period, 5 ≤ p.L → ∃ J : Measure (Config × Config),
        J.map Prod.fst = p.raw w.m w.n β μ ∧ J.map Prod.snd = thinned w β μ η p U ∧
        (∀ᵐ z ∂J, z.2.val ⊆ z.1.val) ∧
        (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
          ENNReal.ofReal (p.area * Real.exp (-β)) * J univ := by
  obtain ⟨η₁,h₁,hcouple⟩ := thinningCoupling w
  obtain ⟨η₂,h₂,hfirst⟩ := periodic_first w
  obtain ⟨η₃,M,h₃,hready⟩ := regime_exists w
  refine ⟨min η₁ (min η₂ η₃),lt_min h₁ (lt_min h₂ h₃),fun η hη hη' => ?_⟩
  obtain ⟨he₂,he₃⟩ := le_min_iff.mp (le_min_iff.mp hη').2
  obtain ⟨C,hC,hb⟩ := hfirst η hη he₂
  refine ⟨C,hC,fun β hβ μ hμ => ?_⟩
  have h : Ready w β μ η M := hready hη he₃ (by linarith) hμ.2
  let V := plane w β μ η
  have hV : PlaneRegular η V := h.plane_regular
  obtain ⟨hr,hi,hj⟩ := hcouple η hη (le_min_iff.mp hη').1 β (by linarith) μ hμ V hV
  have hop := plane_bound_of_tendsto (by decide : 1 ≤ 6) hr
    (fun {_} σ {_} hx => h.plane_sector_limit σ hx) (hb β hβ μ hμ V)
  refine ⟨hr,hop,hi,fun p hp => ?_⟩
  obtain ⟨J,hf,hs,ha,_,hm⟩ := (hj p hp).2
  exact ⟨J,hf,hs,ha,hm⟩

end Orient
