import Order.ActivityControl
import Orient.Thin

/-! Tree weights for the priority thinning, with seven operations on a
period and six on the plane. -/
noncomputable section
open MeasureTheory Filter Topology LJ LJ.Local Set
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

theorem pointwise_exists (w : Window) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
      ∃ C : ℝ, 0 < C ∧ Pointwise w η C := by
  obtain ⟨B,D,h⟩ := constants w
  obtain ⟨η₀,h₀,controls⟩ := activity_control w
    (M := B+D+1) (by linarith [h.hB,h.hD])
  refine ⟨η₀,h₀,fun η he hs => ?_⟩
  obtain ⟨C,hC,hc⟩ := controls η he hs
  refine ⟨C,hC,?_⟩
  intro p hp β μ hb hm k x L hd hl n y hi hy A
  let F := fun m (i : Fin (n+1)) (t : Fin k ⊕ Fin (n+1) → Fin (m+1)) z U =>
    activity w β η p z U y i t
  let G := fun m => tensor (gasWeight w β μ p y) 0 (F m)
  have lim : Tendsto (fun m => delta L (G m) x A) atTop (𝓝 (delta L (rootedFn w β μ η p y) x A)) := by
    refine delta_tendsto fun z hz U => ?_
    have inj := (separated_nearby he (hd.2 z hz)).self_of_nhds
    exact rooted_limit (a := 0) (B := Finset.univ.erase 0)
      (f := approx w β μ η p z U y) (g := weights w β μ η p z U y)
      fun T _ => approx_limit w β μ η U inj hi hy T
  apply le_of_tendsto lim.abs
  refine Eventually.of_forall fun m => ?_
  let W := forestSum (kernel6 p y) {0} (Finset.univ.erase 0)
  have bound : TensorBound (support (1/2) p x y) (gasWeight w β μ p y) 0
      (Real.exp ((B+D)*β)^(Finset.univ : Finset (Fin (n+1))).card * W) (Fin (m+1)) := by
    intro f b r s l
    exact h.bound hp (by linarith) hm le_rfl hi hy r s l (Finset.mem_univ _)
  have u := tensor_bound (x := x) (A := A) (L := L) (F := F m)
    (d := fun i => reach p y (x i)) (b := fun _ => C * Real.exp (-(B+D+1)*β))
    bound (fun _ => reach_pos _ _ _) (fun _ => by positivity)
    (fun i => hc hp hb hd hl y hy i A)
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at u
  refine u.trans_eq ?_
  have e : (C * Real.exp (-(B+D+1)*β))^(n+1) * Real.exp ((B+D)*β)^(n+1) =
      (C * Real.exp (-β))^(n+1) := by
    rw [← mul_pow,mul_assoc,← Real.exp_add,show -(B+D+1)*β+(B+D)*β = -β by ring]
  rw [← e]
  unfold payment marked W
  ac_rfl

end Orient.Thin.Cluster

namespace Orient.Thin
open scoped ContDiff

theorem Ready.plane_faces {w : Window} {β μ η M : ℝ} (h : Ready w β μ η M)
    {k : ℕ} (σ : Fin k → Bits) {x : Args k} (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖)
    (A : Finset (Fin k)) :
    ContDiffAt ℝ ∞ (fun y => sector none (canonical w β μ η) σ y A) x := by
  have hc : ContDiff ℝ ∞ (fun z : Args k => z ∘ restrictIdx A) :=
    contDiff_pi.mpr fun i => contDiff_apply _ _ _
  have hh := h.plane_smooth (x := x ∘ restrictIdx A) fun i j hij =>
    hx _ _ (fun e => hij (restrict_inj A e))
  have e (y : Args k) : sector none (canonical w β μ η) σ y A =
      Real.log (freePart w β μ η (population (y ∘ restrictIdx A))).toReal := by
    rw [← restrict_full_sector none _ _ _ A,sector,canonical,correction,points_conf,
      Finset.image_image,plane_conf]
    rfl
  simp_rw [e]
  exact hh.comp (f := fun z : Args k => z ∘ restrictIdx A) x hc.contDiffAt

end Orient.Thin

namespace Orient
open Thin Thin.Cluster

/-- Lemma 2.1: the two marginals, deletion cost and exponential mixed bounds. -/
theorem thinning_trees (w : Window) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∀ μ ∈ Icc w.lo w.hi,
      let U := canonical w β μ η
      Regular η 5 U ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 7 → opBound η 5 U r (C * Real.exp (-β)) true) ∧
      (∀ q X, U q X = U q (X.image fun a => (a.1,∅))) ∧
      ∀ p : Period, 5 ≤ p.L → ∃ J : Measure (Config × Config),
        J.map Prod.fst = p.raw w.m w.n β μ ∧ J.map Prod.snd = thinned w β μ η p U ∧
        (∀ᵐ z ∂J, z.2.val ⊆ z.1.val) ∧
        (∀ᵐ z ∂J, separated (some p) η (plain z.2 p)) ∧
        (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
          ENNReal.ofReal (p.area * Real.exp (-β)) * J univ := by
  obtain ⟨η₁,h₁,cpl⟩ := thinningCoupling w
  obtain ⟨η₂,M,h₂,ready⟩ := regime_exists w
  obtain ⟨η₃,h₃,suit⟩ := suitable_exists w
  obtain ⟨η₄,h₄,hp⟩ := pointwise_exists w
  refine ⟨min (min η₁ η₂) (min η₃ η₄),by positivity,?_⟩
  intro η he hη
  obtain ⟨l,r⟩ := le_min_iff.mp hη
  obtain ⟨a,b⟩ := le_min_iff.mp l
  obtain ⟨d,e⟩ := le_min_iff.mp r
  obtain ⟨C,hC,point⟩ := hp η he e
  obtain ⟨β₁,_,ratio⟩ := ratio_small
  have t : Tendsto (fun β : ℝ => growth C * Real.exp (-β)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (growth C)
  obtain ⟨β₂,big⟩ := eventually_atTop.mp
    (t.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  have hg := growth_pos hC
  refine ⟨2*growth C,max 8 (max β₁ β₂),by positivity,lt_max_of_lt_left (by norm_num),?_⟩
  intro β hβ μ hμ
  obtain ⟨hb,h⟩ := max_le_iff.mp hβ
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp h
  have ok : Ready w β μ η M := ready he b (by linarith) hμ.2
  obtain ⟨reg,bits,coupling⟩ := cpl η he a β (by linarith) μ hμ (plane w β μ η)
    ok.plane_regular
  refine ⟨reg,?_,bits,fun p h => ?_⟩
  · intro j hj hj'
    have op := periodic_ops (suit η he d) hC point hb (ratio β hb₁)
      (big β hb₂) hμ.2 hj hj'
    exact plane_bound_smooth hj' reg
      (fun {_} σ {_} hx A => (ok.plane_faces σ hx A).of_le (by simp))
      (fun {_} σ {_} hx => ok.plane_sector_limit σ hx) op
  · obtain ⟨J,hJ⟩ := (coupling p h).2
    exact ⟨J,hJ⟩

end Orient
