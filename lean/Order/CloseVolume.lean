import Order.Disc

noncomputable section
open LJ LJ.Local MeasureTheory Filter Topology Set
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

def DiscEstimate (w : Window) (η C β₀ : ℝ) :=
  ∀ β ≥ β₀, ∀ μ ∈ Icc w.lo w.hi, ∀ p q : Period, 32 ≤ p.L → p.L ≤ q.L →
    ∀ z : Plane, ∀ R : ℝ, 4*R < p.L → ∀ {k : ℕ} {x : Args k} {u : Step k},
      (∀ i, dist (x i) z < R-3) → Room η p x [u] → Room η q x [u] →
      ∀ σ : Fin k → Bits,
      |endpoints u (sector (some p) (canonical w β μ η) σ) x Finset.univ -
        endpoints u (sector (some q) (canonical w β μ η) σ) x Finset.univ| ≤
        C * Real.exp (-β) / p.L^4

lemma DiscEstimate.volume {w : Window} {η C D β₀ β μ M : ℝ}
    (h : DiscEstimate w η C β₀) (hc : 0 < C) (hD : C ≤ D)
    (hb : β₀ ≤ β) (hm : μ ∈ Icc w.lo w.hi) (ready : Ready w β μ η M)
    (reg : Regular η 5 (canonical w β μ η)) :
    volBound η 32 (canonical w β μ η) (D * Real.exp (-β)) := by
  intro p hp z r hr k x σ o hx sep
  -- Leave strict slack even when p.L = 32 and r = 4.
  let R := r + 7/2
  have hR : 4*R < p.L := by unfold R; linarith
  have hi (i) : dist (x i) z < R-3 := by
    unfold R; linarith [Metric.mem_closedBall.mp (hx i)]
  have hs := local_open η z R k
  have hxs : x ∈ localSet η z R k := ⟨sep,fun i => by linarith [hi i]⟩
  let U := canonical w β μ η
  have hf : SmoothOn 1 (localSet η z R k) (sector (some p) U σ) := by
    intro A
    refine hs.contDiffOn_iff.mpr fun y hy => ?_
    exact (face_smooth reg (some p) (by rintro _ e; cases e; linarith) σ
      (local_sector hy hR) A).of_le (by norm_num)
  have hg : SmoothOn 1 (localSet η z R k) (sector none U σ) := by
    intro A
    refine hs.contDiffOn_iff.mpr fun y hy => ?_
    exact (face_smooth reg none (by simp) σ hy.1 A).of_le (by norm_num)
  have hdist : ‖x o.1-z‖ ≤ r := by
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (hx _)
  have hd : 0 < 1+r-‖x o.1-z‖ := by linarith
  have hd' : 1+r-‖x o.1-z‖ ≤ p.L := by linarith [norm_nonneg (x o.1-z)]
  refine le_trans (b := C * Real.exp (-β) / p.L^4) ?_ ?_
  · rw [← mixed_sub hs hf hg [o] le_rfl hxs]
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hs x hxs
    refine mixed_of_delta hs hxs (fun A => (hf A).sub (hg A))
      (lt_min hε (by norm_num : (0:ℝ) < 1/4)) ?_
    intro L hL hsmall
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp
      (show L.length = 1 by simpa using congrArg List.length hL)
    obtain ⟨hε',hu⟩ := lt_min_iff.mp hsmall
    have near (y : Args k) (hy : ‖y-x‖ ≤ radius [u]) : y ∈ localSet η z R k :=
      hsub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hy.trans_lt hε'))
    have room (q : Period) (hq : 4*R < q.L) : Room η q x [u] :=
      ⟨hu,fun y hy => local_sector (near y hy) hq⟩
    have lim : Tendsto (fun j => delta [u] (sector (some (growing j)) U σ) x Finset.univ)
        atTop (𝓝 (delta [u] (sector none U σ) x Finset.univ)) :=
      delta_tendsto fun y hy => ready.plane_sector_limit σ (near y hy).1
    rw [delta_sub]
    refine le_of_tendsto (tendsto_const_nhds.sub lim).abs ?_
    filter_upwards [grows.eventually (eventually_ge_atTop p.L)] with j hj
    exact h β hb μ hm p (growing j) hp hj z R hR hi (room p hR)
      (room _ (hR.trans_le hj)) σ
  · exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hd 4)
      (pow_le_pow_left₀ hd.le hd' 4)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
          (pow_pos hd 4).le)

/-- The stronger conclusion for the initial, uncoloured correction.
Later increments only require order six on the plane. -/
def InitialBounds : Prop :=
  ∀ w : Window, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∃ C β₀ : ℝ, 1 ≤ C ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∀ μ ∈ Icc w.lo w.hi,
      let U := canonical w β μ η
      Regular η 32 U ∧ volBound η 32 U (C * Real.exp (-β)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 7 → opBound η 32 U j (C * Real.exp (-β)) true) ∧
      (∀ q X, U q X = U q (X.image fun a => (a.1,∅))) ∧
      ∀ p : Period, 32 ≤ p.L → ∃ J : Measure (Config × Config),
        J.map Prod.fst = p.raw w.m w.n β μ ∧ J.map Prod.snd = thinned w β μ η p U ∧
        (∀ᵐ z ∂J, z.2.val ⊆ z.1.val) ∧
        (∀ᵐ z ∂J, separated (some p) η (plain z.2 p)) ∧
        (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
          ENNReal.ofReal (p.area * Real.exp (-β)) * J univ

theorem close_volume (h : ∀ w, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ DiscEstimate w η C β₀) : InitialBounds := by
  intro w
  obtain ⟨η₁,h₁,trees⟩ := thinning_trees w
  obtain ⟨η₂,h₂,discs⟩ := h w
  obtain ⟨η₃,M,h₃,ready⟩ := regime_exists w
  refine ⟨min η₁ (min η₂ η₃),lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro η he hs
  obtain ⟨a,b⟩ := le_min_iff.mp hs
  obtain ⟨d,e⟩ := le_min_iff.mp b
  obtain ⟨C₁,β₁,_,_,ht⟩ := trees η he a
  obtain ⟨C₂,β₂,hC₂,_,hv⟩ := discs η he d
  let C := max 1 (max C₁ C₂)
  have hc : 1 ≤ C := le_max_left _ _
  have hc₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,max 1 (max β₁ β₂),hc,lt_max_of_lt_left zero_lt_one,?_⟩
  intro β hβ μ hμ
  obtain ⟨hb,hb'⟩ := max_le_iff.mp hβ
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb'
  have ok : Ready w β μ η M := ready he e hb hμ.2
  obtain ⟨reg,ops,bits,coupling⟩ := ht β hb₁ μ hμ
  have hL : (5:ℝ) ≤ 32 := by norm_num
  refine ⟨⟨reg.1,reg.2.1,fun q hq => reg.2.2 q (fun p eq => hL.trans (hq p eq))⟩,
    hv.volume hC₂ hc₂ hb₂ hμ ok reg,?_,bits,fun p hp => coupling p (hL.trans hp)⟩
  · intro r hr hr' q hq k x σ o ho
    refine (ops r hr hr' q ?_ k x σ o ho).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₁ (Real.exp_pos _).le) (tree_nonneg _ _ _))
    cases q with
    | none => rfl
    | some p => exact hL.trans hq

end Orient.Thin.Cluster
