import Orient.Vib.Mod.Remainder

/-! The two derivatives lost at the transition in (A.2) are paid for by
the two zero Taylor coefficients of the residual. -/
noncomputable section
open LJ Filter Topology Metric Set Orient.Concrete
namespace Orient.Vib.Mod

def bump (x : Plane) := cap 1 ‖x‖

lemma bump_smooth : ContDiff ℝ 2 bump :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (cap_smooth one_pos contDiffAt_id).of_le (by norm_num)

lemma bump_bounds : ∃ B : ℝ, 0 < B ∧ ∀ x : Plane, ‖x‖ ≤ 2 →
    |bump x| ≤ B ∧ ‖fderiv ℝ bump x‖ ≤ B ∧ ‖D₂ bump x‖ ≤ B := by
  let g := fun x => |bump x| + ‖fderiv ℝ bump x‖ + ‖D₂ bump x‖
  have a : Continuous (fun T : Plane →L[ℝ] ℝ => ‖T‖) :=
    continuous_norm (E := Plane →L[ℝ] ℝ)
  have b : Continuous (fun T : Plane →L[ℝ] Plane →L[ℝ] ℝ => ‖T‖) :=
    continuous_norm (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)
  have c : Continuous g := (bump_smooth.continuous.abs.add
    (a.comp (bump_smooth.continuous_fderiv (by norm_num)))).add
    (b.comp ((bump_smooth.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero))
  obtain ⟨B,h⟩ := (isCompact_closedBall (0:Plane) 2).bddAbove_image c.continuousOn
  refine ⟨max B 1,by positivity,fun x hx => ?_⟩
  have a : g x ≤ max B 1 :=
    (h (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx))).trans (le_max_left _ _)
  unfold g at a
  have := abs_nonneg (bump x)
  have := norm_nonneg (fderiv ℝ bump x)
  have := norm_nonneg (D₂ bump x)
  exact ⟨by linarith,by linarith,by linarith⟩

lemma bump_scale {r : ℝ} (hr : 0 < r) (x : Plane) :
    cap r ‖x‖ = bump (r⁻¹ • x) := by
  rw [bump,norm_smul,Real.norm_of_nonneg (by positivity)]
  unfold cap fall
  congr 1
  field_simp

private lemma combine {B δ r v a b c d e f : ℝ} (hr : 0 < r) (hv : 0 ≤ v)
    (hB : 0 < B) (hd : 0 < δ)
    (ha : |a| ≤ B) (hb : |b| ≤ B*(r⁻¹*v)) (hc : |c| ≤ B*(r⁻¹*v)*(r⁻¹*v))
    (h₀ : |d| ≤ δ*(2*r)*(2*r)) (h₁ : |e| ≤ δ*(2*r)*v) (h₂ : |f| ≤ δ*v*v) :
    |c*d+2*b*e+a*f| ≤ 9*B*δ*v^2 := by
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ B*(r⁻¹*v)*(r⁻¹*v)*(δ*(2*r)*(2*r)) +
        2*(B*(r⁻¹*v))*(δ*(2*r)*v) + B*(δ*v*v) := by gcongr
    _ = _ := by field_simp; ring

variable {r δ : ℝ} {F : Plane → ℝ}

def capped (F : Plane → ℝ) (r : ℝ) (x : Plane) :=
  quad (D₂ F 0) x + cap r ‖x‖ * residual F x

lemma capped_variation {B : ℝ} (hB : 0 < B)
    (hb : ∀ x : Plane, ‖x‖ ≤ 2 →
      |bump x| ≤ B ∧ ‖fderiv ℝ bump x‖ ≤ B ∧ ‖D₂ bump x‖ ≤ B)
    (hr : 0 < r) (hd : 0 < δ) (hf : ContDiffAt ℝ 2 F 0)
    (p : ∀ y, ‖y‖ ≤ 2*r → ContDiffAt ℝ 2 (residual F) y ∧ ‖D₂ (residual F) y‖ ≤ δ)
    (x v : Plane) :
    |deriv (deriv (fun t : ℝ => capped F r (x+t • v))) 0 - D₂ F 0 v v| ≤
      9*B*δ*‖v‖^2 := by
  let A := D₂ F 0
  have sym : ∀ u w, A u w = A w u := hf.isSymmSndFDerivAt (by simp)
  have sm : ContDiffAt ℝ 2 (quad A) x :=
    (A.contDiff.contDiffAt.clm_apply contDiffAt_id).div_const _
  have q := Line.along sm v
  rw [quad_hess sym] at q
  by_cases h : ‖x‖ ≤ 2*r
  · have norm (u : Plane) : ‖r⁻¹ • u‖ = r⁻¹*‖u‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    let z := r⁻¹ • x
    let w := r⁻¹ • v
    obtain ⟨h₀,h₁,h₂⟩ := hb z (by rw [norm]; exact (inv_mul_le_iff₀ hr).mpr (by linarith))
    have g := Line.along (bump_smooth.contDiffAt (x := z)) w
    have d := Line.along (p x h).1 v
    have e := (q.add (g.mul d)).second.deriv
    have eq : (fun t : ℝ => capped F r (x+t • v)) = fun t : ℝ =>
        quad A (x+t • v) + bump (z+t • w) * residual F (x+t • v) := by
      funext t
      rw [capped,bump_scale hr,smul_add,smul_comm r⁻¹ t]
    rw [eq,e,add_sub_cancel_left]
    simp only [zero_smul,add_zero]
    have b := origin_bounds (by positivity : 0 ≤ 2*r) hd.le
      (by simp [residual,quad] : residual F 0 = 0)
      (by rw [residual_deriv hf hf]; simp) p h
    apply combine hr (norm_nonneg _) hB hd h₀
    · rw [← norm]
      exact ((fderiv ℝ bump z).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    · rw [← norm]
      refine (bilinear_bound _ w w).trans ?_
      gcongr
    · exact b.2.trans (by gcongr)
    · refine ((fderiv ℝ (residual F) x).le_opNorm v).trans ?_
      exact mul_le_mul_of_nonneg_right (b.1.trans (by gcongr)) (norm_nonneg _)
    · refine (bilinear_bound _ v v).trans ?_
      gcongr
      exact (p x h).2
  have he : (fun t : ℝ => capped F r (x+t • v)) =ᶠ[𝓝 0] fun t : ℝ => quad A (x+t • v) := by
    filter_upwards [(Line.affine x v 0).continuousAt.norm.eventually
      (lt_mem_nhds (show 2*r < ‖x+(0:ℝ) • v‖ by simpa using lt_of_not_ge h))] with y hy
    rw [capped,cap,fall_zero (by linarith) (le_of_lt hy),zero_mul,add_zero]
  rw [(q.congr he).second.deriv]
  change |A v v - A v v| ≤ _
  rw [sub_self,abs_zero]
  positivity

theorem uniform_capped {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {G : P → Plane → ℝ} (c : IsCompact S)
    (h : ∀ p ∈ S, ContDiffAt ℝ 2 (Function.uncurry G) (p,0)) (hd : 0 < δ) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ p ∈ S, ∀ x v : Plane,
      |deriv (deriv (fun t : ℝ => capped (G p) r (x+t • v))) 0 - D₂ (G p) 0 v v| ≤
        δ*‖v‖^2 := by
  obtain ⟨B,hB,hb⟩ := bump_bounds
  obtain ⟨u,hu,hs⟩ := uniform_residual c h (show 0 < δ/(9*B) by positivity)
  refine ⟨u/2,by positivity,fun r hr p hp x v => ?_⟩
  have g : ContDiffAt ℝ 2 (G p) 0 := (h p hp).comp (0:Plane)
    (f := fun y => (p,y)) (contDiffAt_const.prodMk contDiffAt_id)
  exact (capped_variation hB hb hr.1 (by positivity : 0 < δ/(9*B)) g
    (fun y hy => hs p hp y (by linarith [hr.2])) x v).trans_eq
      (by rw [mul_div_cancel₀ _ (by positivity : 9*B ≠ 0)])

end Orient.Vib.Mod
