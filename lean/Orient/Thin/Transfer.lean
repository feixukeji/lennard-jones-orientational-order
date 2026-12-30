import Orient.Thin.Mixed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Closedness of constant mixed-operation bounds under local pointwise
limits. The spatial argument of a test is allowed to move inside a ball. -/
noncomputable section
open Set Filter Topology LJ
open scoped ContDiff
namespace Orient.Thin
variable {k : ℕ} {x : Args k} {f : SectorFn k} {s : Set (Args k)} {b : ℝ}

lemma segment_test {l : List (Op k)} (hs : IsOpen s) (hf : SmoothOn (l.length+1) s f)
    (A : Finset (Fin k)) (i : Fin k) (j : Fin 2)
    (h : ∀ z ∈ s, |mixed ((i,some j)::l) f z A| ≤ b) {t : ℝ} (ht : 0 < t)
    (he : ∀ u ∈ Icc 0 t, x+u • dir i j ∈ s) :
    |mixed l (quotient (dir i j) t f) x A| ≤ b := by
  let v := dir i j
  let F := fun z => mixed l f z A
  let g := fun u : ℝ => F (x+u • v)
  have hd : DifferentiableOn ℝ F s :=
    (hf.mixed hs l (m := 1) (by omega) A).differentiableOn (by simp)
  have hg (u) (hu : u ∈ Icc 0 t) :
      HasDerivAt g (fderiv ℝ F (x+u • v) v) u :=
    line_deriv (hd.differentiableAt (hs.mem_nhds (he u hu)))
  have hg' : DifferentiableOn ℝ g (Icc 0 t) :=
    fun u hu => (hg u hu).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope g ht hg'.continuousOn (hg'.mono Ioo_subset_Icc_self)
  have hx : x ∈ s := by simpa using he 0 (left_mem_Icc.mpr ht.le)
  have hc0 := Ioo_subset_Icc_self hc
  have h1 := h _ (he c hc0)
  rw [mixed_dir,(line_zero (hd.differentiableAt (hs.mem_nhds (he c hc0))) v).deriv,
    ← (hg c hc0).deriv,hc'] at h1
  rw [mixed_quotient hs hf l (Nat.le_succ _) hx (he t (right_mem_Icc.mpr ht.le))]
  simpa only [g,F,v,zero_smul,add_zero,sub_zero] using h1

lemma test_limit {l : List (Op k)} (hs : IsOpen s) (hx : x ∈ s) (hf : SmoothOn l.length s f)
    (A : Finset (Fin k)) {F : ℕ → SectorFn k}
    (hh : ∀ᶠ n in atTop, SmoothOn l.length s (F n) ∧ ∀ z ∈ s, |mixed l (F n) z A| ≤ b)
    (hl : ∀ z ∈ s, ∀ B, Tendsto (fun n => F n z B) atTop (𝓝 (f z B))) :
    |mixed l f x A| ≤ b := by
  induction l generalizing f s F with
  | nil =>
    exact le_of_tendsto (hl x hx A).abs (hh.mono fun n hn => hn.2 x hx)
  | cons o l ih =>
    simp only [List.length_cons] at hh hf
    rcases o with ⟨i,_|j⟩
    · let d := fun (g : SectorFn k) z (B : Finset (Fin k)) => g z B - g z (B.erase i)
      have hd {g : SectorFn k} (hg : SmoothOn (l.length+1) s g) :
          SmoothOn l.length s (d g) := fun B =>
        ((hg B).sub (hg (B.erase i))).of_le (by simp)
      have e {g : SectorFn k} (hg : SmoothOn (l.length+1) s g) (z) (hz : z ∈ s) :
          mixed l (d g) z A = mixed ((i,none)::l) g z A := by
        have he : SmoothOn (l.length+1) s (fun x B => g x (B.erase i)) := fun B => hg _
        unfold d
        rw [mixed_sub hs hg he l (Nat.le_succ _) hz,mixed_erase]; rfl
      rw [← e hf x hx]
      refine ih hs hx (hd hf) (F := fun n => d (F n)) ?_ (fun z hz B =>
        (hl z hz B).sub (hl z hz (B.erase i)))
      filter_upwards [hh] with n hn
      exact ⟨hd hn.1,fun z hz => by rw [e hn.1 z hz]; exact hn.2 z hz⟩
    let v := dir i j
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
    let U := Metric.ball x (r/2)
    have hxU : x ∈ U := Metric.mem_ball_self (by positivity)
    have hU : U ⊆ s := (Metric.ball_subset_ball (by linarith : r/2 ≤ r)).trans hr'
    have hc : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    have hnb : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ U :=
      ((hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)).eventually
        ((show IsOpen U from Metric.isOpen_ball).eventually_mem (by simpa using hxU))
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, |(mixed l f (x+t • v) A - mixed l f x A) / t| ≤ b := by
      filter_upwards [hnb,self_mem_nhdsWithin] with t ht ht'
      change 0 < t at ht'
      have hseg : ∀ z ∈ U, ∀ u ∈ Icc 0 t, z+u • v ∈ s := by
        intro z hz u hu
        apply hr'
        rw [Metric.mem_ball,dist_eq_norm,show z+u • v - x = (z-x)+u • v by abel]
        have h2 : ‖t • v‖ < r/2 := by
          simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,U] using ht
        have h3 : ‖u • v‖ ≤ ‖t • v‖ := by
          rw [norm_smul,norm_smul,Real.norm_of_nonneg hu.1,Real.norm_of_nonneg ht'.le]
          exact mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
        have hz' : ‖z-x‖ < r/2 := by simpa only [U,Metric.mem_ball,dist_eq_norm] using hz
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hshift : MapsTo (fun z => z+t • v) U s := fun z hz => hseg z hz t (right_mem_Icc.mpr ht'.le)
      have hq {g : SectorFn k} (hg : SmoothOn (l.length+1) s g) :
          SmoothOn l.length U (quotient v t g) := by
        intro B
        have h2 : ContDiffOn ℝ (l.length+1 : ℕ) (fun z => g (z+t • v) B) U :=
          (hg B).comp (contDiffOn_id.add contDiffOn_const) hshift
        exact ((h2.sub ((hg B).mono hU)).div_const t).of_le (by simp)
      rw [← mixed_quotient hs hf l (Nat.le_succ _) hx (hshift hxU)]
      refine ih Metric.isOpen_ball hxU (hq hf) (F := fun n => quotient v t (F n)) ?_
        (fun z hz B => ((hl _ (hshift hz) B).sub (hl z (hU hz) B)).div_const t)
      filter_upwards [hh] with n hn
      exact ⟨hq hn.1,fun z hz => segment_test hs hn.1 A i j hn.2 ht' (hseg z hz)⟩
    have hd := ((hf.mixed hs l (m := 1) (by omega) A).differentiableOn
      (by simp)).differentiableAt (hs.mem_nhds hx)
    have ht := hasDerivAt_iff_tendsto_slope_zero.mp (line_zero hd v)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
    rw [mixed_dir,(line_zero hd v).deriv]
    refine le_of_tendsto (ht.mono_left hle).abs ?_
    simpa only [zero_add,zero_smul,add_zero,smul_eq_mul,div_eq_inv_mul,v] using h1

end Orient.Thin
