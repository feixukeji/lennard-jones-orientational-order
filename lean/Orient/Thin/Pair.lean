import Orient.Thin.Tail

/-! The periodized pair Boltzmann factor with its collision value set
to zero. The original potential is used off the lattice of coincidences. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped ContDiff Classical
namespace Orient.Thin

def cutV (m n : ℝ) (x : Plane) := (n * cutPower m x - m * cutPower n x) / (m-n)
def cutSum (m n : ℝ) (p : Period) (x : Plane) := ∑' v, cutV m n (x+p.shift v)
def fullSum (m n : ℝ) (p : Period) (x : Plane) := ∑' v, Gen.V m n ‖x+p.shift v‖
def pair (m n β : ℝ) (p : Period) (x : Plane) :=
  if ∃ v, x + p.shift v = 0 then 0 else Real.exp (-β * fullSum m n p x)

variable {p : Period} {m n β : ℝ}

lemma pair_nonneg (m n β : ℝ) (p : Period) (x : Plane) : 0 ≤ pair m n β p x := by
  unfold pair; split <;> positivity

lemma cutV_smooth (m n : ℝ) : ContDiff ℝ ∞ (cutV m n) :=
  ((contDiff_const.mul (cutPower_smooth m)).sub
    (contDiff_const.mul (cutPower_smooth n))).div_const _

lemma cutV_eq (m n : ℝ) {x : Plane} (hx : 1/2 ≤ ‖x‖) : cutV m n x = Gen.V m n ‖x‖ := by
  rw [cutV,cutPower_eq _ hx,cutPower_eq _ hx]; rfl

lemma cutV_summable (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (x : Plane) :
    Summable fun v => cutV m n (x+p.shift v) :=
  (((cut_summable hp (hn.trans hm) x).mul_left n).sub
    ((cut_summable hp hn x).mul_left m)).div_const _

lemma cutSum_smooth (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) :
    ContDiff ℝ ∞ (cutSum m n p) := by
  have he : cutSum m n p = fun x => (n * powerSum m p x - m * powerSum n p x) / (m-n) := by
    funext x
    unfold cutSum cutV powerSum
    rw [tsum_div_const, (((cut_summable hp (hn.trans hm) x).mul_left n).tsum_sub
      ((cut_summable hp hn x).mul_left m)),tsum_mul_left,tsum_mul_left]
  rw [he]
  exact ((contDiff_const.mul (powerSum_smooth hp (hn.trans hm))).sub
    (contDiff_const.mul (powerSum_smooth hp hn))).div_const _

lemma fullSum_shift (p : Period) (m n : ℝ) (x : Plane) (v : ℤ × ℤ) :
    fullSum m n p (x+p.shift v) = fullSum m n p x := by
  unfold fullSum
  conv_rhs => rw [← (Equiv.addLeft v).tsum_eq]
  refine tsum_congr fun w => ?_
  change _ = Gen.V _ _ ‖x+p.shift (v+w)‖
  rw [p.shift_add,add_assoc]

lemma pair_shift (p : Period) (m n β : ℝ) (x : Plane) (v : ℤ × ℤ) :
    pair m n β p (x+p.shift v) = pair m n β p x := by
  have e : (∃ w, x+p.shift v+p.shift w = 0) ↔ ∃ u, x+p.shift u = 0 := by
    constructor
    · rintro ⟨w,h⟩; exact ⟨v+w,by rw [p.shift_add,← add_assoc,h]⟩
    · rintro ⟨u,h⟩; exact ⟨u-v,by rw [add_assoc,← p.shift_add,add_sub_cancel,h]⟩
  rw [pair,pair,e,fullSum_shift]

lemma pair_near (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (β : ℝ)
    {x : Plane} {v : ℤ × ℤ} (hv : ‖x+p.shift v‖ < 2) :
    pair m n β p x = boltzmann m n β (x+p.shift v) *
      Real.exp (-β * (cutSum m n p x - cutV m n (x+p.shift v))) := by
  have hfar (w) (hw : w ≠ v) : 1/2 < ‖x+p.shift w‖ := by
    have h := norm_sub_le (x+p.shift w) (x+p.shift v)
    rw [add_sub_add_left_eq_sub,← p.shift_sub] at h
    linarith [p.shift_lower (sub_ne_zero.mpr hw)]
  by_cases h : x+p.shift v = 0
  · rw [pair,ite_eq_left (show ∃ u, x+p.shift u = 0 from ⟨_,h⟩),
      boltzmann,ite_eq_left h,zero_mul]
  have h0 : ¬∃ u, x+p.shift u = 0 := by
    rintro ⟨w,hw⟩
    have h1 := hfar w (by rintro rfl; contradiction)
    rw [hw,norm_zero] at h1
    norm_num at h1
  let c := Gen.V m n ‖x+p.shift v‖ - cutV m n (x+p.shift v)
  have e : fullSum m n p x = cutSum m n p x + c := by
    have hs : Summable fun w => if w = v then c else 0 :=
      summable_of_ne_finset_zero (s := {v}) fun w hw => ite_eq_right (by simpa using hw)
    have ht := (cutV_summable hp hn hm x).tsum_add hs
    rw [tsum_ite_eq] at ht
    refine Eq.trans (tsum_congr fun w => ?_) ht
    by_cases hw : w = v
    · subst w; rw [ite_eq_left rfl]; unfold c; ring
    · rw [ite_eq_right hw, add_zero,cutV_eq _ _ (hfar w hw).le]
  rw [pair,ite_eq_right h0,boltzmann,ite_eq_right h,e,← Real.exp_add]
  unfold c; congr 1; ring

theorem pair_smooth (hp : 4 < p.L) (hn : 6 ≤ n) (hm : n < m) (hb : 0 < β) :
    ContDiff ℝ ∞ (pair m n β p) := by
  have hn' : 2 < n := by linarith
  have hs := cutSum_smooth hp hn' hm
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ∃ v, ‖x+p.shift v‖ < 2
  · obtain ⟨v,hv⟩ := h
    have h1 : ContDiff ℝ ∞ (fun z : Plane => z+p.shift v) := contDiff_id.add contDiff_const
    have h2 : ContDiff ℝ ∞ (fun z : Plane => boltzmann m n β (z+p.shift v) *
      Real.exp (-β * (cutSum m n p z - cutV m n (z+p.shift v)))) :=
      ((boltzmann_smooth hn hm hb).comp h1).mul
        (contDiff_const.mul (hs.sub ((cutV_smooth m n).comp h1))).exp
    refine h2.contDiffAt.congr_of_eventuallyEq ?_
    have e : ∀ᶠ z in 𝓝 x, ‖z+p.shift v‖ < 2 := h1.continuous.norm.continuousAt (gt_mem_nhds hv)
    exact e.mono fun _ hz => pair_near hp hn' hm β hz
  · push Not at h
    have h2 : ContDiff ℝ ∞ (fun z => Real.exp (-β * cutSum m n p z)) :=
      (contDiff_const.mul hs).exp
    refine h2.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hy
    have hfar (v) : 1/2 < ‖y+p.shift v‖ := by
      have hh := norm_le_norm_sub_add (x+p.shift v) (y+p.shift v)
      rw [add_sub_add_right_eq_sub] at hh
      linarith [h v]
    have h0 : ¬∃ v, y+p.shift v = 0 := by
      rintro ⟨v,hv⟩
      have h3 := hfar v; rw [hv,norm_zero] at h3; norm_num at h3
    have he : fullSum m n p y = cutSum m n p y :=
      tsum_congr fun v => (cutV_eq m n (hfar v).le).symm
    rw [pair,ite_eq_right h0,he]

theorem pair_bound (hp : 4 < p.L) (hn : 6 ≤ n) (hm : n < m) (hb : 0 < β) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖iteratedFDeriv ℝ j (pair m n β p) x‖ ≤ B := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp p.bounded_domain
  have hc := (pair_smooth hp hn hm hb).continuous_iteratedFDeriv (m := j) (by simp)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1,by positivity,fun x => ?_⟩
  have he : (fun z => pair m n β p (z+p.shift (p.index x))) = pair m n β p :=
    funext fun _ => pair_shift _ _ _ _ _ _
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := pair m n β p) j
    (p.shift (p.index x)) (p.fold x)
  rw [he,show p.fold x + p.shift (p.index x) = x from sub_add_cancel _ _] at h1
  rw [← h1]
  exact (hB _ (hR (p.fold_mem x))).trans (le_max_left _ _)

end Orient.Thin
