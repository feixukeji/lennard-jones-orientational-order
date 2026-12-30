import Orient.Couple.Potential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Rademacher

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {C : Set (Vec d × ℝ)}

private def energy (m : Vec d) (q : Vec d × ℝ) := q.2 + ‖q.1 - (2:ℝ) • m‖^2 / 2

private lemma minimum (hc : IsClosed C) {x y : Vec d} {r : ℝ} (h : supports C x y r)
    (m : Vec d) : ∃ q ∈ C, IsMinOn (energy m) C q := by
  let B := 2 * ‖(2:ℝ) • m - x - y‖
  let R := B + (B * ‖y‖ + ‖x - (2:ℝ) • m‖^2)
  let S := C ∩ {q | energy m q ≤ energy m (x,r)}
  have hs : IsCompact S := by
    have hsub : S ⊆ closedBall (x,r) R := by
      rintro ⟨z,s⟩ ⟨hz,hle⟩
      have lo := h.2 _ hz
      change r + ⟪z-x,y⟫ ≤ s at lo
      change s + ‖z-(2:ℝ) • m‖^2/2 ≤ r + ‖x-(2:ℝ) • m‖^2/2 at hle
      have he : ‖z-x‖ ≤ B := by
        have he' := real_inner_le_norm (z-x) ((2:ℝ) • m - x - y)
        rw [inner_sub_right, show (2:ℝ) • m - x = -(x - (2:ℝ) • m) by abel, inner_neg_right,
          neg_sub] at he'
        have ha := norm_add_sq_real (z-x) (x-(2:ℝ) • m)
        rw [sub_add_sub_cancel] at ha
        have hb : ‖z-x‖^2 ≤ ‖z-x‖ * B := by
          unfold B
          linarith
        by_cases ht : ‖z-x‖ = 0
        · rw [ht]; unfold B; positivity
        exact le_of_mul_le_mul_left (by simpa [sq] using hb)
          (lt_of_le_of_ne (norm_nonneg (z-x)) (Ne.symm ht))
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      have hn : 0 ≤ B := (norm_nonneg _).trans he
      have hu := (abs_real_inner_le_norm (z-x) y).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _))
      unfold R
      apply max_le
      · exact he.trans (le_add_of_nonneg_right (by positivity))
      · rw [abs_le]
        constructor <;> nlinarith [abs_le.mp hu, sq_nonneg ‖z-(2:ℝ) • m‖, sq_nonneg ‖x-(2:ℝ) • m‖]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (hc.inter (isClosed_le (by unfold energy; fun_prop) continuous_const)) hsub
  obtain ⟨q,hq,hm⟩ := hs.exists_isMinOn ⟨(x,r), h.1, show energy m (x,r) ≤ _ from le_rfl⟩
    (show Continuous (energy m) by unfold energy; fun_prop).continuousOn
  refine ⟨q,hq.1,fun z hz => ?_⟩
  rcases le_total (energy m z) (energy m (x,r)) with hl|hl
  · exact hm ⟨hz,hl⟩
  · exact hq.2.trans hl

private lemma min_support (hv : Convex ℝ C) {m : Vec d} {q : Vec d × ℝ}
    (hq : q ∈ C) (hm : IsMinOn (energy m) C q) : supports C q.1 ((2:ℝ) • m - q.1) q.2 := by
  refine ⟨hq, fun p hp => ?_⟩
  let F := fun t : ℝ => p.2 - q.2 + ⟪q.1 - (2:ℝ) • m, p.1 - q.1⟫ + t * ‖p.1-q.1‖^2/2
  have hc : Continuous F := by unfold F; fun_prop
  have hl : 0 ≤ F 0 := by
    apply ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
    have ht₀ : 0 < t := ht
    have hx := hm (hv hq hp (sub_nonneg.mpr (le_of_lt ht')) ht₀.le (sub_add_cancel 1 t))
    apply nonneg_of_mul_nonneg_right _ ht₀
    have he : ((1-t) • q + t • p).1 - (2:ℝ) • m =
        (q.1 - (2:ℝ) • m) + t • (p.1 - q.1) := by
      simp only [Prod.fst_add, Prod.smul_fst]
      module
    change energy m q ≤ energy m _ at hx
    unfold energy at hx
    rw [he, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht₀] at hx
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx
    unfold F
    linarith
  rw [real_inner_comm, show (2:ℝ) • m - q.1 = -(q.1 - (2:ℝ) • m) by abel, inner_neg_left]
  unfold F at hl
  linarith

set_option maxHeartbeats 500000 in
lemma support_nonexpansive {m n x y : Vec d} {r s : ℝ}
    (h : supports C x ((2:ℝ) • m - x) r) (h' : supports C y ((2:ℝ) • n - y) s) :
    ‖(x-m)-(y-n)‖ ≤ ‖m-n‖ := by
  have h₁ : r + ⟪y-x,(2:ℝ) • m - x⟫ ≤ s := h.2 _ h'.1
  have h₂ : s + ⟪x-y,(2:ℝ) • n - y⟫ ≤ r := h'.2 _ h.1
  rw [show y-x = -(x-y) by abel, inner_neg_left] at h₁
  rw [show x-m-(y-n) = (x-y)-(m-n) by abel]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (x-y), inner_sub_right (𝕜 := ℝ) (x-y) m n]
  rw [inner_sub_right, real_inner_smul_right] at h₁ h₂
  rw [inner_sub_right (𝕜 := ℝ) (x-y) x y]
  linarith

private lemma smooth_envelope {p : Vec d → Vec d × ℝ}
    (hp : ∀ m, p m ∈ C) (hm : ∀ m, IsMinOn (energy m) C (p m))
    (hl : LipschitzWith 1 fun m => (p m).1 - m) (m : Vec d) :
    HasFDerivAt (fun n => (‖n‖^2 - energy n (p n))/2) (innerSL ℝ ((p m).1 - m)) m := by
  let F := fun n => (‖n‖^2 - energy n (p n))/2
  let V := fun n => (p n).1 - n
  have lower (x y : Vec d) : ⟪V x,y-x⟫ - ‖y-x‖^2/2 ≤ F y - F x := by
    have he : (p x).1 - (2:ℝ) • y = (p x).1 - (2:ℝ) • x - (2:ℝ) • (y-x) := by module
    have h : energy y (p y) ≤ energy y (p x) := hm y (hp x)
    have hh := norm_add_sq_real x (y-x)
    rw [add_sub_cancel] at hh
    unfold F V energy
    unfold energy at h
    conv_rhs at h =>
      rw [he, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 2), inner_sub_left, real_inner_smul_left]
    rw [inner_sub_left]
    linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds m (half_pos hε)] with y hy
  have he : ‖y-m‖ < ε/2 := by simpa [mem_ball, dist_eq_norm] using hy
  have hu := lower y m
  rw [show m-y = -(y-m) by abel, inner_neg_right, norm_neg] at hu
  have ha := real_inner_le_norm (V y - V m) (y-m)
  have hv : ‖V y - V m‖ ≤ ‖y-m‖ := by
    simpa [dist_eq_norm,V] using hl.dist_le_mul y m
  rw [inner_sub_left] at ha
  change ‖F y - F m - ⟪V m,y-m⟫‖ ≤ ε * ‖y-m‖
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith only [lower m y, hu, ha,
    mul_le_mul_of_nonneg_right hv (norm_nonneg (y-m)),
    mul_le_mul_of_nonneg_right he.le (norm_nonneg (y-m)), sq_nonneg ‖y-m‖]

def mid (z : Vec d × Vec d) := (2:ℝ)⁻¹ • (z.1 + z.2)

theorem midpoint_field {P Q : Measure (Vec d)} {J : Measure (Vec d × Vec d)}
    [IsProbabilityMeasure P] (hp : MemLp id 2 P) (hq : MemLp id 2 Q)
    (hj : Coupled P Q J) (hopt : ∀ J', Coupled P Q J' → cost J ≤ cost J') :
    ∃ V : Vec d → Vec d, LipschitzWith 1 V ∧
      (∀ z ∈ J.support, V (mid z) = (2:ℝ)⁻¹ • (z.1-z.2)) ∧
      ∀ m, DifferentiableAt ℝ V m → (fderiv ℝ V m).toLinearMap.IsSymmetric := by
  have := prob_of_coupled hj
  obtain ⟨C,hc,hv,h⟩ := optimal_epigraph hp hq hj hopt
  obtain ⟨z,hz⟩ := Measure.nonempty_support (μ := J) (NeZero.ne J)
  obtain ⟨r,hr⟩ := h z hz
  choose p hp hm using minimum hc hr
  let V := fun m => (p m).1 - m
  have hs m := min_support hv (hp m) (hm m)
  have hl : LipschitzWith 1 V := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [dist_eq_norm,V] using support_nonexpansive (hs x) (hs y)
  refine ⟨V,hl,?_,?_⟩
  · intro w hw
    obtain ⟨t,ht⟩ := h w hw
    have he : supports C w.1 ((2:ℝ) • mid w - w.1) t := by
      rwa [show (2:ℝ) • mid w - w.1 = w.2 by unfold mid; module]
    have hg := support_nonexpansive (hs (mid w)) he
    rw [sub_self,norm_zero] at hg
    have hg' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hg (norm_nonneg _)))
    change (p (mid w)).1 - mid w = _
    rw [hg']
    unfold mid
    module
  · intro m hd u v
    have he := second_derivative_symmetric (f' := fun n => innerSL ℝ (V n))
      (smooth_envelope hp hm hl)
      ((innerSL ℝ (E := Vec d)).hasFDerivAt.comp m hd.hasFDerivAt) u v
    change ⟪fderiv ℝ V m u,v⟫ = ⟪u,fderiv ℝ V m v⟫
    rw [real_inner_comm _ u]
    exact he

end Orient.Couple
