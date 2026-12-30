import Orient.Design.Jets
import Mathlib.Analysis.Normed.Module.Convex

/-! A finite coordinate path on a labelled sector. Each leg has first
order error little-o of the norm of the full increment. -/
noncomputable section
open LJ Set Filter Topology Asymptotics
open scoped Classical
namespace Orient.Evo.SectorPartials
open Concrete

abbrev Axis (k : ℕ) := Fin k × Fin 2

variable {k : ℕ} {x : Sector k} {s : Set (Sector k)} {f : Sector k → ℝ}

def axis (a : Axis k) : Sector k := Pi.single a.1 (EuclideanSpace.single a.2 (1:ℝ))

def coord (a : Axis k) : Sector k →L[ℝ] ℝ :=
  (EuclideanSpace.proj a.2).comp (ContinuousLinearMap.proj a.1)

lemma axis_norm (a : Axis k) : ‖axis a‖ = 1 := by
  rw [axis, Pi.norm_single]
  simp

lemma coord_le (a : Axis k) (h : Sector k) : ‖coord a h‖ ≤ ‖h‖ :=
  (PiLp.norm_apply_le (h a.1) a.2).trans (norm_le_pi_norm h a.1)

lemma coord_norm (a : Axis k) : ‖coord a‖ ≤ 1 :=
  (coord a).opNorm_le_bound zero_le_one fun h => by rw [one_mul]; exact coord_le a h

def component (a : Axis k) := @part k a.1 a.2

def differential (f : Sector k → ℝ) (x : Sector k) : Sector k →L[ℝ] ℝ :=
  ∑ a : Axis k, component a f x • coord a

private def path (x : Sector k) (I : Finset (Axis k)) (h : Sector k) :=
  x + ∑ a ∈ I, coord a h • axis a

private lemma path_all (x h : Sector k) : path x Finset.univ h = x+h := by
  unfold path
  congr 1
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ d, (h i d) •
    (Pi.single i (EuclideanSpace.single d (1:ℝ)) : Sector k)) = h
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · ext l
    fin_cases l <;> simp
  · intro i _ ne
    simp [ne.symm]
  simp

private lemma along (a : Axis k) (y : Sector k) (t : ℝ)
    (h : DifferentiableAt ℝ (f ∘ line (line y a.1 a.2 t) a.1 a.2) 0) :
    HasDerivAt (f ∘ line y a.1 a.2) (component a f (line y a.1 a.2 t)) t := by
  have der : HasDerivAt (f ∘ line (line y a.1 a.2 t) a.1 a.2)
      (component a f (line y a.1 a.2 t)) 0 := h.hasDerivAt
  have eq (u : ℝ) : line (line y a.1 a.2 t) a.1 a.2 u = line y a.1 a.2 (t+u) := by
    simp only [line_eq, add_smul, add_assoc]
  simpa only [Function.comp_def, eq, add_sub_cancel, mul_one] using
    der.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm

private lemma leg (a : Axis k) (I : Finset (Axis k)) (hs : IsOpen s) (hx : x ∈ s)
    (d : ∀ y ∈ s, DifferentiableAt ℝ (f ∘ line y a.1 a.2) 0)
    (c : ContinuousAt (component a f) x) :
    (fun h => f (line (path x I h) a.1 a.2 (coord a h)) - f (path x I h) -
      component a f x * coord a h) =o[𝓝 (0 : Sector k)] fun h => h := by
  rw [isLittleO_iff]
  intro ε hε
  have cont : Continuous (fun z : Sector k × ℝ => line (path x I z.1) a.1 a.2 z.2) := by
    simp only [line_eq, path]
    fun_prop
  have lim : Tendsto (fun z : Sector k × ℝ => line (path x I z.1) a.1 a.2 z.2)
      (𝓝 (0 : Sector k) ×ˢ 𝓝 (0:ℝ)) (𝓝 x) := by
    rw [← nhds_prod_eq]
    simpa [path] using cont.tendsto (0,0)
  have near : ∀ᶠ z in 𝓝 x, z ∈ s ∧ ‖component a f z - component a f x‖ < ε := by
    filter_upwards [hs.mem_nhds hx, c.eventually (Metric.ball_mem_nhds _ hε)] with z hz he
    exact ⟨hz, by rwa [← dist_eq_norm]⟩
  have small : ∀ᶠ h in 𝓝 (0 : Sector k), ∀ t ∈ segment ℝ 0 (coord a h),
      line (path x I h) a.1 a.2 t ∈ s ∧
      ‖component a f (line (path x I h) a.1 a.2 t) - component a f x‖ < ε :=
    Eventually.segment_of_prod_nhds tendsto_const_nhds
      (by simpa using (coord a).continuous.tendsto 0) (lim.eventually near)
  filter_upwards [small] with h hh
  let y := path x I h
  let F := fun t => f (line y a.1 a.2 t) - component a f x * t
  let D := fun t => component a f (line y a.1 a.2 t) - component a f x
  let J := segment ℝ 0 (coord a h)
  have derivs (t) (ht : t ∈ J) : HasDerivWithinAt F (D t) J t := by
    have h₁ := along a y t (d _ (hh t ht).1)
    have h₂ := (hasDerivAt_id' t).const_mul (component a f x)
    rw [mul_one] at h₂
    exact (h₁.sub h₂).hasDerivWithinAt
  have bound := (convex_segment (0:ℝ) (coord a h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    derivs (fun t ht => (hh t ht).2.le) (left_mem_segment ..) (right_mem_segment ..)
  simp only [F, line_zero, mul_zero, sub_zero, y] at bound
  rw [sub_right_comm]
  exact bound.trans (mul_le_mul_of_nonneg_left (coord_le a h) hε.le)

theorem has_derivative (hs : IsOpen s) (hx : x ∈ s)
    (d : ∀ a : Axis k, ∀ y ∈ s, DifferentiableAt ℝ (f ∘ line y a.1 a.2) 0)
    (c : ∀ a : Axis k, ContinuousAt (component a f) x) :
    HasFDerivAt f (differential f x) x := by
  have sum (I : Finset (Axis k)) :
      (fun h => f (path x I h) - f x - (∑ a ∈ I, component a f x • coord a) h)
        =o[𝓝 (0 : Sector k)] fun h => h := by
    induction I using Finset.induction_on with
    | empty => simp [path]
    | @insert a I ha ih =>
      refine (ih.add (leg a I hs hx (d a) (c a))).congr (fun h => ?_) (fun _ => rfl)
      have step : path x (insert a I) h = line (path x I h) a.1 a.2 (coord a h) := by
        rw [line_eq]
        unfold path
        rw [Finset.sum_insert ha, add_comm (coord a h • axis a), ← add_assoc]
        rfl
      rw [step, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul]
      abel
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa only [path_all, differential] using sum Finset.univ

end Orient.Evo.SectorPartials
