import Orient.Design.Range

noncomputable section
open LJ LJ.Exp Set Filter Topology
namespace Orient.Concrete

-- (1.1) common enlarged parameter interval.
def left (w : Window) := endpoint w ((Gen.e w.m w.n + w.lo)/2)
-- (1.1) right end.
def right (w : Window) := endpoint w (w.hi+1)
-- (2.11) uniform margin in chemical potential.
def gap (w : Window) := (w.lo - Gen.e w.m w.n)/2

variable (w : Window)
lemma hn : 2 < w.n := by linarith [w.hn]
lemma gap_pos : 0 < gap w := by unfold gap; linarith [w.he]
lemma end_spec {u : ℝ} (hu : Gen.e w.m w.n < u) :
    1 < endpoint w u ∧ Exp.muT w.m w.n (endpoint w u) = u := by
  simp only [endpoint,hu,↓reduceDIte]
  exact (exists_unique_t (hn w) w.hm hu).exists.choose_spec

lemma ordered {x y : ℝ} (hy : 1 < y) (h : Exp.muT w.m w.n x < Exp.muT w.m w.n y) : x < y := by
  by_contra! h'
  have hp := (abs_e (hn w) w.hm).2
  have hm : 0 < w.m := by linarith [w.hm,hn w]
  have hxy := sub_nonneg.mpr h'
  have : 0 ≤ |Gen.e w.m w.n| * (w.m/2) * (x-y) := by positivity
  linarith [muT_rate (hn w) w.hm hy.le h']

lemma endpoints {t : ℝ} (ht : InWindow w t) :
    1 < left w ∧ left w < t ∧ t < right w ∧
    gap w ≤ Exp.muT w.m w.n t - Exp.muT w.m w.n (left w) ∧
    Exp.muT w.m w.n t ≤ Exp.muT w.m w.n (right w) := by
  have a := end_spec w (u := (Gen.e w.m w.n+w.lo)/2) (by linarith [w.he])
  have b := end_spec w (u := w.hi+1) (by linarith [w.he,w.hi_ge])
  unfold left right gap
  refine ⟨a.1,ordered w ht.1 ?_,ordered w b.1 ?_,?_,?_⟩ <;>
    linarith [a.2,b.2,w.he,ht.2.1,ht.2.2]

-- (1.1) auxiliary bounds in chemical potential coordinates.
structure Interval (C : ℝ) : Prop where
  pos : ∀ t ∈ Icc (left w) (right w), 1 ≤ C*ell w.m w.n t
  lip : ∀ t ∈ Icc (left w) (right w), ∀ u ∈ Icc (left w) (right w),
    2*|ell w.m w.n t - ell w.m w.n u| ≤ C*|Exp.muT w.m w.n t - Exp.muT w.m w.n u|

lemma interval : ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → Interval w C := by
  let I := Icc (left w) (right w)
  have hx : ∀ x ∈ I, 1 < x := fun x h =>
    lt_of_lt_of_le (end_spec w (u := (Gen.e w.m w.n+w.lo)/2) (by linarith [w.he])).1 h.1
  have hdiff : ContDiffOn ℝ 1 (ell w.m w.n) I := by
    unfold ell
    exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne (fun x h =>
      show x ≠ 0 by linarith [hx x h]))
  obtain ⟨K,hK⟩ := hdiff.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hpos (x) (h : x ∈ I) := ell_pos (hn w) w.hm (show 0 < x by linarith [hx x h])
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image
    (hdiff.continuousOn.inv₀ (fun x h => (hpos x h).ne'))
  let d := |Gen.e w.m w.n| * (w.m/2)
  have hd : 0 < d := mul_pos (abs_e (hn w) w.hm).2 (by linarith [w.hm,hn w])
  refine ⟨max L (2*K/d), fun C hC => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hC
  have hC' : 0 ≤ C := le_trans (by positivity) h₂
  constructor
  · intro x h
    rw [← div_le_iff₀ (hpos x h),one_div]
    exact (hL (mem_image_of_mem _ h)).trans h₁
  intro x h y g
  have rate : d * |x-y| ≤ |Exp.muT w.m w.n x - Exp.muT w.m w.n y| := by
    rcases le_total x y with e|e
    · rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr e),abs_sub_comm]
      exact (muT_rate (hn w) w.hm (hx x h).le e).trans (le_abs_self _)
    rw [abs_of_nonneg (sub_nonneg.mpr e)]
    exact (muT_rate (hn w) w.hm (hx y g).le e).trans (le_abs_self _)
  have hl := hK.dist_le_mul x h y g
  simp only [Real.dist_eq] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left rate hC')
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h₂) (abs_nonneg (x-y))]

end Orient.Concrete
