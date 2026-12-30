import Orient.Design.Calibration
import Orient.Vib.Extension

/-! One open interval, independent of the temperature, history and both
volume cutoffs. Its closure is in the range of the phonon estimate. -/
noncomputable section
open LJ LJ.Exp Set Filter Topology Orient.Concrete
namespace Orient.Vib.FinVol

def interval (w : Window) :=
  Ioo (ell w.m w.n (right w + 1)) (ell w.m w.n 1)

variable {w : Window} {x y : ℝ}

private lemma decreasing (w : Window) (hx : 0 < x) (hy : x < y) :
    ell w.m w.n y < ell w.m w.n x := by
  have p : 0 < w.n := by linarith [w.hn]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hy
    (neg_neg_of_pos (by positivity))) (Gen.spacing_pos (hn w) w.hm)

lemma interval_param (hx : x ∈ _root_.closure (interval w)) :
    ∃ t ∈ Icc (1:ℝ) (right w+1), ell w.m w.n t = x := by
  have p : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have e : 1 < right w + 1 := by linarith
  rw [interval,closure_Ioo (decreasing w one_pos e).ne] at hx
  exact intermediate_value_Icc' e.le
    (show ContinuousOn (ell w.m w.n) (Icc 1 (right w+1)) from
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
        Or.inl (show t ≠ 0 by linarith [ht.1]))) hx

structure Domain (a : Params) : Prop where
  extend : spacings a ⊆ interval a.w
  shift : ∀ x ∈ spacings a, ∀ k l, x+step a k l ∈ interval a.w
  margin : ∀ x ∈ interval a.w, Margin a x

theorem domains (w : Window) : ∀ᶠ a in table w, Domain a := by
  let u := ell w.m w.n
  have hp : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have hq : 1 < left w :=
    (end_spec w (u := (Gen.e w.m w.n+w.lo)/2) (by linarith [w.he])).1
  have p : 0 < u (right w+1) := ell_pos (hn w) w.hm (by linarith)
  have q : 0 < (u 1-u (left w))/2 := half_pos (sub_pos.mpr (decreasing w one_pos hq))
  apply table_iff.mpr
  refine .of_forall fun s => ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos p))] with η hη small
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 3 < 26) 8,
    knobs_large (by decide : 24 < 26) 0] with h ht hc
  have c := inv_pos.mpr hc
  filter_upwards [eventually_gt_atTop 0,poly_exp 1 _ _ 0 c q] with β hb he
  simp only [pow_zero,mul_one,one_mul] at he
  intro t _
  let a := sample w s η L Ct ct h β t
  have e (x) (hx : x ∈ spacings a) : u (right w+1) < x ∧ x ≤ u (left w) := by
    obtain ⟨y,hy,rfl⟩ := hx
    change y ∈ Icc (left w) (right w) at hy
    refine ⟨decreasing w (by linarith [hy.1]) (by linarith [hy.2]),?_⟩
    rcases hy.1.eq_or_lt with h'|h'
    · rw [← h']; exact le_rfl
    exact (decreasing w (by linarith) h').le
  constructor
  · intro x hx
    exact ⟨(e x hx).1,(e x hx).2.trans_lt (decreasing w one_pos hq)⟩
  · intro x hx k l
    have b : step a k l ≤ Real.exp (-(h 24)⁻¹ * β) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := min k l + 1))
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr c.le) hb.le)).trans_eq (mul_one _))
    change x+step a k l ∈ Ioo (u (right w+1)) (u 1)
    exact ⟨lt_add_of_lt_of_nonneg (e x hx).1 (Real.exp_pos _).le,
      by linarith [(e x hx).2]⟩
  intro x hx
  change x ∈ Ioo (u (right w+1)) (u 1) at hx
  change η < u (right w+1)/2 at small
  refine ⟨hη,by change 2*η < x; linarith [hx.1],hb,inv_pos.mpr (by linarith : 0 < h 3),?_⟩
  change (h 3)⁻¹ ≤ 1/8
  rw [one_div]
  exact inv_anti₀ (by norm_num) ht.le

end Orient.Vib.FinVol
