import Order.PairSimilarity

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete Rigid

def pairJoint (a : Params) (x : Plane × Plane) := pair a x.1 x.2

theorem pair_regular (w : Window) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in table w, ∀ z : Plane, r ≤ ‖z‖ → ∀ q : Plane,
      ContDiffAt ℝ 2 (pairJoint a) (z,q) := by
  obtain ⟨x,hx,y,hy,g,h,hg,hh,split⟩ := pair_split w
  have xp : 0 < x := by linarith only [Pinned.base_pos w, Pinned.base_le hx]
  have yp : 0 < y := by linarith only [Pinned.base_pos w, Pinned.base_le hy]
  have mp : 0 < min x y := lt_min xp yp
  have params : ∀ᶠ a in table w, a.w = w ∧ Margin a (min x y * r) := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (mul_pos mp hr)))] with η pos small
    intro L _ Ct _ ct _
    filter_upwards [knobs_large (by decide : 3 < 26) 8] with f hf
    filter_upwards [eventually_gt_atTop 0] with β hb
    intro t _
    refine ⟨rfl, pos, ?_, hb, inv_pos.mpr (by linarith only [hf] : 0 < f 3), ?_⟩
    · change 2*η < min x y * r
      linarith only [show η < min x y * r / 2 from small]
    change (f 3)⁻¹ ≤ 1/8
    rw [one_div]
    exact inv_anti₀ (by norm_num) hf.le
  filter_upwards [params] with a ha
  intro z hz q
  have nz := norm_pos_iff.mp (hr.trans_le hz)
  have zn : Z z ≠ 0 := by rwa [← norm_pos_iff, Z.norm_map, norm_pos_iff]
  let ratio (u : Plane × Plane) := Z u.1 / Z z
  let dir (u : Plane × Plane) := Z.symm (Z u.2 / ratio u)
  have ne : ratio (z,q) ≠ 0 := div_ne_zero zn zn
  have dr : ContDiffAt ℝ 2 ratio (z,q) :=
    (Z.contDiff.contDiffAt.comp (z,q) contDiffAt_fst).div_const _
  have dd : ContDiffAt ℝ 2 dir (z,q) := by
    simp only [dir, div_eq_mul_inv]
    exact Z.symm.contDiff.contDiffAt.comp (z,q)
      ((Z.contDiff.contDiffAt.comp (z,q) contDiffAt_snd).mul (dr.inv ne))
  have term (s : ℝ) (hs : min x y ≤ s) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) :
      ContDiffAt ℝ 2 (fun u => f ‖ratio u‖ * pair a (s • z) (s • dir u)) (z,q) := by
    have len : min x y * r ≤ ‖s • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mp.le.trans hs)]
      exact mul_le_mul hs hz hr.le (mp.le.trans hs)
    have reg : ContDiff ℝ 2 (pair a (s • z)) := (pair_smooth ha.2 len).of_le (by norm_num)
    exact ((hf.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr ne))).comp (z,q)
      (dr.norm ℝ ne)).mul (reg.contDiffAt.comp (z,q) (dd.const_smul s))
  refine ((term x (min_le_left _ _) g hg).add
    (term y (min_le_right _ _) h hh)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually_ne nz] with u hu
  exact split a ha.1 nz u.1 u.2 hu

end Orient.Vib.Mod
