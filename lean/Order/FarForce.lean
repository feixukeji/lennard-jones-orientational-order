import Order.LongLists
import Order.LongPairs
import Orient.Vib.Mod.ShortWall

/-! The three long parts of the actual regularized force, at one
coordinate. The estimated marginal is independent of the other period. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

variable {M top : ℕ} {a : Params} {c x C t : ℝ} {U : Correction}

def shortLevels (a : Params) (M : ℕ) (r : ℝ) :=
  (levels a M).filter fun k => (2:ℝ)^k < r

def nearWalls (M top : ℕ) (r : ℝ) :=
  univ.filter fun j : Idx M top => (2:ℝ)^j.2.1.val < r

def farForce (a : Params) (U : Correction) (x : ℝ) (top n : ℕ) (r : ℝ)
    (j : Sites M) (d : Plane) (z : Vec (dim M)) :=
  pairDrive a x (offsets (M/4:ℝ) \ offsets r) ((pack M).symm z) (atom j d) +
  (∑ k ∈ (levels a M).filter (fun k => r ≤ (2:ℝ)^k),
     ∑ i, siteForce a U x k d i j z) +
  wallDrive a n (univ \ nearWalls M top r) z (pack M (atom j d))

lemma atom_unit (j : Sites M) {d : Plane} (hd : ‖d‖ = 1) :
    AtSite j (pack M (atom j d)) ∧ ‖pack M (atom j d)‖ ≤ 1 := by
  constructor
  · intro i h
    simp [atom,Ne.symm h]
  apply le_of_sq_le_sq _ zero_le_one
  rw [← real_inner_self_eq_norm_sq,pack_inner]
  rw [sum_eq_single j]
  · simp [atom,hd]
  · intro i _ ne
    simp [atom,ne]
  simp

lemma wall_rates (w : Window) (hc : 0 < c) :
    ∀ᶠ a in table w, 1 ≤ c*a.b^2/9216*a.β ∧ 384 ≤ a.b^2*a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 9 < 26) 0] with f h
  let b := (f 9)⁻¹
  have bp : 0 < b := inv_pos.mpr h
  filter_upwards [eventually_ge_atTop (1/(c*b^2/9216)),eventually_ge_atTop (384/b^2)]
    with β i j
  intro _ _
  exact ⟨(div_le_iff₀' (by positivity : 0 < c*b^2/9216)).mp i,
    (div_le_iff₀' (by positivity : 0 < b^2)).mp j⟩

theorem far_budget (w : Window) (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → ∀ x ∈ interval a.w, ∀ {M C t}, Valid a U x c C M → 0 < t →
      ∀ top n, 8*2^top ≤ M → ∀ r, 1 ≤ r → ∀ (i : Sites M) d, ‖d‖ = 1 →
      ∃ g, Budget (measure (regularBase a U top x n (M := M)) t) g (K/(r^5*√r)) ∧
        ∀ z, (farForce a U x top n r i d z)^2 ≤ g z := by
  obtain ⟨D,hD,lists⟩ := long_lists w hc
  obtain ⟨B,hB,pairs⟩ := long_pairs w hc
  obtain ⟨A,hA,walls⟩ := long_wall_budget midpointTransport brascampLieb
  refine ⟨3*((B+D)+A),by positivity,?_⟩
  filter_upwards [wall_rates w hc,lists,pairs] with a rate list pair
  intro U L reg norm hd x hx M C t p ht top n hm r hr i d unit
  have rp := zero_lt_one.trans_le hr
  have large (v) (hv : v ∈ offsets (M/4:ℝ) \ offsets r) : r ≤ ‖pt v‖ := by
    obtain ⟨u,q⟩ := mem_sdiff.mp hv
    exact le_of_not_gt fun e => q ((offsets_iff _ _).mpr ⟨((offsets_iff _ _).mp u).1,e.le⟩)
  obtain ⟨f,pf,bf⟩ := pair x hx p ht top n i r rp _ large
  obtain ⟨g,pg,bg⟩ := list U L reg norm hd x hx M C p t ht n top d unit i r rp
  obtain ⟨h,ph,bh⟩ := walls p hm ht rate.1 rate.2 n i r rp
  have scale : r^5*√r ≤ r^6 := by
    rw [pow_succ r 5]
    exact mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (.inr hr)) (by positivity)
  have adj (a : ℝ) (ha : 0 < a) := div_le_div_of_nonneg_left ha.le
    (by positivity : 0 < r^5*√r) scale
  have b := (((pf.mono (adj B hB)).add pg).add (ph.mono (adj A hA))).mul
    (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨_,b.mono (by rw [mul_div_assoc,add_div,add_div]),?_⟩
  intro z
  have step {u v w F G H : ℝ} (e : u^2 ≤ F) (e' : v^2 ≤ G) (e'' : w^2 ≤ H) :
      (u+v+w)^2 ≤ 3*((F+G)+H) := by
    linarith only [e,e',e'',sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]
  have atSite := atom_unit i unit
  exact step (bf z d unit) (bg z fun _ => univ)
    (bh _ atSite.1 atSite.2 _ (fun j hj => le_of_not_gt fun e =>
      (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j,e⟩)) z)

end Orient.Vib.Mod
