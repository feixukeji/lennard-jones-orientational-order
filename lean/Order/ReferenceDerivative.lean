import Order.GuardPricing
import Order.PairPricing

noncomputable section
open LJ Real Filter Finset MeasureTheory Topology
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def rootSlope (a : Params) (U : Correction) (l : ℝ) (L : ℕ) (q : Patch) :=
  (∑ k ∈ Mod.levels a L, guardShift a U l k pt q) +
    (∑ v ∈ offsets (L/4:ℝ), pairShift a l v pt q)/2

-- The periodic energy shares its name with the graph energy in `Net`.
local notation "smoothEnergy" => Concrete.smoothEnergy

theorem reference_derivative (w : Window) :
    ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {U : Correction} {H : ℝ}, Regular a.η H U →
    ∀ {L : ℕ}, 0 < L → ∀ u : Field L,
    deriv (fun x => smoothEnergy a U x u) l = ∑ i, rootSlope a U l L (relative i u) := by
  filter_upwards [domains w, half_margin w, Mod.pair_regular w (base_pos w)] with a dom half regular
  intro l hl U H reg L hL u
  have low : baseLength w ≤ l := by
    have mem : l ∈ interval w := half.1 ▸ hl
    linarith only [base_le mem, base_pos w]
  have shift (t : ℝ) : triPoint (l+t) = (triPoint l + t • pt : Patch) := by
    funext v
    rw [Pi.add_apply, Pi.smul_apply, pt_scale (l+t), add_smul, pt_scale l]
  let F (x : ℝ) := smoothEnergy a U x u
  let term (i : Vib.Sites L) (t : ℝ) :=
    (∑ k ∈ Mod.levels a L, Mod.partList a U k i (l+t,u)) +
      (∑ v ∈ offsets (L/4:ℝ), pair a (triPoint (l+t) v) (relative i u v))/2
  have each (i : Vib.Sites L) : HasDerivAt (term i) (rootSlope a U l L (relative i u)) 0 := by
    unfold term rootSlope
    refine HasDerivAt.fun_add ?_ (HasDerivAt.div_const ?_ _)
    · refine HasDerivAt.fun_sum fun k _ => ?_
      have diff : DifferentiableAt ℝ (fun x => Mod.partList a U k i (x,u)) (l+0) := by
        rw [add_zero]
        have sm := Mod.joint_list (dom.margin l hl) reg k i u
        exact (Mod.partial_derivatives _ u sm).1.differentiableAt (by norm_num)
      simp only [guardShift, Mod.listDrift, smul_zero, add_zero, ← shift]
      exact (diff.hasDerivAt.comp_const_add l 0).differentiableAt.hasDerivAt
    refine HasDerivAt.fun_sum fun v hv => ?_
    have nz := ((offsets_iff _ _).mp hv).1
    have sm := regular _ (low.trans (Mod.tri_le nz l)) (relative i u v)
    refine (Mod.Line.along sm (pt v,0)).first.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [shift, Pi.add_apply, Pi.smul_apply, Mod.pairJoint, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  have near : (fun t : ℝ => F (l+t)) =ᶠ[𝓝 0] fun t => ∑ i, term i t := by
    have op : IsOpen (interval a.w) := isOpen_Ioo
    have inside : ∀ᶠ t in 𝓝 (0:ℝ), l+t ∈ interval a.w :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (op.eventually_mem (by simpa using hl : l+0 ∈ interval a.w))
    filter_upwards [inside] with t ht
    simp only [F, Mod.smooth_split, Mod.totalList_eq (dom.margin _ ht) reg hL, Mod.totalList,
      Mod.pairs, term, sum_add_distrib]
    rw [sum_comm (s := Mod.levels a L), add_comm]
  have total := (HasDerivAt.fun_sum (u := univ) (fun i _ => each i)).congr_of_eventuallyEq near
  simpa only [deriv_comp_const_add, add_zero] using total.deriv

end Orient.Vib.Pinned.Net
