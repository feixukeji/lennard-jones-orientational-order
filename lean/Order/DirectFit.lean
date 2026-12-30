import Order.TestWindows
import Order.ChannelFit
import Order.FitMatrix
import Order.TrialScale

noncomputable section
open LJ LJ.Local Real Finset Filter
open scoped Classical
namespace Orient.Rec
open Concrete

variable {r : Run} {j i : ℕ} {W : Patch} {p : Period} {X : Cloud} {z c t : Plane}
  {θ K : ℝ}

lemma readings_agree {a : Params} {P T : Patch} {e : ℝ}
    (hr : 64 ≤ a.R i)
    (meshPos : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (h : readings a i (P-T) e) (same : ∀ v ∈ extend (patch (a.R i) true), W v = P v) :
    readings a i (W-T) e := by
  intro m hm
  have sub := (window_range hr meshPos hm).2.2
  have e : mean m.1 (W-T) = mean m.1 (P-T) := by
    unfold mean
    refine congrArg _ (sum_congr rfl fun v hv => ?_)
    simp only [Pi.sub_apply,same v (sub hv)]
  rw [e]
  exact h m hm

lemma add_fit_cost {a : Params} {d : ℝ} (hd : 1 ≤ d) (hl : 0 < a.lam)
    (hk : 0 < K) (hc : 130*K ≤ a.C₁) :
    K*a.lam*d^(1/8:ℝ) + 129*(K*a.lam) ≤ a.C₁*a.lam*d^(1/8:ℝ) := by
  have he := Real.one_le_rpow hd (by norm_num : (0:ℝ) ≤ 1/8)
  have e := mul_le_mul_of_nonneg_right hc hl.le
  linarith only [mul_le_mul_of_nonneg_right e (zero_le_one.trans he),
    mul_le_mul_of_nonneg_left he (mul_pos hk hl).le]

lemma direct_fit (R : Fibre.Ready r j) (hr : LargeR r.a) (hx : r.admissible j p X)
    (hij : i < j) (hz : 0 < r.a.cz) (le : r.a.cz ≤ r.spacing j)
    (hc : c ∈ p.domain) (near : sepDist p c z < discRadius r.a i)
    (hk : 0 < K) (cost : 130*K ≤ r.a.C₁)
    (e1 : K*r.a.lam ≤ discRadius r.a i/2)
    (e2 : 4*(K*r.a.lam)/(r.a.R i:ℝ) ≤ r.spacing i/100)
    (small : r.a.C₁*r.a.lam*(r.a.R i:ℝ)^(1/8:ℝ) ≤ r.spacing i*r.a.R i/10000)
    (meshPos : ∀ k ∈ Icc 1 (12*Nat.clog 2 (r.a.R i)), 0 < mesh r.a (r.a.R i) k)
    (loc : ‖t-liftAt p z c‖ ≤ discRadius r.a i/2)
    (test : readings r.a i (W-idealMotion t θ (r.spacing i)) (K*r.a.lam)) :
    fitTest r i p c z W := by
  let a := r.a
  let n := a.R i
  let V := patch n true
  let T := idealMotion t θ (r.spacing i)
  let ν := trial a i p W z
  let M := motion n (r.spacing i) p ν
  have hb : 1 < r.a.B := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl : 0 < r.a.lam := R.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have big : 64 ≤ r.a.R i := by
    have h := (hr i).2
    exact_mod_cast (show (64:ℝ) ≤ r.a.R i by linarith only [h])
  have np : 1 ≤ n := by change 1 ≤ r.a.R i; omega
  have np' : (1:ℝ) ≤ n := by exact_mod_cast np
  obtain ⟨li,hi,hj,sl⟩ := old_spacing R hij (Code.spacing_pos hx)
  obtain ⟨rad,room,_⟩ := disc_room hx hb hij.le hz le
  have tz : ‖t-z‖ ≤ 2*discRadius r.a i :=
    (norm_sub_le_norm_sub_add_norm_sub _ (liftAt p z c) _).trans
      (by linarith only [loc,disc_lift hc room near,rad])
  have cap (u) (hu : u ∈ Concrete.band r.a i) : ‖W u-z‖ ≤ p.L/4 := by
    have Kc : K ≤ a.C₁ := by linarith only [hk,cost]
    have cmp := mul_le_mul_of_nonneg_right Kc hl.le
    have pos (v) (hv : v ∈ extend V) : ‖W v - T v‖ ≤ r.spacing i*r.a.R i/10000 :=
      (read_single test v hv).trans ((mul_le_mul_of_nonneg_right cmp (by positivity)).trans small)
    exact (position_cap (θ := θ) hx hb hij hr li hi hj sl le tz pos _
      (Swap.in_extended (collar_patch hu))).1
  obtain ⟨ctr,mat⟩ := fit_matrix (θ := θ) (t := t) (l := r.spacing i)
    big (mul_pos hk hl).le cap (read_fit np test)
  obtain ⟨pol,move⟩ := fitted_motion np li (mul_pos hk hl).le ctr mat
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ t _).trans ?_,pol.trans e2,?_,?_⟩
  · exact (add_le_add (ctr.trans e1) loc).trans_eq (add_halves _)
  · intro v hv
    exact (norm_sub_le_norm_sub_add_norm_sub (W v) (T v) (M v)).trans
      ((add_le_add (read_single test _ hv) (move _ hv)).trans (add_fit_cost np' hl hk cost))
  intro k km D hd
  have mesh := meshPos k km
  have subset := (strip_members (mem_Icc.mp km).1 mesh hd).1
  have one : (1:ℝ) ≤ (n:ℝ)/Concrete.mesh a n k :=
    (one_le_div (Nat.cast_pos.mpr mesh)).mpr
      (Nat.cast_le.mpr ((Swap.Str.mesh_le _ _ _).trans (Nat.div_le_self _ _)))
  have gap : ‖mean D (W-M) - mean D (W-T)‖ ≤ 129*(K*a.lam) := by
    apply mean_stability (by unfold a; positivity)
    intro v hv
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left]
    exact move v (Swap.in_extended (subset hv))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add gap (read_strip test km hd)).trans
    (by rw [add_comm]; exact add_fit_cost one hl hk cost))

end Orient.Rec
