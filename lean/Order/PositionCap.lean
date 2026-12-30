import Order.ExitTuning
import Order.GridBoundary
import Orient.Rec.Clean
import Orient.Swap.Str.Core

noncomputable section
open LJ LJ.Local Real Finset Filter
open scoped Classical
namespace Orient.Rec
open Concrete

theorem position_tuning (w : Window) : ∀ᶠ a in table w,
    ∀ t ∈ Set.Icc a.tlo a.thi, let l := Exp.ell a.w.m a.w.n t
    a.c₁*a.τ ≤ l/1000 ∧ ∀ i, a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ) ≤ l*a.R i/10000 := by
  obtain ⟨C,hC⟩ := Concrete.interval w
  let K := max 1 C
  have kp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have low := (hC K (le_max_right _ _)).pos
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 7 < 26) 1,
    knobs_large (by decide : 8 < 26) ((K⁻¹/1000)⁻¹),
    knobs_large (by decide : 14 < 26) 0] with h ht hc hB
  have cp : 0 < h 8 := lt_trans (by positivity) hc
  have small := inv_anti₀ (by positivity : 0 < (K⁻¹/1000)⁻¹) hc.le
  rw [inv_inv] at small
  let M := h 13*(h 18)⁻¹
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (10000*M/K⁻¹)] with β hβ big
  intro _ _ t mem l
  have lower : K⁻¹ ≤ l := by
    rw [inv_le_iff_one_le_mul₀ kp,mul_comm]
    exact low t mem
  refine ⟨?_,fun i => ?_⟩
  · change (h 8)⁻¹*(h 7)⁻¹ ≤ l/1000
    exact (mul_le_of_le_one_right (inv_pos.mpr cp).le (inv_le_one_of_one_le₀ ht.le)).trans
      (small.trans (div_le_div_of_nonneg_right lower (by norm_num)))
  let R := ((⌈β^2⌉₊*⌈h 14⌉₊^i:ℕ):ℝ)
  have sq : β^2 ≤ R := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.ceil_pos.mpr hB) i)))
  have hR : 1 ≤ R := (one_le_pow₀ hβ).trans sq
  have lp := (inv_pos.mpr kp).trans_le lower
  have coeff : 10000*M ≤ l*√R :=
    ((div_le_iff₀' (inv_pos.mpr kp)).mp big).trans
      (mul_le_mul lower (Real.le_sqrt_of_sq_le sq) (zero_le_one.trans hβ) lp.le)
  have root : R^(1/8:ℝ) ≤ √R := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have bound := mul_le_mul coeff root (Real.rpow_nonneg (zero_le_one.trans hR) _) (by positivity)
  rw [mul_assoc l,← pow_two,Real.sq_sqrt (zero_le_one.trans hR)] at bound
  change M*R^(1/8:ℝ) ≤ l*R/10000
  rw [le_div_iff₀' (by norm_num),← mul_assoc]
  exact bound

theorem position_cap {r : Run} {j i : ℕ} {p : Period} {X : Cloud}
    {z t : Plane} {θ : ℝ} {W : Patch}
    (hx : r.admissible j p X) (hb : 1 < r.a.B) (hij : i < j) (hr : LargeR r.a)
    (hl : 0 < r.spacing i) (hi : r.spacing i ≤ 1) (hj : r.spacing j ≤ 1)
    (le : r.spacing i ≤ 1.01*r.spacing j) (hc : r.a.cz ≤ r.spacing j)
    (near : ‖t-z‖ ≤ 2*discRadius r.a i)
    (pos : ∀ v ∈ extend (patch (r.a.R i) true),
      ‖W v - (t + rotP θ (triPoint (r.spacing i) v))‖ ≤ r.spacing i*r.a.R i/10000) :
    ∀ v ∈ extend (patch (r.a.R i) true), ‖W v-z‖ ≤ p.L/4 ∧ ‖W v-z‖ ≤ K₀ r.a*r.a.R i := by
  intro v hv
  have base (u) (hu : u ∈ patch (r.a.R i) true) : rad u ≤ 7*r.a.R i := by
    have h : 3*r.a.R i ≤ 4*rad u ∧ 4*rad u ≤ 25*r.a.R i := (mem_filter.mp hu).2
    omega
  have size : rad v ≤ 7*r.a.R i+1 := by
    rcases mem_union.mp hv with h|h
    · exact Nat.le_succ_of_le (base v h)
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := mem_image.mp h
    exact (Swap.spoke_rad u k).2.trans (Nat.succ_le_succ (base u (mem_product.mp hu).1))
  have big : 1 ≤ (r.a.R i:ℝ) := le_trans (by norm_num) (hr i).2
  have ri := zero_le_one.trans big
  have width : (rad v:ℝ) ≤ 8*(r.a.R i:ℝ) := by
    have b : (rad v:ℝ) ≤ 7*(r.a.R i:ℝ)+1 := by exact_mod_cast size
    linarith only [big,b]
  have span : ‖W v-t‖ ≤ 16*r.spacing i*r.a.R i := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (t+rotP θ (triPoint (r.spacing i) v)) _).trans ?_
    rw [add_sub_cancel_left,LinearIsometryEquiv.norm_map]
    linarith only [pos v hv,(Swap.Str.tri_bounds hl v).2,
      mul_le_mul_of_nonneg_left width hl.le,mul_nonneg hl.le ri]
  have bound := (norm_sub_le_norm_sub_add_norm_sub (W v) t z).trans (add_le_add span near)
  unfold discRadius at bound
  have offset := mul_le_mul_of_nonneg_right hc ri
  constructor
  · have mono : r.a.R i ≤ r.a.R j := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 0 < r.a.B) hij.le)
    have grow := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr mono) (Code.spacing_pos hx).le
    rw [hx.1,Params.M,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [bound,offset,grow,mul_le_mul_of_nonneg_right le ri,
      mul_nonneg (Code.spacing_pos hx).le ri]
  · have K : 30 ≤ K₀ r.a := by
      unfold K₀
      linarith only [Gen.spacing_pos (hn _) r.a.w.hm]
    linarith only [bound,offset,mul_le_mul_of_nonneg_right hi ri,
      mul_le_mul_of_nonneg_right hj ri,mul_le_mul_of_nonneg_right K ri,ri]

end Orient.Rec
