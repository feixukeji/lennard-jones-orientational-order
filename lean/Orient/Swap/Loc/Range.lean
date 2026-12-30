import Orient.Swap.Loc.Stars
import Orient.Swap.Loc.Centres

/-! The old tests confine all incidences, including the extra spoke ends. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {p : Period} {z : Plane} {X Y C A : Cloud} {a : Params} {i : ℕ}
  {l : ℕ → ℝ} {f F : Patch}

structure TestScale (a : Params) : Prop where
  cz : a.cz ∈ Ioc (0:ℝ) 1
  τ : a.τ ∈ Ioc (0:ℝ) 1
  small : a.C₁*a.lam ∈ Ioc (0:ℝ) 1

lemma test_scale (w : Window) : ∀ᶠ a in table w, TestScale a := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  have c := after (by decide : 18 < 26) (fun x => x 13)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 13 ≠ j)])
  filter_upwards [c,knobs_large (by decide : 4 < 26) 1,knobs_large (by decide : 7 < 26) 1,
    knobs_large (by decide : 13 < 26) 1] with x b d t k
  have small {y : ℝ} (h : 1 < y) : y⁻¹ ∈ Ioc (0:ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans h),inv_le_one_of_one_le₀ h.le⟩
  have e := zero_lt_one.trans k
  have r := e.trans b
  exact .of_forall fun β _ _ => ⟨small d,small t,show 0 < x 13*(x 18)⁻¹ by positivity,
    show x 13*(x 18)⁻¹ ≤ 1 by rw [← div_eq_mul_inv]; exact (div_le_one r).mpr b.le⟩

lemma spacing_range {U : Correction} {j : ℕ} (v : a.Valid) (sp : (run a U).Spaced j)
    (h : i ≤ j) : (run a U).spacing i ∈ Ioc (0:ℝ) (K₀ a) := by
  have low : 1 < a.tlo := v.2.2.2.1
  have t := low.trans_le (sp.1 i h).1.1
  have hn := Concrete.hn a.w
  have hm := a.w.hm
  refine ⟨Exp.ell_pos hn hm (zero_lt_one.trans t),(Exp.ell_le hn hm t.le).trans ?_⟩
  unfold K₀
  linarith [Gen.spacing_pos hn hm]

lemma tri_radius (x : ℝ) (hx : 0 < x) (v : Lattice) :
    ‖triPoint x v‖ ≤ 2*x*rad v := by
  have h₁ : |(v.1:ℝ)| ≤ rad v := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (le_max_left _ _)
  have h₂ : |(v.2:ℝ)| ≤ rad v := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (le_max_right _ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_triPoint_sq,hexNat_cast,show (2*x*rad v)^2 = x^2*(4*(rad v:ℝ)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have b := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have c := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at b c
  nlinarith [sq_nonneg ((v.1:ℝ)-v.2)]

lemma ext_radius {R : ℕ} (hr : 1 ≤ R) {v : Lattice} (hv : v ∈ extend (patch R true)) :
    rad v ≤ 8*R := by
  have t (w) (hw : w ∈ patch R true) : 4*rad w ≤ 25*R := (Finset.mem_filter.mp hw).2.2
  rcases Finset.mem_union.mp hv with h|h
  · have := t _ h; omega
  obtain ⟨⟨w,k⟩,hw,rfl⟩ := Finset.mem_image.mp h
  have := t w (Finset.mem_product.mp hw).1
  have := spoke_rad w k
  dsimp only
  omega

def reach (a : Params) (i : ℕ) := 32*K₀ a*a.R i

lemma reach_ge (hr : 1 ≤ (a.R i:ℝ)) (hl : l i ∈ Ioc (0:ℝ) (K₀ a)) :
    (a.R i:ℝ) ≤ K₀ a*a.R i ∧ l i ≤ K₀ a*a.R i :=
  ⟨le_mul_of_one_le_left (by positivity) (K_large a),
    hl.2.trans (le_mul_of_one_le_right (zero_le_one.trans (K_large a)) hr)⟩

lemma term_range (s : TestScale a) (hr : 1 ≤ (a.R i:ℝ)) (hl : l i ∈ Ioc (0:ℝ) (K₀ a))
    (h : centreTerm a l i p C A f z z F ≠ 0) :
    ‖z - centre (a.R i) p (z,C,f)‖ ≤ 2*a.R i ∧
    ∀ v ∈ extend (patch (a.R i) true), ‖F v-z‖ ≤ reach a i - 2*l i := by
  let R := (a.R i:ℝ)
  let ν : Channel := (z,C,f)
  let t := centre (a.R i) p ν
  have rp := zero_lt_one.trans_le hr
  have cp := s.cz.1
  have pos := s.small.1
  have b : ‖z-t‖ ≤ 2*R := by
    have off := right_ne_zero_of_mul (left_ne_zero_of_mul
      (right_ne_zero_of_mul (right_ne_zero_of_mul h)))
    exact (cap_support (by positivity) off).trans (by
      unfold R
      nlinarith [mul_le_of_le_one_left rp.le s.cz.2])
  refine ⟨b,fun v hv => ?_⟩
  have reg : regularity a i F (motion (a.R i) (l i) p ν) ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have w := Finset.prod_ne_zero_iff.mp
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul reg))) v hv
  have rho : (a.R i:ℝ)^(1/8:ℝ) ≤ R :=
    (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have u := (cap_support (by positivity) w).trans
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) s.small.2).trans rho)
      (by norm_num))
  have radle : (rad v:ℝ) ≤ 8*a.R i := by
    exact_mod_cast ext_radius (by exact_mod_cast hr) hv
  have a₁ := (tri_radius _ hl.1 v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hl.2 (by norm_num : (0:ℝ) ≤ 2)) radle
      (by positivity) (by have := K_large a; linarith))
  have a₂ : ‖motion (a.R i) (l i) p ν v-t‖ ≤ 2*K₀ a*(8*a.R i) := by
    rw [motion,show centre (a.R i) p ν = t from rfl,add_sub_cancel_left,
      LinearIsometryEquiv.norm_map]
    exact a₁
  rw [Pi.sub_apply] at u
  obtain ⟨k₁,k₂⟩ := reach_ge hr hl
  rw [norm_sub_rev] at b
  unfold reach
  unfold R at b u
  linarith [norm_sub_le_norm_sub_add_norm_sub (F v) (motion (a.R i) (l i) p ν v) z,
    norm_sub_le_norm_sub_add_norm_sub (motion (a.R i) (l i) p ν v) t z]

end Orient.Swap
