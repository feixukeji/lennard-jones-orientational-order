import Order.GasEnergyImages

noncomputable section
open LJ LJ.Local LJ.Exp Finset
open scoped Classical
namespace Orient.Evo.Gas
open Thin

variable {k : ℕ} {p : Period} {x : Args k} {η : ℝ}

lemma kd_pack (hη : 0 < η) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {ι : Type} (S : Finset ι) (y : ι → Plane), Sep η y S → ∀ z,
      ∑ i ∈ S, kd 6 (y i-z) ≤ B := by
  obtain ⟨B,_,b,_⟩ := packing_all hη
  refine ⟨max B 1,le_max_right _ _,fun {_} S y h z => ?_⟩
  refine le_trans ?_ ((b S y h z).trans (le_max_left _ _))
  refine sum_le_sum fun i _ => ?_
  rw [kd_six,show (6:ℕ) = 2*3 by decide,pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_nonneg (y i-z)]) _)

private def lift (p : Period) (x : Args k) {ι : Type} (v : ι → Lattice) (i : Fin k × ι) :=
  x i.1+p.shift (v i.2)

private lemma lifted {ι : Type} {v : ι → Lattice}
    (hL : η ≤ p.L) (hx : ∀ i j, i ≠ j → η < sepDist p (x i) (x j))
    (hv : Function.Injective v) (S : Finset (Fin k × ι)) : Sep η (lift p x v) S := by
  intro i _ j _ h
  unfold lift
  by_cases e : i.1 = j.1
  · rw [e,add_sub_add_left_eq_sub,← p.shift_sub]
    exact hL.trans (Swap.shift_large p (sub_ne_zero.mpr fun ev => h (Prod.ext e (hv ev))))
  rw [add_sub_add_comm,← p.shift_sub]
  exact (hx i.1 j.1 e).le.trans (p.sep_le _ _ _)

private lemma pack_images {ι : Type} (v : ι → Lattice) (z : Plane) {B : ℝ}
    (h : ∀ S : Finset (Fin k × ι), ∑ i ∈ S, kd 6 (lift p x v i-z) ≤ B) :
    ∑ i, images p v (kd 6) (x i-z) ≤ B := by
  let f := fun i => kd 6 (lift p x v i-z)
  have nn (i) : 0 ≤ f i := (kd_pos _ _).le
  have sm := summable_of_sum_le nn h
  have b := Real.tsum_le_of_sum_le nn h
  rw [sm.tsum_prod,tsum_fintype] at b
  refine le_trans (le_of_eq ?_) b
  refine sum_congr rfl fun i _ => tsum_congr fun a => ?_
  simp only [f,lift,add_sub_right_comm]

lemma packed {B : ℝ}
    (b : ∀ {ι : Type} (S : Finset ι) (y : ι → Plane), Sep η y S → ∀ z,
      ∑ i ∈ S, kd 6 (y i-z) ≤ B)
    (hL : η ≤ p.L) (hx : ∀ i j, i ≠ j → η < sepDist p (x i) (x j)) (z : Plane) :
    ∑ i, envelope 6 p (x i-z) ≤ B :=
  pack_images (p := p) (x := x) id z fun S =>
    b S _ (lifted hL hx Function.injective_id S) _

lemma remote_sym (hp : 4 < p.L) (u v : Plane) :
    images p (Subtype.val : Remote → Lattice) (kd 6) (u-v) =
      images p (Subtype.val : Remote → Lattice) (kd 6) (v-u) := by
  rw [← images_sub _ (envelope_sum hp (by norm_num : (2:ℝ) < 6)),
    Pi.sub_apply,Pi.sub_apply,kd_six (u-v),kd_six (v-u),norm_sub_rev u v]
  congr 1
  unfold images
  conv_rhs => rw [← (Equiv.neg Lattice).tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [id_eq,Equiv.neg_apply,p.shift_neg,kd_six]
  rw [← norm_neg (u-v+p.shift i),show -(u-v+p.shift i) = v-u+ -p.shift i by abel]

lemma near_pair {z : Plane} {r : ℝ} (ball : ∀ i, x i ∈ Metric.closedBall z r) (i j) :
    ‖x i-x j‖ ≤ 2*r := by
  have d (i) : ‖x i-z‖ ≤ r := by simpa [dist_eq_norm] using ball i
  have h := norm_sub_le (x i-z) (x j-z)
  rw [sub_sub_sub_cancel_right] at h
  linarith [d i,d j]

lemma near_sep {z : Plane} {r : ℝ} (hR : 8*r ≤ p.L)
    (ball : ∀ i, x i ∈ Metric.closedBall z r)
    (hx : ∀ i j, i ≠ j → η < ‖x i-x j‖) :
    ∀ i j, i ≠ j → η < sepDist p (x i) (x j) := by
  intro i j ne
  have h := d_short (p := p) (x := x i) (y := x j) (v := 0)
    (by rw [p.shift_zero,add_zero]; linarith [p.pos,near_pair ball i j])
  rw [p.shift_zero,add_zero] at h
  exact (hx i j ne).trans_eq h.symm

-- All noncentral images lie beyond a common disc. Use the sharp
-- sixth-power packing tail once, on the entire family of lifted labels.
lemma remote_row (hη : 0 < η) (hL : 10+η ≤ p.L)
    {z : Plane} {r : ℝ} (hR : 8*r ≤ p.L)
    (ball : ∀ i, x i ∈ Metric.closedBall z r)
    (hx : ∀ i j, i ≠ j → η < sepDist p (x i) (x j)) (a : Fin k) :
    ∑ i, images p (Subtype.val : Remote → Lattice) (kd 6) (x i-x a) ≤
      (2/(min 1 η)^2) / (1+r-‖x a-z‖)^4 := by
  let ρ := min 1 η
  let R := 1+r+ρ
  let Y := lift p x (Subtype.val : Remote → Lattice)
  have hρ : 0 < ρ := lt_min one_pos hη
  have d : ‖x a-z‖ ≤ r := by simpa [dist_eq_norm] using ball a
  have hr := (norm_nonneg _).trans d
  have h : ρ ≤ R := by unfold R; linarith
  have far (i : Fin k × Remote) : R ≤ ‖Y i-x a‖ := by
    have ne : i.2.val ≠ 0 := by simpa using i.2.property
    have hs := Swap.shift_large p ne
    have t := norm_sub_le (x i.1+p.shift i.2.val-x a) (x i.1-x a)
    rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at t
    unfold R Y lift
    linarith [near_pair ball i.1 a,show ρ ≤ 1 from min_le_left _ _]
  refine pack_images _ _ fun S => ?_
  have sep : Sep ρ Y S := by
    have h' := lifted (p := p) (by linarith : η ≤ p.L) hx
      (v := (Subtype.val : Remote → Lattice)) Subtype.val_injective S
    exact fun i hi j hj ne => (min_le_right _ _).trans (h' i hi j hj ne)
  refine le_trans ?_ ((sum_inv_six_le hρ h S Y sep (x a) (fun i _ => far i)).trans ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [kd_six]
    have hp := hρ.trans_le (h.trans (far i))
    exact inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le (by linarith) _)
  have hd : 0 < 1+r-‖x a-z‖ := by linarith
  have hd' : 1+r-‖x a-z‖ ≤ R-ρ/2 := by unfold R; linarith [norm_nonneg (x a-z)]
  rw [div_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 4) (sq_nonneg ρ))

end Orient.Evo.Gas
