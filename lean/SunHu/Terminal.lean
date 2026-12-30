import SunHu.MarkAverage

/-! §9.1. The comparison after a uniformly random translation.
The two geometric inputs are separation on the exceptional event
and the actual six-neighbor test on its complement. -/
open LJ LJ.Local MeasureTheory Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid
open Evo

def Separated (r : ℝ) (X : Config) :=
  ∀ x ∈ X.1, ∀ y ∈ X.1, x ≠ y → r ≤ ‖x-y‖

theorem Separated.shift {r : ℝ} {X : Config} (h : Separated r X) (z : Plane) :
    Separated r (X.shift z) := by
  intro x a y b e
  have t (u) : u ∈ (X.shift z).1 ↔ u-z ∈ X.1 := by
    simpa using X.mem_shift (x:=u-z) (z:=z)
  simpa using h _ ((t _).mp a) _ ((t _).mp b) (fun a => e (sub_left_injective a))

theorem Separated.unit {r : ℝ} {X : Config} (h : Separated r X) {n : ℕ}
    (hp : 0 < (n:ℝ)) (hn : 2/(n:ℝ) < r) : N X ≤ (n:ℝ)^2 := by
  let T := (tile 1).points X
  let x := fun i => (T.equivFin.symm i).val
  have m (i) := (Window.mem_points _ _ _).mp (T.equivFin.symm i).property
  obtain ⟨f,k⟩ := Spec.bins (z:=0) (x:=x) zero_lt_one hp (fun i => (m i).2)
  have u : Function.Injective f := by
    intro i j e
    by_contra t
    have d : x j ≠ x i := fun w => t (T.equivFin.symm.injective (Subtype.ext w.symm))
    have b := h (x j) (m j).1 (x i) (m i).1 d
    linarith [k _ _ e]
  have b := Fintype.card_le_of_injective _ u
  simp only [Fintype.card_fin,Fintype.card_fun] at b
  change (T.card:ℝ) ≤ (n:ℝ)^2
  exact_mod_cast (show T.card ≤ n^2 from b)

theorem Separated.box {r : ℝ} {X : Config} (h : Separated r X) {n : ℕ}
    (hp : 0 < (n:ℝ)) (hn : 2/(n:ℝ) < r) (s : ℕ) :
    Count s X ≤ (n:ℝ)^2*s^2 := by
  rw [count_as_sum]
  apply le_trans (b:=∑ _ ∈ range s, ∑ _ ∈ range s, (n:ℝ)^2)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => (h.shift _).unit hp hn)
  simp only [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)

variable (p : Evo.Period) (l q : ℝ) (s : ℕ) (X Y : Config)
theorem clean_mean (a : Clean l q (p.extend Y))
    (lp : 0 < l) (qn : 0 ≤ q) (b : q ≤ 1/1000) :
    (∫ z, defect l q s (p.randomize Y z) ∂p.uniform) ≤
      132192 * ∫ z, total (error l q) (tile s) (p.randomize Y z) ∂p.uniform := by
  obtain ⟨ω,u,m⟩ := a.total lp qn b
  obtain ⟨i,e⟩ := (loss_weight l q u).average p (tile s) Y
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => defect_nonneg _ _ _ _)) i
    (ae_of_all _ fun _ => defect_le u _ _ _ _)).trans
  rw [e,((error_weight l q).average p (tile s) Y).2,mul_left_comm (132192:ℝ)]
  exact mul_le_mul_of_nonneg_left m (div_nonneg measureReal_nonneg p.area_pos.le)

theorem mean_scale :
    (∫ z, total (error l q) (tile s) (p.randomize X z) ∂p.uniform) =
      (∫ z, strain l q (p.randomize X z) ∂p.uniform)*s^2 := by
  change _ = (∫ z, total (error l q) (tile 1) (p.randomize X z) ∂p.uniform)*_
  have v (a : ℝ) (h : 0 ≤ a) : volume.real (tile a).carrier = a^2 := by
    rw [measureReal_def,show volume (tile a).carrier = _ from volume_square 0 h,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [((error_weight l q).average p (tile s) X).2,
    ((error_weight l q).average p (tile 1) X).2,v _ (Nat.cast_nonneg _),v _ zero_le_one]
  ring

theorem phase_integrable (D : ℝ) :
    Integrable (phaseCost p D s X Y) p.uniform := by
  have a := (unit_weight.average p (enlarged s D) (p.deltaConfig X Y)).1
  unfold phaseCost
  simpa only [p.delta_shift,total,sum_const,nsmul_eq_mul,mul_one] using! a


def Penalizes (K : ℝ) := ∀ (l q : ℝ), 0 < l → 0 ≤ q → q ≤ 1 →
  ∀ (s : ℕ) (X Y : Config) (F : Finset Plane), Edits l s X Y F →
  total (error l q) (tile s) Y ≤ total (error l q) (tile s) X + K*F.card

theorem good_end {C K D : ℝ}
    (k : Penalizes K) (b₁ : 132192 ≤ C) (b₂ : 132192*K ≤ C)
    (fits : 2*s+1.3*l ≤ D*s) (a : Clean l q (p.extend Y))
    (lp : 0 < l) (qn : 0 ≤ q) (b : q ≤ 1/1000) :
    (∫ z, defect l q s (p.randomize Y z) ∂p.uniform) ≤
      C*((∫ z, strain l q (p.randomize X z) ∂p.uniform)*s^2 +
        ∫ z, phaseCost p D s X Y z ∂p.uniform) := by
  have i := ((error_weight l q).average p (tile s) X).1
  have j := (phase_integrable p s X Y D).const_mul K
  have e : (∫ z, total (error l q) (tile s) (p.randomize Y z) ∂p.uniform) ≤
      ∫ z, total (error l q) (tile s) (p.randomize X z) + K * phaseCost p D s X Y z ∂p.uniform := by
    apply integral_mono ((error_weight l q).average p (tile s) Y).1 (i.add j)
    intro z
    apply k l q lp qn (by linarith) s (p.randomize X z) (p.randomize Y z)
      (changes (enlarged s D) (p.randomize X z) (p.randomize Y z))
    intro x h non
    by_contra e
    exact non ((change_mem _ _ _ _).mpr ⟨mem_closedBall_zero_iff.mpr (h.trans fits),e⟩)
  rw [integral_add i j,integral_const_mul,mean_scale p l q s X] at e
  apply (clean_mean p l q s Y a lp qn b).trans
  apply (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 132192)).trans
  rw [mul_add,mul_add C,←mul_assoc (132192:ℝ) K]
  exact add_le_add (mul_le_mul_of_nonneg_right b₁
    (mul_nonneg (integral_nonneg fun _ => strain_nn _ _ _) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right b₂ (integral_nonneg fun _ => Nat.cast_nonneg _))

end SunHu.Rigid
