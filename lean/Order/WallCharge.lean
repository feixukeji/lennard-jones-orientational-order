import Order.FrameTest

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol

def chargeScale (A P L : ℝ) := (4*A*2048^2*(1+P+L+64*90720))^26

theorem wall_charge {N : ℕ} {A P L C : ℝ} (ha : 0 < A) (hp : 0 ≤ P)
    (hl : 0 ≤ L) (hc : 0 ≤ C) (F X Y : Fin N → ℝ) (f : ∀ j, 0 ≤ F j)
    (x : ∀ j, 0 ≤ X j) (y : ∀ j, 0 ≤ Y j) (pay : (∑ j, (F j)^26) ≤ C*N) :
    (∑ j, (A*2048^2*(P+L*F j + 64*90720*(X j+Y j)))^26) ≤
      chargeScale A P L * ((1+C)*N + ∑ j, (X j)^26) +
      chargeScale A P L * ((1+C)*N + ∑ j, (Y j)^26) := by
  have max_pow (s t : ℝ) : (max s t)^26 ≤ s^26 + t^26 := by
    rcases max_choice s t with e | e
    · rw [e]; exact le_add_of_nonneg_right (by positivity)
    · rw [e]; exact le_add_of_nonneg_left (by positivity)
  have sc : 0 ≤ chargeScale A P L := by unfold chargeScale; positivity
  have each (j : Fin N) :
      (A*2048^2*(P+L*F j + 64*90720*(X j+Y j)))^26 ≤
        chargeScale A P L * (1+(F j)^26+((X j)^26+(Y j)^26)) := by
    let t := max (max 1 (F j)) (max (X j) (Y j))
    have ht : 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have hf : F j ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    have hx : X j ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have hy : Y j ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have bound : P+L*F j + 64*90720*(X j+Y j) ≤ 4*(1+P+L+64*90720)*t := by
      linarith only [le_mul_of_one_le_right hp ht,mul_le_mul_of_nonneg_left hf hl,
        hx,hy,ht,hp,mul_nonneg hl (zero_le_one.trans ht)]
    have scaled : A*2048^2*(P+L*F j + 64*90720*(X j+Y j)) ≤
        4*A*2048^2*(1+P+L+64*90720)*t :=
      (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ A*2048^2)).trans_eq (by ring)
    have power : t^26 ≤ 1+(F j)^26+((X j)^26+(Y j)^26) := by
      simpa only [one_pow] using (max_pow (max 1 (F j)) (max (X j) (Y j))).trans
        (add_le_add (max_pow 1 (F j)) (max_pow (X j) (Y j)))
    have fj := f j
    have xj := x j
    have yj := y j
    refine (pow_le_pow_left₀ (by positivity) scaled 26).trans ?_
    rw [mul_pow _ t]
    exact mul_le_mul_of_nonneg_left power sc
  refine (sum_le_sum (s := univ) (fun j _ => each j)).trans ?_
  rw [← mul_sum,← mul_add]
  apply mul_le_mul_of_nonneg_left _ sc
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hn := Nat.cast_nonneg (α := ℝ) N
  linarith only [pay,hn,mul_nonneg hc hn]

end Orient.Vib.Block
