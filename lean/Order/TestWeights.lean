import Order.TestLengths
import Order.StripCount

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma strip_weight_step {a : Params} {n k : ℕ} (hk : 1 ≤ k) (hh : 0 < mesh a n k) :
    (∑ m ∈ stripReads a n k, exp (-readCost n m.2)) ≤
      1/500*(1/(k:ℝ)-1/((k+1:ℕ):ℝ)) := by
  let h := mesh a n k
  let s := relativeSize n h
  have hn : h ≤ n := (Swap.Str.mesh_le a n k).trans (Nat.div_le_self _ _)
  have scale : (k:ℝ)+1 ≤ s := by
    have size : h*(1+k) ≤ n :=
      (Nat.mul_le_mul (Swap.Str.mesh_le a n k)
        (show 1+k ≤ 20*(1+k)^2 by nlinarith)).trans (Nat.div_mul_le_self _ _)
    change (k:ℝ)+1 ≤ (n:ℝ)/h
    rw [le_div_iff₀' (Nat.cast_pos.mpr hh),add_comm]
    exact_mod_cast size
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have sp : 0 < s := by linarith only [kp,scale]
  have prod : (k:ℝ)*(k+1) ≤ s^6 := by
    calc
      _ ≤ s*s := mul_le_mul (by linarith only [scale]) scale (by positivity) sp.le
      _ = s^2 := (pow_two s).symm
      _ ≤ s^6 := pow_le_pow_right₀ (by linarith only [kp,scale]) (by decide)
  have card : ((stripReads a n k).card:ℝ) ≤ 2000*s^2 :=
    (Nat.cast_le.mpr (show (stripReads a n k).card ≤ (rectangles a n k).toFinset.card from
      card_image_le)).trans (strip_count hk hh)
  have eq (m : Observation) (hm : m ∈ stripReads a n k) :
      exp (-readCost n m.2) = exp (-readCost n h) := by
    obtain ⟨D,_,rfl⟩ := mem_image.mp hm
    rfl
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  refine (mul_le_mul card (read_weight hh hn).2 (exp_pos _).le (by positivity)).trans ?_
  change 2000*s^2*(1000000*s^8)⁻¹ ≤ _
  calc
    _ = 1/500*(s^6)⁻¹ := by field_simp; norm_num
    _ ≤ 1/500*((k:ℝ)*(k+1))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) prod) (by norm_num)
    _ = _ := by push_cast; field_simp; ring

theorem test_weights {a : Params} {i : ℕ} (hn : 1 ≤ a.R i)
    (meshPos : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k) :
    (∑ m ∈ windows a i, exp (-readCost (a.R i) m.2)) ≤ 1/8 := by
  let n := a.R i
  let N := 12*Nat.clog 2 n
  let f (m : Observation) := exp (-readCost n m.2)
  have nn (m) : 0 ≤ f m := (exp_pos _).le
  have strips : (∑ m ∈ (Icc 1 N).biUnion (stripReads a n), f m) ≤ 1/500 := by
    refine (weight_family _ _ _ nn).trans ?_
    refine (sum_le_sum (s := Icc 1 N) fun k hk =>
      strip_weight_step (mem_Icc.mp hk).1 (meshPos k hk)).trans ?_
    have tel := sum_Ico_sub (fun k : ℕ => -(1/(k:ℝ))) (show 1 ≤ N+1 by omega)
    simp only [neg_sub_neg] at tel
    rw [← mul_sum,← Ico_add_one_right_eq_Icc,tel,Nat.cast_one,div_one]
    exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))
  have base := (weight_union (singles n) (fits n) f nn).trans
    (add_le_add (read_single_cost hn) (read_fit_cost hn))
  exact (weight_union _ _ f nn).trans ((add_le_add base strips).trans (by norm_num))

end Orient.Rec
