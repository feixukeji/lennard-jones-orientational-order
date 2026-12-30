import Orient.Evo.Low.Truncate
import Orient.Evo.Low.Pairs

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Low
open Concrete

lemma offset_card {R : ℝ} (h : 1 ≤ R) : ((offsets R).card:ℝ) ≤ (7*R)^2 := by
  have d : offsets R ⊆ Concrete.box ⌈2*R⌉₊ := fun _ hv =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
  refine (Nat.cast_le.mpr (Finset.card_le_card d)).trans ?_
  rw [Concrete.box,Finset.card_product,Int.card_Icc,Nat.cast_mul,← pow_two]
  apply pow_le_pow_left₀ (by positivity)
  have e (n : ℕ) : ((n:ℤ)+1 - -(n:ℤ)).toNat = 2*n+1 := by omega
  rw [e]
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*R by linarith)]

lemma tri_zero (l : ℝ) : triPoint l 0 = 0 := by ext i; fin_cases i <;> simp [triPoint]

lemma lattice_sep {l η : ℝ} (he : η < l) (hl : 0 < l) {i j : Lattice} (ne : i ≠ j) :
    η < ‖triPoint l i - triPoint l j‖ := by
  rw [triPoint_sub,norm_scaled hl.le]
  exact he.trans_le (le_mul_of_one_le_right hl.le (norm_one _ (sub_ne_zero.mpr ne)))

def errConst (R : ℝ) := (14*R)^2 * 64

variable {R l η L b : ℝ} {U : Correction}

lemma phi_bound (op : opBound η L U 2 b) (hb : b ≤ 1) (hl : 0 < l) (he : η < l)
    (hr : 1 ≤ R) (k : ℕ) :
    |Concrete.phi U (offsets (R*2^(k+1))) (k+1) (triPoint l)| ≤
      errConst R * ((1:ℝ)/16)^k := by
  let t := (2:ℝ)^k
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have tp : 0 < t := by linarith
  let I := offsets (R*(2*t))
  have ne : (0:Lattice) ∉ I := fun e => (mem_offsets.mp e).1 rfl
  have h : 1 ≤ R*(2*t) := one_le_mul_of_one_le_of_one_le hr (by linarith)
  rw [Concrete.phi,ite_eq_right (Nat.succ_ne_zero _),pow_succ',
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),insertion_rank _ (tri_zero l),
    insertion_rank _ (tri_zero l)]
  have same (v) (_ : v ∈ I) (d : sepDist none (triPoint l v) (triPoint l 0) < t/2) :
      radiusWeight (triPoint l) (2*t) v = radiusWeight (triPoint l) t v := by
    rw [sepDist,tri_zero,sub_zero] at d
    unfold radiusWeight
    rw [flat (by linarith) (by linarith : ‖triPoint l v‖ ≤ 2*t/2),flat (by linarith) d.le]
  have q := truncate op none (by simp) (triPoint l) 0 ne
    (fun _ _ _ _ n => lattice_sep he hl n)
    (u := radiusWeight (triPoint l) (2*t)) (v := radiusWeight (triPoint l) t)
    (fun i _ => radius_mem _ _ i) (fun i _ => radius_mem _ _ i)
    (t := t/2) (by positivity) same hb
  have e : @increment Lattice (fun a b => Classical.propDecidable (a = b)) =
      @increment Lattice inferInstance := by rw [Subsingleton.elim
        (fun a b : Lattice => Classical.propDecidable (a = b)) (inferInstance : DecidableEq Lattice)]
  rw [e] at q
  refine q.trans ?_
  refine (mul_le_mul_of_nonneg_right (offset_card h) (by positivity)).trans_eq ?_
  rw [show ((1:ℝ)/16)^k = (t^4)⁻¹ by unfold t; rw [← pow_mul,mul_comm,pow_mul,one_div,inv_pow]; norm_num]
  unfold errConst
  field_simp
  ring

lemma tail_geo {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ k : ℕ, |f (k+1)| ≤ C*(1/16:ℝ)^k) (K : ℕ) :
    |(∑' k, f k) - ∑ k ∈ Finset.range (K+1), f k| ≤ 2*C/((2:ℝ)^K)^4 := by
  have summ := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  have s : Summable f := (summable_nat_add_iff 1).mp <| Summable.of_norm_bounded
    (summ.mul_left C) fun k => by rw [Real.norm_eq_abs]; exact h k
  rw [← s.sum_add_tsum_nat_add (K+1),add_sub_cancel_left,← Real.norm_eq_abs]
  have b := ((summable_nat_add_iff (K+1)).mpr s).norm
  refine (norm_tsum_le_tsum_norm b).trans ((b.tsum_le_tsum ?_
    ((summ.mul_left ((1/16:ℝ)^K)).mul_left C)).trans ?_)
  · intro n
    rw [Real.norm_eq_abs,← add_assoc,← pow_add,add_comm K n]
    exact h (n+K)
  rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  rw [show ((1:ℝ)/16)^K = ((2^K:ℝ)^4)⁻¹ by rw [← pow_mul,mul_comm,pow_mul,one_div,inv_pow]; norm_num]
  field_simp
  linarith

lemma site_cut {a : Params} (op : opBound η L U 2 b) (hb : b ≤ 1)
    (hl : 0 < l) (he : η < l) (hr : 1 ≤ listRadius a) (cover : 2 ≤ listRadius a*l)
    (K : ℕ) :
    |site a U l - value (listRadius a) U (triPoint l) K| ≤
      2*errConst (listRadius a)/((2:ℝ)^K)^4 := by
  have h (v) : ‖Rigid.T v‖ ≤ listRadius a*‖triPoint l v‖ := by
    rw [norm_scaled hl.le,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  rw [← collapse (tri_zero l) (by linarith : 0 < listRadius a) h]
  exact tail_geo (f := fun k => Concrete.phi U (offsets (listRadius a * 2^k)) k (triPoint l))
    (phi_bound op hb hl he hr) K

end Orient.Evo.Low
