import Order.TestWindows
import Orient.Evo.Winding

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def readCost (n h : ℕ) := 32 + 8*log (relativeSize n h)

lemma read_weight {n h : ℕ} (hh : 0 < h) (hn : h ≤ n) :
    0 < relativeSize n h ∧
    exp (-readCost n h) ≤ (1000000*(relativeSize n h)^8)⁻¹ := by
  have one : 1 ≤ relativeSize n h :=
    (one_le_div (Nat.cast_pos.mpr hh : (0:ℝ) < h)).mpr (Nat.cast_le.mpr hn)
  have pos := zero_lt_one.trans_le one
  refine ⟨pos,?_⟩
  have c : (1000000:ℝ) ≤ exp 32 := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) 32
    rw [← exp_nat_mul] at e
    norm_num at e
    linarith
  rw [readCost,exp_neg,exp_add,show (8:ℝ) = ↑(8:ℕ) by norm_num,
    exp_nat_mul,exp_log pos]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right c (by positivity))

lemma singles_card {n : ℕ} (hn : 1 ≤ n) : ((singles n).card:ℝ) ≤ 289*(n:ℝ)^2 := by
  have base (v) (hv : v ∈ patch n true) : rad v ≤ 7*n :=
    Evo.mem_box.mp (mem_filter.mp hv).1
  have sub : extend (patch n true) ⊆ Concrete.box (8*n) := by
    intro v hv
    apply Evo.mem_box.mpr
    rcases mem_union.mp hv with h|h
    · have := base v h
      omega
    obtain ⟨⟨u,k⟩,m,rfl⟩ := mem_image.mp h
    have := base u (mem_product.mp m).1
    exact (Swap.spoke_rad u k).2.trans (by omega)
  have count : (Concrete.box (8*n)).card ≤ 289*n^2 := by
    have card (m : ℕ) : (Concrete.box m).card = (2*m+1)^2 := by
      rw [Concrete.box,card_product,Int.card_Icc,← pow_two]
      congr 1
      omega
    rw [card,show 289*n^2 = (17*n)^2 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  exact_mod_cast (show (singles n).card ≤ 289*n^2 from
    card_image_le.trans ((card_le_card sub).trans count))

lemma weight_union {α : Type} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (nn : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x :=
  (le_add_of_nonneg_right (sum_nonneg (s := s ∩ t) (fun x _ => nn x))).trans_eq
    sum_union_inter

lemma weight_family {α : Type} [DecidableEq α] {ι : Type} (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (nn : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (weight_union _ _ _ nn).trans (add_le_add le_rfl ih)

lemma read_single_cost {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ singles n, exp (-readCost n m.2)) ≤ 1/128 := by
  have eq (m : Observation) (h : m ∈ singles n) :
      exp (-readCost n m.2) = exp (-readCost n 1) := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    rfl
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  refine (mul_le_mul (singles_card hn) (read_weight one_pos hn).2 (exp_pos _).le (by positivity)).trans ?_
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [relativeSize,Nat.cast_one,div_one]
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_le_pow_right₀ one (by decide : 2 ≤ 8),sq_nonneg (n:ℝ)]

lemma read_fit_cost {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ fits n, exp (-readCost n m.2)) ≤ 1/128 := by
  have eq (m : Observation) (h : m ∈ fits n) :
      exp (-readCost n m.2) = exp (-readCost n n) := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    rfl
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  have card : ((fits n).card:ℝ) ≤ 4 := by
    exact_mod_cast (show (fits n).card ≤ 4 from card_image_le.trans (by decide : fitDirs.card ≤ 4))
  refine (mul_le_mul card (read_weight hn le_rfl).2 (exp_pos _).le (by norm_num)).trans ?_
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  norm_num [relativeSize,pos.ne']

end Orient.Rec
