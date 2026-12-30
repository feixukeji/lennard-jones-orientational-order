import Order.StripMembers

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma flatMap_count {α β : Type} {L : List α} {f : α → List β} {p q : ℕ}
    (len : L.length ≤ p) (each : ∀ x, (f x).length ≤ q) :
    (L.flatMap f).length ≤ p*q := by
  refine le_trans ?_ (Nat.mul_le_mul_right q len)
  clear len
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (each x)

theorem strip_count {a : Params} {n k : ℕ} (hk : 1 ≤ k) (hh : 0 < mesh a n k) :
    ((rectangles a n k).toFinset.card:ℝ) ≤ 2000*((n:ℝ)/mesh a n k)^2 := by
  have ends (side : Bool) : (strip n k side).1 ≤ 5*n ∧ (strip n k side).2 ≤ 5*n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨_,inner,_,outer,_⟩ := Swap.Str.bounds n j
    have le : (strip n (j+1) side).1 ≤ (strip n (j+1) side).2 := Nat.le_add_right _ _
    change (strip n (j+1) side).1 ≤ 5*n ∧ (strip n (j+1) side).2 ≤ 5*n
    cases side <;> omega
  let h := mesh a n k
  let M := 10*n/h
  have hn : h ≤ n := (Swap.Str.mesh_le a n k).trans (Nat.div_le_self _ _)
  have one : 1 ≤ M := (Nat.le_div_iff_mul_le hh).mpr (by rw [one_mul]; exact hn.trans (by omega))
  have cut (lo hi : ℤ) (span : (hi-lo).toNat ≤ 10*n) : (pieces h lo hi).length ≤ M := by
    let m := max 1 ((hi-lo).toNat/h)
    have hm : m ≤ M := max_le one (Nat.div_le_div_right span)
    simp only [pieces,List.length_map]
    change ((range m).toList.flatMap (fun i : ℕ => [(i:ℤ)])).length ≤ M
    refine le_trans (flatMap_count (p := m) (q := 1) (by simp) (fun _ => le_rfl)) ?_
    rwa [mul_one]
  have count : (rectangles a n k).length ≤ 2*(2*(M*(M*(2*2)))) := by
    unfold rectangles
    dsimp only
    refine flatMap_count (le_refl 2) fun side => ?_
    refine flatMap_count (le_refl 2) fun short => ?_
    let d := strip n k side
    let r := if short then (d.1:ℤ) else (d.2:ℤ)
    have lim : d.1 ≤ 5*n ∧ d.2 ≤ 5*n := ends side
    have row : (r-(1-r)).toNat ≤ 10*n := by unfold r; split <;> omega
    have col : ((d.2:ℤ)-d.1).toNat ≤ 10*n := by omega
    refine flatMap_count (cut _ _ row) fun _ => ?_
    refine flatMap_count (cut _ _ col) fun _ => ?_
    exact flatMap_count (le_refl 2) fun _ => le_rfl
  have card : (rectangles a n k).toFinset.card ≤ 16*M^2 :=
    ((List.toFinset_card_le _).trans count).trans_eq (by ring)
  have ratio : (M:ℝ) ≤ 10*((n:ℝ)/h) := by
    rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hh)]
    exact_mod_cast Nat.div_mul_le_self (10*n) h
  calc
    _ ≤ 16*(M:ℝ)^2 := by exact_mod_cast card
    _ ≤ 16*(10*((n:ℝ)/h))^2 := by gcongr
    _ = 1600*((n:ℝ)/h)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end Orient.Rec
