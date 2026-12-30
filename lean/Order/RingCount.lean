import Order.RingLabels

noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Rec
open Concrete Vib.Pinned

theorem ring_count {r : Run} {j i : ℕ} {b : Record} {p : Period} (c : Plane)
    (he : 0 < r.a.η) (hl : r.spacing j ≤ 1) (hr : LargeR r.a)
    (apart : Apart p r.a.η univ b.lift) :
    ((ringIndices r j p b i c).card:ℝ) ≤ 60*(400/r.a.η+5)^2*(r.a.R i:ℝ)^3 := by
  let R := r.a.R i
  let S := ringSites r j p b i c
  have one : 1 ≤ (R:ℝ) := (by norm_num : (1:ℝ) ≤ 4096^4).trans (hr i).2
  have near (u) (hu : u ∈ S) : sepDist p (b.lift u) c < 100*(R:ℝ) := by
    rw [p.sep_symm]
    refine ((mem_filter.mp hu).2.2).trans_lt ?_
    change 100000*((R:ℝ)*r.spacing j/1024) < _
    linarith only [one,mul_le_of_le_one_right (Nat.cast_nonneg R) hl]
  have sites : (S.card:ℝ) ≤ (400/r.a.η+5)^2*(R:ℝ)^2 := by
    refine (period_count he (by positivity : 0 ≤ 100*(R:ℝ))
      (apart.mono (subset_univ S)) near).trans ?_
    rw [← mul_pow,add_mul]
    exact pow_le_pow_left₀ (by positivity) (add_le_add (le_of_eq (by ring))
      (le_mul_of_one_le_right (by norm_num) one)) 2
  have levels : r.a.topBit i < R :=
    Nat.lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4096)).trans
      (small_bit (i := i) hr le_rfl))
  let code (d : TestIndex b (r.a.topBit j)) := ((d.1,d.2.1.val),d.2.2.val)
  have count : (ringIndices r j p b i c).card ≤ ((S ×ˢ range R) ×ˢ range 60).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro d hd
      obtain ⟨hu,hk⟩ := (mem_filter.mp hd).2
      have tests : (tests (2^d.2.1.val)).length ≤ 60 :=
        (Fintype.card_fin _).symm.trans_le (Vib.Mod.test_count d.2.1.val)
      exact mem_product.mpr ⟨mem_product.mpr ⟨hu,mem_range.mpr (hk.trans_lt levels)⟩,
        mem_range.mpr (d.2.2.isLt.trans_le tests)⟩
    rintro ⟨u,⟨k,x⟩⟩ _ ⟨v,⟨m,y⟩⟩ _ eq
    change ((u,k.val),x.val) = ((v,m.val),y.val) at eq
    obtain ⟨pair,test⟩ := Prod.mk.inj eq
    obtain ⟨rfl,level⟩ := Prod.mk.inj pair
    obtain rfl := Fin.ext level
    obtain rfl := Fin.ext test
    rfl
  rw [card_product,card_product,card_range,card_range] at count
  refine (Nat.cast_le.mpr count).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sites (Nat.cast_nonneg R))
    (by norm_num : (0:ℝ) ≤ 60)).trans_eq (by unfold R; ring)

end Orient.Rec
