import Order.Ray

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned

variable {b : Record} {p : Period} {y : b.Space} {l r : ℝ}

lemma ray_section (hl : 0 < l) {J : Finset (Fin b.free)}
    (apart : Rec.Apart p (l/4) J y) (x : Plane)
    (near : ∀ i ∈ J, sepDist p (y i) x ≤ 4*r*l) (k : ℕ) (z : Plane) :
    ((J.filter fun i => sepDist p (ray l (y i) k) z < 2*l).card:ℝ) ≤
      if sepDist p (ray l x k) z < (4*r+2)*l then 37^2 else 0 := by
  let S := J.filter fun i => sepDist p (ray l (y i) k) z < 2*l
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with empty | ⟨i,hi⟩
  · rw [empty,card_empty,Nat.cast_zero]
    split <;> positivity
  obtain ⟨mem,hit⟩ := mem_filter.mp hi
  have active : sepDist p (ray l x k) z < (4*r+2)*l := by
    refine (p.sep_triangle _ (ray l (y i) k) _).trans_lt ?_
    rw [ray_preserves,p.sep_symm x,add_mul]
    exact add_lt_add_of_le_of_lt (near i mem) hit
  rw [ite_eq_left active]
  have moved : Rec.Apart p (l/4) S (fun j => ray l (y j) k) := by
    intro a ha b hb ne
    rw [ray_preserves]
    exact apart a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ne
  refine (Rec.period_count (z := z) (by positivity : 0 < l/4) (by positivity : 0 ≤ 2*l)
    moved (fun _ hj => (mem_filter.mp hj).2)).trans_eq ?_
  rw [show 4*(2*l)/(l/4) = 32 from (div_eq_iff (by positivity)).mpr (by ring)]
  norm_num

end Orient.Vib.Pinned
