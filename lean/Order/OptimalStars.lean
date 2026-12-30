import Order.DepthScale

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

lemma tolerance_le {l q : ℝ} {S : Set Plane} {x : Plane} (hl : 0 < l)
    (f : Fan l S x) (small : f.tolerance ≤ 1/100) (good : Good l q S x) (hq : q ≤ 1/100) :
    f.tolerance ≤ starError l S x := by
  obtain ⟨g,opt,bound⟩ := Fan.optimal good
  rw [← opt]
  refine sup'_le _ _ fun i _ => ?_
  obtain ⟨j,hj⟩ := g.covers _ (f.mem i) (f.spoke i)
  obtain ⟨k,hk⟩ := g.covers _ (f.mem (i+1)) (f.spoke (i+1))
  have adj := (f.adjacent hl small i (i+1)).mpr (Or.inl rfl)
  rw [← hj,← hk] at adj ⊢
  refine max_le (g.errors j).1 ?_
  rcases (g.adjacent hl (bound.trans hq) j k).mp adj with h | h
  · rw [h]
    exact (g.errors j).2
  rw [h,err,norm_sub_rev]
  exact (g.errors k).2

theorem Net.total_cost {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    (G : Net b p y l q) (hl : 0 < l) (hq : q ≤ 1/100) :
    ∑ s, G.costAt s ≤ 6*deviation p l q (b.placed p y) := by
  have good (i) : Good l q (lifted G.ext.layout p G.ext.layout.lift)
      (p.wrap (G.ext.layout.lift i)) := by
    rw [lifted,G.ext.same]
    exact G.ext.good i
  rw [Fintype.sum_prod_type,← G.ext.same]
  simp only [Net.costAt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold deviation
  rw [placed_sum G.ext.count]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun _ _ => by split <;> positivity
  refine sum_le_sum fun i _ => ?_
  rw [ite_eq_left (good i)]
  exact pow_le_pow_left₀ (G.fans i).nonneg
    (tolerance_le hl (G.fans i) ((G.tol i).trans hq) (good i) hq) 2

end Orient.Vib.Pinned
