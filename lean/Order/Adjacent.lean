import Orient.Rec.Scale

noncomputable section
open LJ LJ.Local Set Metric
open scoped Classical
namespace Orient.Concrete.Code

private lemma liftAt_sub_shift (p : Period) (z x : Plane) :
    ∃ k : Lattice, liftAt p z x = x - p.shift k := ⟨_,rfl⟩

lemma edge_distance {p : Period} {Q B : Cell} {V : Finset Cell} (e : edge V p Q B) :
    ‖ctr p Q + offset p Q B - ctr p B‖ ≤ p.L/2^Q.1 + p.L/2^B.1 := by
  have touch {A C : Cell} (h : touching p A C) :
      gauge p (liftAt p (ctr p A) (ctr p C) - ctr p A) ≤ (p.L/2^A.1 + p.L/2^C.1)/2 := by
    rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> exact max_le ha.le hb.le
  rw [offset,add_comm (ctr p Q),sub_add_cancel]
  refine (norm_gauge p _).trans ?_
  rw [mul_comm (2:ℝ),← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  rcases e.2.2.2 with h | h
  · have neg (v : Plane) : gauge p (-v) = gauge p v := by
      simp only [gauge,map_neg,PiLp.neg_apply,mul_neg,neg_div,neg_sub_neg,abs_neg]
      rw [abs_sub_comm]
    obtain ⟨k,hk⟩ := liftAt_sub_shift p (ctr p Q) (ctr p B)
    refine (nearest p _ _ k).trans ?_
    rw [show ctr p Q + p.shift k - ctr p B = -(liftAt p (ctr p Q) (ctr p B) - ctr p Q) by
      rw [hk]; abel,neg]
    exact touch h
  · rw [add_comm (p.L/2^Q.1)]
    exact touch h

lemma rescale_period {p : Period} (Q B : Cell) (X : Cloud) {l : ℝ} (hl : 0 < l) :
    let S := (rescale (p.lift (points X)) hl).val
    ∀ x, x ∈ S ↔ x + l⁻¹ • offset p Q B ∈ S := by
  intro S x
  have shift {y : Plane} (hy : y ∈ S) (k : Lattice) : y + l⁻¹ • p.shift k ∈ S := by
    change y ∈ (l⁻¹ • ·) '' support p X at hy
    obtain ⟨u,hu,rfl⟩ := hy
    refine ⟨u + p.shift k,?_,smul_add ..⟩
    obtain ⟨z,hz,w,rfl⟩ := mem_iUnion₂.mp hu
    exact mem_iUnion₂.mpr ⟨z,hz,w+k,by dsimp only; rw [p.shift_add]; abel⟩
  obtain ⟨k,hk⟩ := liftAt_sub_shift p (ctr p B) (ctr p Q)
  rw [offset,hk,sub_sub_cancel_left,← p.shift_neg]
  refine ⟨fun h => shift h (-k),fun h => ?_⟩
  simpa only [p.shift_neg,smul_neg,← sub_eq_add_neg,sub_add_cancel] using shift h k

end Orient.Concrete.Code
