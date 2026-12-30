import Orient.Vib.Cpl.Layer

/-! Appendix B.1 for a common chart in two centred fields.
Only the common directions have to agree. In particular each ambient
dimension may count just the free variables of a pinned graph.
Use the lemma before taking the limit of the wall regularization. -/
noncomputable section
open MeasureTheory
namespace Orient.Vib
namespace Cpl
variable {d e k : ℕ} (U : Law d k) (V : Law e k) (S : Box k)

/-- Quantitative common-box hypotheses. `boxes 0` is the interior;
`boxes N` is the last box contained in the common chart. No lower bound
on the mass is used for the mean-free estimate. -/
structure CommonBox (C r m : ℝ) : Prop where
  pos : 0 < C
  radius : 1 ≤ r
  mass : 0 ≤ m
  layers : ∃ N : ℕ, 12 ≤ N ∧ r^2 ≤ growth^N ∧ ∃ boxes : ℕ → Box k,
    boxes 0 = S ∧ (boxes N).Rough U V C r m ∧
    ∀ j < N, Nonempty (Layer U V C r m j (boxes j) (boxes (j+1)))

def constant (C : ℝ) := 2*uniform (losses C)

def Local (C r m : ℝ) (J : Plan d e) :=
  S.G U V J ≤ C ∧ S.Fc U V J ≤ C*r^2 ∧
  (1 ≤ m*r → S.G U V J + m^2*S.F U V J ≤
    C*(1/(m*r)^6 + 1/(r*Real.sqrt r*(m*r)^2)))

variable {U V S} {C r m : ℝ} {J : Plan d e}

lemma constant_pos (hc : 0 < C) : 0 < constant C := by
  have := losses_pos hc
  unfold constant uniform
  positivity

lemma CommonBox.bound (bl : BrascampLieb) (h : CommonBox U V S C r m) (hj : Sync U V J) :
    (∫ z, S.total U V r m z ∂J) ≤ uniform (losses C) * decay r (factor r m) := by
  obtain ⟨N,hn,hs,b,hb,ht,l⟩ := h.layers
  have hr := zero_lt_one.trans_le h.radius
  rw [← hb]
  apply iterate (B := fun j => ∫ z, (b j).total U V r m z ∂J)
    (losses_pos h.pos) hr (factor_ge _ _) hn hs
  · intro j hj'
    obtain ⟨L⟩ := l j hj'
    exact L.step bl hj h.pos hr
  refine (Box.terminal bl hj.1 h.pos.le hr ht).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))
  have := h.pos
  have p : 0 ≤ quartic C := by unfold quartic; positivity
  unfold losses; nlinarith

lemma CommonBox.local_bound (bl : BrascampLieb) (h : CommonBox U V S C r m) (hj : Sync U V J) :
    Local U V S (constant C) r m J := by
  have a := h.bound bl hj
  rw [Box.integral_total hj.1] at a
  have hr := zero_lt_one.trans_le h.radius
  have hy := factor_ge r m
  have hc : 0 < uniform (losses C) := by
    have := losses_pos h.pos
    unfold uniform; positivity
  have pw := weight_pos hr m
  have vg : 0 ≤ S.G U V J := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have vf : 0 ≤ S.Fc U V J := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have z : S.Fc U V J ≤ (if 1 ≤ m*r then S.F U V J else S.Fc U V J) := by
    split
    · exact Box.Fc_le hj.1 S
    exact le_rfl
  have q : decay r (factor r m) ≤ 2 := by
    have t := mul_le_mul (mul_le_mul h.radius (Real.one_le_sqrt.mpr h.radius)
      zero_le_one hr.le) (one_le_pow₀ (n := 4) hy) zero_le_one (by positivity)
    rw [one_mul,one_mul] at t
    unfold decay
    linarith [one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 12) hy),
      one_div_le_one_div_of_le zero_lt_one t]
  have bound : S.G U V J + (1/r^2)*S.Fc U V J ≤ constant C := by
    have w : 1/r^2 ≤ weight r m :=
      div_le_div_of_nonneg_right (one_le_pow₀ (le_max_left _ _)) (sq_nonneg _)
    exact (add_le_add le_rfl (mul_le_mul w z vf pw.le)).trans (a.trans
      ((mul_le_mul_of_nonneg_left q hc.le).trans_eq (mul_comm _ _)))
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans bound,?_,?_⟩
  · rw [← div_le_iff₀ (by positivity : 0 < r^2),div_eq_inv_mul,← one_div]
    exact (le_add_of_nonneg_left vg).trans bound
  intro hx
  have w : weight r m = m^2 := by
    unfold weight
    rw [max_eq_right hx,mul_pow,mul_div_cancel_right₀ _ (by positivity)]
  have u : decay r (factor r m) = 1/(m*r)^6 + 1/(r*Real.sqrt r*(m*r)^2) := by
    unfold decay factor
    rw [max_eq_right hx,show 12 = 2*6 by decide,show 4 = 2*2 by decide,
      pow_mul,pow_mul (Real.sqrt (m*r)),Real.sq_sqrt (zero_le_one.trans hx)]
  rw [ite_eq_left hx,w] at a
  rw [← u]
  exact a.trans (mul_le_mul_of_nonneg_right (by unfold constant; linarith)
    (decay_pos hr (zero_lt_one.trans_le hy)).le)

end Cpl

open Cpl

/-- Synchronous local coupling with the same constant for all dimensions,
box radii and masses satisfying `CommonBox` with a fixed `C`. -/
theorem localCoupling {d e k : ℕ} {U : Law d k} {V : Law e k} {S : Box k} {C r m : ℝ}
    (bl : BrascampLieb) (cn : CommonNoise) (h : CommonBox U V S C r m) :
    ∃ J, Sync U V J ∧ Local U V S (constant C) r m J := by
  obtain ⟨J,hj⟩ := sync U V cn
  exact ⟨J,hj,h.local_bound bl hj⟩

end Orient.Vib
