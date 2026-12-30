import Order.OffsetFibre

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Mod
open Concrete FinVol

lemma mean_translation {a : Params} {U : Correction} {l e C t : ℝ} {L : ℕ}
    (ref : Valid a U l e C L) (ht : 0 < t) (top k : ℕ)
    (i j : Sites L) (F : Patch → ℝ) :
    let μ := measure (regularBase a U top l k (M := L)) t
    (∫ z, F (relative i ((pack L).symm z)) ∂μ) =
      ∫ z, F (relative j ((pack L).symm z)) ∂μ := by
  intro μ
  have H := ref.homogeneous top k
  have h : 0 < L := (Nat.zero_le _).trans_lt i.1.isLt
  obtain ⟨v,eq⟩ := FinVol.transitive h j i
  have shift (u : Field L) : relative j (move h v u) = relative i u := by
    funext w
    simp only [relative,FinVol.shifted,show move h v u j = u (translation h v j) from rfl,eq]
  have mp := move_volume h v
  have inj : Function.Injective (move h v) := by
    intro u w same
    ext1 s
    obtain ⟨s,rfl⟩ := (translation h v).surjective s
    exact congrFun same s
  have change := mp.integral_comp (mp.measurable.measurableEmbedding inj)
    (fun u => F (relative j u) * weighted (regularBase a U top l k) t u)
  simp only [shift,H.weighted_move] at change
  unfold μ
  rw [expectation H.toWeight ht,expectation H.toWeight ht]
  simp only [ContinuousLinearEquiv.symm_apply_apply,change]

end Orient.Vib.Mod
