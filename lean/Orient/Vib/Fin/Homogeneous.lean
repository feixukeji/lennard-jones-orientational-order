import Orient.Vib.Fin.Continuation

/-! Translation symmetry on the index torus and on the constant mode.
These symmetries are preserved by the quadratic continuations. -/
noncomputable section
open LJ MeasureTheory Finset Orient.Concrete
open scoped ENNReal RealInnerProductSpace
namespace Orient.Vib.FinVol
variable {M : ℕ} {a : Params} {x L t : ℝ} {U : Correction}

def translation (h : 0 < M) := (torus h 0).tr
def move (h : 0 < M) (v : Lattice) (u : Field M) : Field M := u ∘ translation h v

lemma reindex (h : 0 < M) (u : Field M) (i : Sites M) (v : Lattice) :
    periodic u i v = u (translation h v i) := by
  rw [periodic,dite_eq_left h]; rfl

lemma shifted (h : 0 < M) (v : Lattice) (u : Field M) (i : Sites M) :
    periodic (move h v u) i = periodic u (translation h v i) := by
  funext w
  rw [reindex h,reindex h]
  change u ((torus h 0).tr v ((torus h 0).tr w i)) =
    u ((torus h 0).tr w ((torus h 0).tr v i))
  rw [← Crystal.shift,← Crystal.shift,add_comm]

lemma transitive (h : 0 < M) (i j : Sites M) : ∃ v, translation h v i = j := by
  refine ⟨((j.1.val:ℤ)-i.1.val,(j.2.val:ℤ)-i.2.val),?_⟩
  have b (x : Fin M) : ((x.val:ℤ) % M).toNat = x.val := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  have e (x y : Fin M) : (((x.val:ℤ)+(y.val-x.val:ℤ)) % M).toNat = y.val := by
    rw [add_sub_cancel,b]
  exact Prod.ext (Fin.ext (e i.1 j.1)) (Fin.ext (e i.2 j.2))

lemma move_volume (h : 0 < M) (v : Lattice) : MeasurePreserving (move h v) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Sites M => Plane)
    (translation h v).symm using 1
  funext u i
  simp [move,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]

structure Homogeneous (w : Field M → ℝ) : Prop extends Weight w where
  sites : ∀ (h : 0 < M) v u, w (move h v u) = w u
  uniform : ∀ u d, w (shift u d) = w u

lemma regular_homogeneous (m : Margin a x) (h : Regular a.η L U) (top n M : ℕ) :
    Homogeneous (regularBase a U top x n (M := M)) := by
  refine ⟨regular_weight m h top n M,?_,?_⟩
  · intro hm v u
    have e : smoothEnergy a U x (move hm v u) = smoothEnergy a U x u := by
      unfold smoothEnergy
      simp only [shifted,show ∀ i, move hm v u i = u (translation hm v i) from fun _ => rfl]
      exact Fintype.sum_equiv (translation hm v) _ _ (fun _ => rfl)
    have d : active a n top (move hm v u) = active a n top u := by
      unfold active
      simp only [shifted]
      exact Fintype.sum_equiv (translation hm v) _ _ (fun _ => rfl)
    rw [regularBase,regularBase,e,d]
  intro u d
  simp only [regularBase,active,smooth_shift,periodic_shift,scaled_shift]

namespace Homogeneous
variable {w : Field M → ℝ} (H : Homogeneous w)
include H

lemma weighted_move (h : 0 < M) (v : Lattice) (u : Field M) :
    weighted w t (move h v u) = weighted w t u := by
  have a : squares (move h v u) = squares u :=
    Equiv.sum_comp (translation h v) (fun i => ‖u i‖^2)
  rw [weighted,H.sites,a,weighted]

lemma integral_site (i j : Sites M) (f : Plane → ℝ) :
    (∫ u, f (u i)*weighted w t u) = ∫ u, f (u j)*weighted w t u := by
  have h : 0 < M := (Nat.zero_le _).trans_lt i.1.isLt
  obtain ⟨v,e⟩ := transitive h i j
  have a := move_volume h v
  have inj : Function.Injective (move h v) := by
    intro x y eq
    ext1 b
    obtain ⟨b,rfl⟩ := (translation h v).surjective b
    exact congrFun eq b
  have b := a.integral_comp (a.measurable.measurableEmbedding inj)
    (fun u => f (u i)*weighted w t u)
  simp only [H.weighted_move,show ∀ u, move h v u i = u j from
    fun u => congrArg u e] at b
  exact b.symm

end Homogeneous
end Orient.Vib.FinVol
