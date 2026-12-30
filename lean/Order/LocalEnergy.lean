import Order.FarForce

noncomputable section
open LJ hiding phi
open Real Finset
namespace Orient.Vib.Mod
open Concrete

private lemma insertion_agree (U : Correction) (t : ℝ) {V : Finset Lattice}
    {P Q : Patch} (agree : ∀ v ∈ V, P v = Q v) :
    insertion U V t P = insertion U V t Q := by
  classical
  unfold insertion
  congr 1
  funext p
  unfold average
  refine sum_congr rfl fun A hA => ?_
  have sites : (A.image fun i => (P i,(∅ : Bits))) = A.image fun i => (Q i,(∅ : Bits)) :=
    image_congr fun i hi => Prod.ext (agree i (mem_powerset.mp hA hi)) rfl
  dsimp only
  rw [sites]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [agree i hi]

theorem remainder_agree (a : Params) (U : Correction) (x : ℝ) (k : ℕ)
    {P Q : Patch} (agree : ∀ v ∈ listSites (listRadius a) k, P v = Q v) :
    remainder a U x k P = remainder a U x k Q := by
  let V := offsets (listRadius a*2^k)
  let F (R : Patch) (t : ℝ) := phi U V k (triPoint x + t • R)
  let h := (√a.β)⁻¹
  have same : F P = F Q := by
    funext t
    have eq (v) (hv : v ∈ V) : (triPoint x + t • P) v = (triPoint x + t • Q) v := by
      simp only [Pi.add_apply,Pi.smul_apply,agree v (mem_insert_of_mem hv)]
    unfold F phi
    rw [insertion_agree U _ eq,insertion_agree U _ eq]
  have sh : shield a V (triPoint x) P = shield a V (triPoint x) Q := by
    unfold shield
    congr 1
    refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
    rw [agree i hi,agree j (mem_of_mem_erase hj)]
  change F P 0 + h*deriv (F P) 0 - shield a V (triPoint x) P * F P h =
    F Q 0 + h*deriv (F Q) 0 - shield a V (triPoint x) Q * F Q h
  rw [same,sh]

end Orient.Vib.Mod
