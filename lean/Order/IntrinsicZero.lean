import Order.ListMoments

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
  (G : Net b p y l q) {a : Params}

lemma model_zero (m : Margin a l) (U : Correction) (R : ℝ)
    (J : G.Sites → Finset Lattice) (h : ℕ) (S : ℕ → Shell b) (n : ℕ) :
    G.model false a R J h S U n 0 = 0 := by
  have zero (s : G.Sites) : G.diff false 0 s = (0 : Patch) := by
    funext v
    change G.diff false 0 s v = 0
    simpa only [one_smul,add_zero,left_eq_add] using G.diff_linear false 0 0 1 s v
  have full (V : Finset Lattice) : shield a V (triPoint l) 0 = 1 := by
    have sep : Apart 0 (triPoint l) (insert 0 V) :=
      fun i hi j hj ne => m.eta.trans (m.apart _ i hi j hj ne)
    have w := full_shield (q := 0) V m.beta m.tol sep (fun i _ j _ => by
      simp only [Pi.zero_apply,sub_self,norm_zero]
      exact mul_nonneg m.tol.le (norm_nonneg _))
    simpa only [smul_zero] using w
  have item0 (k : ℕ) (s : G.Sites) : G.item false a U k s 0 = 0 := by
    rw [item,zero,show G.reference false s = triPoint l from rfl,extended_ideal]
    simp [remainder,full]
  have pair0 (z : Plane) : pair a z 0 = 0 := by simp [pair]
  simp [model,pairs,routedPairs,short,long,lists,layer,item0,zero,pair0]

lemma lattice_zero (m : Margin a l) (U : Correction) (R T : ℝ)
    (v : Copies b) (n k : ℕ) {d : ℕ} (I : Finset (TestIndex b d)) :
    G.lattice (G.smoothEnergy false a U R T v n) a k I 0 = 0 := by
  rw [lattice,map_zero,Net.smoothEnergy,G.model_zero m,zero_add]
  refine sum_eq_zero fun i _ => ?_
  rw [fee,map_zero,Mod.penalty,norm_zero,Radial.cut,
    ite_eq_left (by linarith only [(Radial.join_mem k).1]),Radial.flat (by norm_num)]

end Orient.Vib.Pinned.Net
