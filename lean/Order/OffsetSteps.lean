import Order.AngleSum

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def transported (θ : G.Angles) (s : G.Sites) (v : Lattice) :=
  ∑ j ∈ range (hex v), let t := steps G.frame v j s
    G.localAxes θ t (G.fans.step (adjust G.ext.layout (pathDir v j) t))

lemma transported_total (hl : 0 < l) {θ : G.Angles} (bal : G.balanced θ) (v : Lattice) :
    (∑ s, (G.transported θ s v - triPoint l v)) =
      (l * radialTotal G.fans θ) • pt v := by
  let N : ℝ := Fintype.card G.Sites
  let X (k : Fin 6) (s : G.Sites) := G.localAxes θ s (G.fans.step (adjust G.ext.layout k s))
  unfold balanced at bal
  have each (k : Fin 6) : ∑ s, X k s = l • ((N+radialTotal G.fans θ) • pt (eu k)) := by
    have h := congrArg (fun x : Plane => l • x) (G.mean_step θ k)
    simpa only [X,N,bal,zero_smul,add_zero,map_smul,← Finset.smul_sum,smul_inv_smul₀ hl.ne']
      using h
  have path : ∑ j ∈ range (hex v), pt (eu (pathDir v j)) = pt v := by
    simpa only [increment,pt,triPoint_add,add_sub_cancel_left,finish,start,triPoint_zero,sub_zero]
      using sum_range_sub (fun j => pt (pointAt v j)) (hex v)
  have total : ∑ s, G.transported θ s v = l • ((N+radialTotal G.fans θ) • pt v) := by
    change (∑ s, ∑ j ∈ range (hex v), X (pathDir v j) (steps G.frame v j s)) = _
    rw [sum_comm,← path,smul_sum,smul_sum]
    exact sum_congr rfl fun j _ =>
      (Equiv.sum_comp (steps G.frame v j) (X (pathDir v j))).trans (each _)
  rw [sum_sub_distrib,total,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,triPoint_smul l v]
  rw [add_smul,smul_add,smul_comm l N,add_sub_cancel_left,smul_smul]

end Orient.Vib.Pinned.Net
