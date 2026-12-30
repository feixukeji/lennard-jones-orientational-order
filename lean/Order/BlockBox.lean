import Order.BlockRead

noncomputable section
open LJ LJ.Local Finset
open scoped RealInnerProductSpace Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {N d e : ℕ}

def chartSite (S : Finset Lattice) (f : Lattice → Fin N) (i : Fin S.card) := f (point S i)

def chartEdge (S : Finset Lattice) (i : Fin (Swap.Str.edges S).card) :
    Fin S.card × Fin S.card :=
  let w := point (Swap.Str.edges S) i
  let h : w ∈ Swap.Str.edges S := point_mem _ _
  let v : w.1 ∈ S := (mem_product.mp (mem_filter.mp h).1).1
  let u : w.1 + eu w.2 ∈ S := (mem_filter.mp h).2
  (S.equivFin ⟨_,u⟩,S.equivFin ⟨_,v⟩)

def region (S : Finset Lattice) (f : Lattice → Fin N) :=
  Mod.region (chartSite S f) (chartEdge S)

def gap (U : Law d (N*2)) (V : Law e (N*2)) (z : Sample d e) : Read N :=
  evaluate U.A z.1 - evaluate V.A z.2

lemma gap_eval (U : Law d (N*2)) (V : Law e (N*2)) (z : Sample d e) (u : Vec (N*2)) :
    gap U V z u = W U V u z := by
  rw [gap,LinearMap.sub_apply,evaluate_apply,evaluate_apply]
  rfl

lemma chart_edge_eval (S : Finset Lattice) (f : Lattice → Fin N)
    (i : Fin (Swap.Str.edges S).card) (j : Fin 2) :
    let w := point (Swap.Str.edges S) i
    (region S f).diff (i,j) = Mod.axis (f (w.1+eu w.2)) j - Mod.axis (f w.1) j := by
  simp [region,Mod.region,Box.diff,chartEdge,chartSite,point]

lemma box_totals (S : Finset Lattice) (f : Lattice → Fin N)
    (U : Law d (N*2)) (V : Law e (N*2)) (z : Sample d e) {r m : ℝ}
    (h : 1 ≤ m*r) :
    let P := field f (gap U V z)
    (region S f).total U V r m z = Swap.Str.gradient S P + weight r m * Swap.Str.mass₂ S P := by
  intro P
  rw [Box.total,Box.dir,ite_eq_left h]
  congr 1
  · unfold Cpl.energy
    rw [Fintype.sum_prod_type]
    let E := Swap.Str.edges S
    let G := fun w : Lattice × Fin 6 => ‖P (w.1+eu w.2)-P w.1‖^2
    change (∑ i : Fin E.card, ∑ j, W U V ((region S f).diff (i,j)) z ^2) = ∑ w ∈ E, G w
    rw [← sum_point E G]
    refine sum_congr rfl fun i _ => ?_
    simp only [G,P,EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,
      chart_edge_eval,← gap_eval,LinearMap.map_sub,field_apply,E]
  congr 1
  rw [Cpl.energy,Fintype.sum_prod_type]
  simp only [← gap_eval]
  exact field_mass S f _

lemma region_adjacent {M : ℕ} (hm : 0 < M) (S : Finset Lattice) (f : Lattice → Fin N)
    (r : Fin N ↪ Sites M) (i : Sites M) (h : ∀ j ∈ S, r (f j) = translation hm j i) :
    Mod.Adjacent r (chartSite S f) (chartEdge S) := by
  intro a
  let w := point (Swap.Str.edges S) a
  have m : w ∈ Swap.Str.edges S := point_mem _ _
  refine ⟨w.2,?_⟩
  intro u
  have b := (mem_product.mp (mem_filter.mp m).1).1
  have c := (mem_filter.mp m).2
  have k : chartSite S f (chartEdge S a).1 = f (w.1+eu w.2) := by
    simp [chartSite,chartEdge,point,w]
  have l : chartSite S f (chartEdge S a).2 = f w.1 := by
    simp [chartSite,chartEdge,point,w]
  rw [k,l,h _ c,h _ b,← reindex hm u i]
  exact periodic_comp u i _ _

end Orient.Vib.Block
