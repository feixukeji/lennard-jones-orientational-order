import Order.WeightedSubtraction

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Cpl

variable {N d e : ℕ}

def centerAxis (S : Finset Lattice) (f : Lattice → Fin N) (j : Fin 2) :=
  (S.card:ℝ)⁻¹ • ∑ v ∈ S, Mod.axis (f v) j

lemma center_eval (S : Finset Lattice) (f : Lattice → Fin N) (j : Fin 2) (L : Read N) :
    L (centerAxis S f j) = Concrete.mean S (field f L) j := by
  rw [centerAxis, map_smul, map_sum, smul_eq_mul, mean_component]
  rfl

lemma ctr_eval (S : Finset Lattice) (f : Lattice → Fin N)
    (i : Fin S.card) (j : Fin 2) (L : Read N) :
    L ((region S f).ctrDir (i,j)) =
      (field f L (point S i) - Concrete.mean S (field f L)) j := by
  change L (Mod.axis (chartSite S f i) j -
    (S.card:ℝ)⁻¹ • ∑ a : Fin S.card, Mod.axis (chartSite S f a) j) = _
  rw [map_sub, map_smul, map_sum, smul_eq_mul, PiLp.sub_apply, mean_component]
  exact congrArg (fun r : ℝ => field f L (point S i) j - (S.card:ℝ)⁻¹ * r)
    (sum_point S (fun v => field f L v j))

lemma centered_total (S : Finset Lattice) (f : Lattice → Fin N)
    (U : Law d (N*2)) (V : Law e (N*2)) (z : Sample d e) {r m : ℝ}
    (h : m*r < 1) :
    let P := field f (gap U V z)
    (region S f).total U V r m z =
      Swap.Str.gradient S P + weight r m * Swap.Str.mass₂ S (fun v => P v-Concrete.mean S P) := by
  intro P
  rw [Box.total, Box.dir, ite_eq_right (not_le.mpr h)]
  congr 1
  · symm
    rw [Swap.Str.gradient, ← sum_point, Cpl.energy, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [P, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      chart_edge_eval, ← gap_eval, LinearMap.map_sub, field_apply]
  congr 1
  symm
  rw [Swap.Str.mass₂, ← sum_point S, Cpl.energy, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [P, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← gap_eval, ctr_eval]

end Orient.Vib.Block
