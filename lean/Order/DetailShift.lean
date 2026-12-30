import Order.WeightedSubtraction

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Cpl

variable {N M h : ℕ}

def cutAxis (D : Finset Lattice) (ζ : Lattice → ℝ) (f : Lattice → Fin N) (j : Fin 2) :=
  (weightSum D ζ)⁻¹ • ∑ v ∈ D, ζ v^2 • Mod.axis (f v) j

def subRead (D : Finset Lattice) (ζ : Lattice → ℝ) (f : Lattice → Fin N)
    (L : Read N) : Read N :=
  L - ∑ i : Fin N, ∑ j : Fin 2, L (cutAxis D ζ f j) •
    (EuclideanSpace.proj (finProdFinEquiv (i,j)) : Vec (N*2) →L[ℝ] ℝ).toLinearMap

lemma subRead_axis (D : Finset Lattice) (ζ : Lattice → ℝ) (f : Lattice → Fin N)
    (L : Read N) (i : Fin N) (j : Fin 2) :
    subRead D ζ f L (Mod.axis i j) = L (Mod.axis i j) - L (cutAxis D ζ f j) := by
  simp only [subRead,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  change (∑ k : Fin N, ∑ d : Fin 2, L (cutAxis D ζ f d) *
    Mod.axis i j (finProdFinEquiv (k,d))) = _
  rw [← sum_product']
  simp [Mod.axis,mul_ite]

lemma subRead_field (D : Finset Lattice) (ζ : Lattice → ℝ) (f : Lattice → Fin N)
    (L : Read N) : field f (subRead D ζ f L) = relativeField D ζ (field f L) := by
  funext v
  ext j
  rw [field_apply,subRead_axis,relativeField,PiLp.sub_apply,field_apply]
  congr 1
  let p := (EuclideanSpace.proj j : Plane →L[ℝ] ℝ)
  change L (cutAxis D ζ f j) = p (cutMean D ζ (field f L))
  have eval (w : Lattice) : p (field f L w) = L (Mod.axis (f w) j) := rfl
  simp only [cutAxis,cutMean,map_smul,map_sum,eval]

def adjusted (M h : ℕ) (ζ : Lattice → ℝ) (f : Lattice → Fin N) (j : ℕ)
    (i : Fin ((enlarged (patchSize M) h).card*2)) :=
  let D := enlarged (patchSize M) h
  sliceDir M h f j i - if j = 0 then cutAxis D ζ f (slot D i).2 else 0

lemma expand_adjusted (ζ : Lattice → ℝ) (f : Lattice → Fin N)
    (i : Fin ((enlarged (patchSize M) h).card*2)) :
    let D := enlarged (patchSize M) h
    coord D f i - cutAxis D ζ f (slot D i).2 =
      ∑ j ∈ range (rootLevel M+1), adjusted M h ζ f j i := by
  dsimp only [adjusted]
  rw [expand_coord f i,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.succ_pos _))]

lemma adjusted_eval (ζ : Lattice → ℝ) (f : Lattice → Fin N)
    (L : Read N) (j : ℕ) (i : Fin ((enlarged (patchSize M) h).card*2)) :
    let D := enlarged (patchSize M) h
    L (adjusted M h ζ f j i) = subRead D ζ f L (sliceDir M h f j i) := by
  intro D
  have avg {s : ℕ} (hs : 0 < s) (g : Lattice → Fin N) (v : Lattice) (d : Fin 2) :
      subRead D ζ f L (averageAxis g s v d) =
        L (averageAxis g s v d) - L (cutAxis D ζ f d) := by
    have nz : ((cell s v).card:ℝ) ≠ 0 := by rw [cell_card]; positivity
    simp only [averageAxis,map_smul,map_sum,subRead_axis,sum_sub_distrib,sum_const,
      nsmul_eq_mul,smul_eq_mul]
    rw [mul_sub,inv_mul_cancel_left₀ nz]
  cases j with
  | zero =>
    simp only [adjusted,sliceDir,direction,ite_true,map_sub]
    exact (avg (size_pos M) _ _ _).symm
  | succ j =>
    simp only [adjusted,sliceDir,direction,Nat.succ_ne_zero,ite_false,sub_zero,map_sub]
    rw [avg (scale_pos M (j+1)),avg (scale_pos M j),sub_sub_sub_cancel_right]

end Orient.Vib.Block
