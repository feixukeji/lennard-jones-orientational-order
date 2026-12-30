import Order.BlockGrid
import Orient.Vib.Mod.Chart

/-! Real linear observations of the two component directions. The same
formula is used for a torus field, a difference of fields, and a test
vector in the common coordinate space. -/
noncomputable section
open LJ Finset
open scoped RealInnerProductSpace Classical
namespace Orient.Vib.Block
open Concrete FinVol

variable {N d e : ℕ}

abbrev Read (N : ℕ) := Vec (N*2) →ₗ[ℝ] ℝ

def field (f : Lattice → Fin N) (L : Read N) : Patch :=
  fun i => WithLp.toLp 2 fun j => L (Mod.axis (f i) j)

lemma field_apply (f : Lattice → Fin N) (L : Read N) (i : Lattice) (j : Fin 2) :
    field f L i j = L (Mod.axis (f i) j) := rfl

def evaluate (A : Vec (N*2) →ₗᵢ[ℝ] Vec d) (z : Vec d) : Read N :=
  ((innerSL ℝ z).comp A.toContinuousLinearMap).toLinearMap

lemma evaluate_apply (A : Vec (N*2) →ₗᵢ[ℝ] Vec d) (z : Vec d) (u : Vec (N*2)) :
    evaluate A z u = ⟪A u,z⟫ := real_inner_comm (A u) z

def averageAxis (f : Lattice → Fin N) (s : ℕ) (i : Lattice) (j : Fin 2) :=
  ((cell s i).card:ℝ)⁻¹ • ∑ v ∈ cell s i, Mod.axis (f v) j

lemma mean_component (S : Finset Lattice) (P : Patch) (j : Fin 2) :
    Concrete.mean S P j = (S.card:ℝ)⁻¹ * ∑ v ∈ S, P v j := by
  rw [Concrete.mean,PiLp.smul_apply,smul_eq_mul]
  exact congrArg (_ * ·) (map_sum (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) P S)

lemma average_read (f : Lattice → Fin N) (L : Read N) (s : ℕ) (i : Lattice) (j : Fin 2) :
    L (averageAxis f s i j) = proj s (field f L) i j := by
  rw [averageAxis,map_smul,map_sum,smul_eq_mul,proj,mean_component]
  rfl

def point {α : Type} (S : Finset α) (i : Fin S.card) := (S.equivFin.symm i).val

lemma point_mem {α : Type} (S : Finset α) (i : Fin S.card) : point S i ∈ S :=
  (S.equivFin.symm i).property

lemma sum_point {α : Type} (S : Finset α) (f : α → ℝ) :
    ∑ i : Fin S.card, f (point S i) = ∑ x ∈ S, f x := by
  rw [← sum_attach S]
  exact Equiv.sum_comp S.equivFin.symm (fun x => f x.val)

lemma field_mass (S : Finset Lattice) (f : Lattice → Fin N) (L : Read N) :
    ∑ i : Fin S.card, ∑ j, (L (Mod.axis (f (point S i)) j))^2 =
      Swap.Str.mass₂ S (field f L) := by
  simp only [Swap.Str.mass₂,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,field_apply]
  exact sum_point S (fun i => ∑ j, (L (Mod.axis (f i) j))^2)

def bands (n : ℕ) (dir : Lattice → Fin 2 → Vec (N*2)) : Band (N*2) :=
  let S := square n
  ⟨S.card*2,fun i => (n:ℝ)⁻¹ • dir (point S (finProdFinEquiv.symm i).1)
    (finProdFinEquiv.symm i).2⟩

lemma read_band (n : ℕ) (dir : Lattice → Fin 2 → Vec (N*2)) (L : Read N) (P : Patch)
    (e : ∀ i j, L (dir i j) = P i j) :
    (∑ i, (L ((bands n dir).dir i))^2) = Swap.Str.mass₂ (square n) P / (n:ℝ)^2 := by
  let S := square n
  let F := fun i : Fin S.card × Fin 2 => (L ((n:ℝ)⁻¹ • dir (point S i.1) i.2))^2
  change (∑ j : Fin (S.card*2), F (finProdFinEquiv.symm j)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  simp only [F,map_smul,smul_eq_mul,e,mul_pow,← mul_sum]
  rw [sum_point S (fun i => ∑ j, (P i j)^2),inv_pow,← div_eq_inv_mul]
  simp only [S,Swap.Str.mass₂,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

end Orient.Vib.Block
