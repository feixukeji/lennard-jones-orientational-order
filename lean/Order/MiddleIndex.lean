import Order.WallColumns
import Order.IdealGradient
import Orient.Swap.Loc.Middle
import Orient.Evo.Low.Tests

/-! Index the middle tests by a literal subset of the full wall list.
Repeated occurrences have distinct finite indices. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical Fin.CommRing
namespace Orient.Swap.Str
open Concrete

def midSet (R : ℕ) :=
  (Concrete.box (5*R)).filter fun v => 3*R ≤ 2*rad v ∧ 4*rad v < 19*R

lemma label_injective (M : ℕ) : Function.Injective (siteLabel (M := M)) := by
  intro i k e
  simp only [siteLabel,Prod.mk.injEq] at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma labels_square (M : ℕ) :
    (univ : Finset (Vib.Sites M)).image siteLabel = Concrete.square M := by
  ext v
  rw [mem_image,Concrete.square,mem_product,mem_Ico,mem_Ico]
  constructor
  · rintro ⟨i,_,rfl⟩
    simp only [siteLabel]
    omega
  intro h
  let i : Fin M := ⟨(v.1+↑(M/2)).toNat,by omega⟩
  let k : Fin M := ⟨(v.2+↑(M/2)).toNat,by omega⟩
  refine ⟨(i,k),mem_univ _,?_⟩
  apply Prod.ext <;> simp only [siteLabel,i,k] <;> omega

def middleTest {M k : ℕ} (i : Vib.Mod.Idx M k) : Test :=
  ⟨siteLabel i.1,i.2.1.val,(tests (2^i.2.1.val)).get i.2.2⟩

def middleIndex (a : Params) (j : ℕ) :=
  (univ : Finset (Vib.Mod.Idx (a.M j) (a.topBit j))).filter
    fun i => siteLabel i.1 ∈ midSet (a.R j)

theorem middle_index (a : Params) (j : ℕ) (f : Test → ℝ) :
    (∑ i : Index a j, f ((indices a j).get i)) =
      ∑ i ∈ middleIndex a j, f (middleTest i) := by
  let R := a.R j
  let k := a.topBit j
  let g := fun (v : Lattice) (n : ℕ) =>
    ∑ i : Vib.Mod.Test n, f ⟨v,n,(tests (2^n)).get i⟩
  have flat {α : Type} (l : List α) (b : α → List Test) :
      ((l.flatMap b).map f).sum = (l.map fun i => ((b i).map f).sum).sum := by
    rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]; rfl
  have rang (n : ℕ) (F : ℕ → ℝ) :
      ((List.range n).map F).sum = ∑ i : Fin n, F i := by
    rw [← List.map_coe_finRange_eq_range,List.map_map,← Fin.sum_univ_def]; rfl
  have sub : midSet R ⊆ Concrete.square (a.M j) := by
    intro v hv
    have lo := (mem_filter.mp hv).1
    have hi := (mem_filter.mp hv).2.2
    simp only [Concrete.box,mem_product,mem_Icc] at lo
    simp only [Concrete.square,mem_product,mem_Ico,Params.M,R] at *
    omega
  have left : (∑ i : Index a j, f ((indices a j).get i)) =
      ∑ v ∈ midSet R, ∑ n : Fin (k+1), g v n := by
    rw [← Vib.Mod.list_index]
    change (((midSet R).toList.flatMap fun v => (List.range (k+1)).flatMap fun n =>
      (tests (2^n)).map (Test.mk v n)).map f).sum = _
    rw [flat,Finset.sum_map_toList]
    refine sum_congr rfl fun v _ => ?_
    rw [flat,rang]
    refine sum_congr rfl fun n _ => ?_
    rw [List.map_map,Vib.Mod.list_index]
    rfl
  have image : (univ.filter (fun i : Vib.Sites (a.M j) => siteLabel i ∈ midSet R)).image
      siteLabel = midSet R := by
    ext v
    rw [mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
    intro m
    obtain ⟨i,mi,e⟩ := mem_image.mp ((labels_square _).symm ▸ sub m :
      v ∈ (univ : Finset (Vib.Sites (a.M j))).image siteLabel)
    exact ⟨i,mem_filter.mpr ⟨mi,e.symm ▸ m⟩,e⟩
  rw [left]
  conv_lhs => arg 1; rw [← image]
  rw [sum_image (label_injective _).injOn,sum_filter,middleIndex,sum_filter]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  by_cases m : siteLabel i ∈ midSet (a.R j)
  · simp only [R,k,ite_eq_left m,g,middleTest]
  simp only [R,k,ite_eq_right m,sum_const_zero]

lemma fullRead_add {M : ℕ} (hm : 0 < M) (u : Field M) (i : Vib.Sites M) (v : Lattice) :
    fullRead hm u (siteLabel i+v) = periodic u i v := by
  have step : Vib.FinVol.translation hm (siteLabel i) (rootSite hm) = i := by
    have a : ∀ X : Field M, X (Vib.FinVol.translation hm (siteLabel i) (rootSite hm)) = X i :=
      fun X => (Vib.FinVol.reindex hm X _ _).symm.trans (congrFun (read_period hm X) i)
    by_contra ne
    have e := a (fun j => if j = i then !₂[1,0] else 0)
    simp [ne] at e
    exact (one_ne_zero : (1:ℝ) ≠ 0) (by simpa using (congrArg (fun w : Plane => w 0) e).symm)
  rw [fullRead,Vib.FinVol.reindex hm,Vib.FinVol.reindex hm]
  change u ((Vib.torus hm 0).tr _ _) = _
  rw [Vib.Crystal.shift]
  exact congrArg (fun b => u (Vib.FinVol.translation hm v b)) step

end Orient.Swap.Str
