import Order.MiddleIndex
import Order.IdealRepresentation

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def middleWeight (a : Params) (j : ℕ) (v : Lattice) (i : Index a j) :=
  let t := (indices a j).get i
  let s := 2^t.level
  if rad (t.root-v) ≤ 5*s then ((s:ℝ)^4)⁻¹ else 0

def middleScale (a : Params) (j : ℕ) (i : Index a j) :=
  ((2:ℝ)^((indices a j).get i).level)^10

def stripLoad (a : Params) (j : ℕ) (y : Patch) :=
  load a j (middleWeight a j) (middleScale a j) y

variable {a : Params} {j d : ℕ} {hm : 0 < a.M j} {X : Patch} {u : Field (a.M j)}
  {T : Field (a.M j) ≃L[ℝ] Vec d} {x : Vec d}

lemma middle_norm (hb : 0 < a.b) (large : 16*a.scale j ≤ a.R j)
    (eq : ∀ v ∈ supplied (a.R j) true false, X v = fullRead hm u v)
    {i : Vib.Mod.Idx (a.M j) (a.topBit j)} (hi : i ∈ middleIndex a j) :
    ‖(middleTest i).eval a j X‖ = ‖Vib.Mod.argument a i u‖ := by
  let k := i.2.1.val
  have hk : k ≤ a.topBit j := Nat.le_of_lt_succ i.2.1.isLt
  have b : 16*2^k ≤ a.R j :=
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans large
  have m : midRoot (a.R j) (siteLabel i.1) := (mem_filter.mp (mem_filter.mp hi).2).2
  have same (w) (hw : hex w ≤ 4*2^k) :
      common (a.R j) X (siteLabel i.1+w) = periodic u i.1 w := by
    have h := mid_inside m b hw
    rw [common,Run.mask,ite_eq_left h,eq _ (annulus_mem.mpr h),fullRead_add]
  have e := test_local (F := fun w => common (a.R j) X (siteLabel i.1+w))
    (G := periodic u i.1) same (List.get_mem (tests (2^k)) i.2.2)
  simp only [middleTest,Test.eval,Vib.Mod.argument,norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ √(2^i.2.1.val)/(a.b*√a.β)),pack_norm,Vib.Mod.wallMap_norm hb,
    div_mul_eq_mul_div]
  rw [e]

lemma middle_hit (i : Index a j) :
    ∃ b ∈ middleIndex a j, middleTest b = (indices a j).get i := by
  let f := fun t : Test => if t = (indices a j).get i then (1:ℝ) else 0
  by_contra! miss
  have small : 1 ≤ ∑ k : Index a j, f ((indices a j).get k) :=
    (show (1:ℝ) = f ((indices a j).get i) from (ite_eq_left rfl).symm).trans_le
      (single_le_sum (f := fun k => f ((indices a j).get k))
        (fun _ _ => by unfold f; split <;> norm_num) (mem_univ i))
  rw [middle_index a j f,sum_eq_zero (fun y hy => ite_eq_right (miss y hy))] at small
  exact one_pos.not_ge small

theorem middle_clearance (hb : 0 < a.b) (large : 16*a.scale j ≤ a.R j)
    (eq : ∀ v ∈ supplied (a.R j) true false, X v = fullRead hm (T.symm x) v)
    (margin : ∀ i : Vib.Mod.Idx (a.M j) (a.topBit j),
      clearance (a.R j) < 1-‖wallCoord a T i x‖) (i : Index a j) :
    clearance (a.R j) < 1-‖argument a j i X‖ := by
  obtain ⟨b,hb',e⟩ := middle_hit i
  rw [argument,← e,middle_norm hb large eq hb']
  exact margin b

theorem middle_load (hb : 0 < a.b) (large : 16*a.scale j ≤ a.R j)
    (eq : ∀ v ∈ supplied (a.R j) true false, X v = fullRead hm (T.symm x) v)
    (v : Lattice) :
    stripLoad a j X v ≤ column (univ : Finset (Vib.Mod.Idx (a.M j) (a.topBit j)))
      (fun i y => wallCoord a T i y) (colWeight v) colFactor x := by
  let cost := fun t : Test => (if rad (t.root-v) ≤ 5*2^t.level then
      ((((2^t.level:ℕ):ℝ))^4)⁻¹ else 0) * (((2:ℝ)^t.level)^10*wallH (t.eval a j X))
  change (∑ i : Index a j, cost ((indices a j).get i)) ≤ _
  rw [middle_index a j cost]
  let g := fun i : Vib.Mod.Idx (a.M j) (a.topBit j) =>
    colWeight v i * (colFactor i * wallH (wallCoord a T i x))
  refine le_trans (b := ∑ i ∈ middleIndex a j, g i) (le_of_eq (sum_congr rfl ?_))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro i hi
    simp only [cost,g,wallH,middle_norm hb large eq hi]
    rfl
  intro i _ _
  unfold g colWeight colFactor wallH
  split_ifs <;> positivity

end Orient.Swap.Str
