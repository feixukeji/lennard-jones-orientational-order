import Order.GraphTail

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q H : ℝ} (G : Net b p y l q)
    {m N : ℕ} {a : Params} {U : Correction}

lemma outer_line (mar : Margin a l) (reg : Regular a.η H U) (R r : ℝ) (n k : ℕ)
    (I : Finset (TestIndex b m)) (u w : InputVec b) :
    HasDerivAt (fun t : ℝ => G.outerEnergy a U R r n k I (u+t • w))
      (G.outerForce a U R r n k I u w) 0 := by
  unfold outerEnergy outerForce tailDrive
  refine HasDerivAt.fun_add (HasDerivAt.fun_add ?_ ?_) (G.wall_line a k _ u w)
  · unfold rootDrive
    refine HasDerivAt.fun_sum fun v hv => HasDerivAt.div_const ?_ _
    have ne := ((offsets_iff _ _).mp (mem_sdiff.mp hv).1).1
    refine HasDerivAt.fun_sum fun i _ => ?_
    have sm : ContDiff ℝ 2 (G.pairTerm a i v) :=
      ((pair_smooth mar (Mod.tri_le ne l)).of_le (m := 2) (by norm_num)).comp
        (G.sampleMap false i v).contDiff
    exact (Mod.Line.along (x := u) sm.contDiffAt w).first
  · unfold longItems
    refine HasDerivAt.fun_sum fun j _ => ?_
    rw [itemDrive, smul_apply, smul_eq_mul, _root_.sum_apply, ← div_eq_inv_mul]
    unfold groupAt
    refine HasDerivAt.div_const ?_ _
    exact HasDerivAt.fun_sum fun i _ =>
      (Mod.Line.along (x := u) (G.itemAt_smooth mar reg j i).contDiffAt w).first

lemma outer_test (a : Params) (U : Correction) (R r : ℝ) (n k : ℕ)
    (I : Finset (TestIndex b m)) (D : Finset Lattice) (f : Lattice → Fin N)
    (E : Vec (N*2) →ₗᵢ[ℝ] InputVec b) (z : InputVec b) (ζ : Lattice → ℝ) (P : Patch) :
    G.outerForce a U R r n k I z (variation D f E ζ P) =
      Block.tested ζ P (G.outerValues a U R r n k I D f E z) := by
  let L : InputVec b →L[ℝ] ℝ :=
    (∑ v ∈ outerPairs l r n, (12:ℝ)⁻¹ • ∑ i ∈ G.pairRoots R v, fderiv ℝ (G.pairTerm a i v) z) +
      (∑ j ∈ outerLists r n, G.itemDrive a U j (G.core (listRadius a) j) z) +
      ∑ i ∈ I \ nearTests I r, fderiv ℝ (G.fee a k i) z
  have eval (w : InputVec b) : G.outerForce a U R r n k I z w = L w := by
    simp only [L, outerForce, tailDrive, rootDrive, longItems, wallDrive, add_apply,
      _root_.sum_apply, smul_apply, smul_eq_mul, div_eq_inv_mul]
  simp only [outerValues, eval, variation, Block.tested, map_sum, map_smul, smul_eq_mul, mul_assoc]

end Orient.Vib.Pinned.Net
