import Order.PairAffine
import Order.AnnulusMotion
import Order.SeamMasks

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem physical_annulus {a : Params} {U : Correction} {L l : ℝ} {S : Finset Lattice}
    {x : Patch} (j : ℕ) (p : Period) (ν : Channel)
    (reg : Regular a.η L U) (sep : Vib.Apart a.η
      (ringPosition l (√a.β)⁻¹ S (restrict S x)) S) (eta : 0 < a.η) :
    -planeH a U (End.sites (physical a j l p ν x) S) =
      barePairs a l S (restrict S x) - ringCorrection U l (√a.β)⁻¹ S (restrict S x) := by
  let z := ringPosition l (√a.β)⁻¹ S (restrict S x)
  let Q := rotP (angle (a.R j) p ν)
  let c := centre (a.R j) p ν
  let A := Q.toIsometryEquiv.trans (IsometryEquiv.addRight c)
  let Y := End.sites (physical a j l p ν x) S
  have read (i : S) : z i.val = triPoint l i.val + (√a.β)⁻¹ • restrict S x i := by
    have eq : extendByZero S (restrict S x) i.val = restrict S x i :=
      congrFun (restrict_extend S (restrict S x)) i
    unfold z ringPosition
    rw [Pi.add_apply,Pi.smul_apply,eq]
  have placed (i : S) : physical a j l p ν x i.val = A (z i.val) := by
    change c + Q (triPoint l i.val) + (√a.β)⁻¹ • Q (restrict S x i) = Q (z i.val) + c
    rw [read,map_add,map_smul]
    abel
  have correction : U none Y = ringCorrection U l (√a.β)⁻¹ S (restrict S x) := by
    have apart : separated none a.η (End.sites z S) := by
      intro u hu v hv ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      exact sep i hi k hk (by rintro rfl; contradiction)
    have eq := reg.2.1 _ apart A
    rw [End.sites,image_image] at eq
    refine (congrArg (U none) ?_).trans eq
    exact image_congr fun i hi => Prod.ext (placed ⟨i,hi⟩) rfl
  let f (i : S) := (A (z i.val),(∅ : Bits))
  have image : Y = univ.image f := by
    unfold Y End.sites
    conv_lhs => arg 2; rw [← attach_image_val (s := S)]
    rw [image_image,attach_eq_univ]
    exact image_congr fun i _ => Prod.ext (placed i) rfl
  have inj : Function.Injective f := by
    intro i k eq
    have same : z i.val = z k.val := A.injective (congrArg Prod.fst eq)
    apply Subtype.ext
    by_contra ne
    exact (norm_sub_pos_iff.mp (eta.trans (sep _ i.property _ k.property ne))) same
  have pairs : (∑ u ∈ Y, ∑ v ∈ Y.erase u, Gen.V a.w.m a.w.n ‖u.1-v.1‖) =
      ∑ i : S, ∑ k ∈ univ.erase i, Gen.V a.w.m a.w.n
        ‖triPoint l (k.val-i.val)+(√a.β)⁻¹ • (restrict S x k-restrict S x i)‖ := by
    rw [image,sum_image inj.injOn]
    refine sum_congr rfl fun i _ => ?_
    rw [← image_erase inj,sum_image inj.injOn]
    refine sum_congr rfl fun k _ => ?_
    change Gen.V a.w.m a.w.n ‖A (z i.val)-A (z k.val)‖ = _
    rw [norm_sub_rev,← dist_eq_norm,A.dist_eq,dist_eq_norm,read,read,
      add_sub_add_comm,triPoint_sub,← smul_sub]
  change -planeH a U Y = _
  rw [planeH,correction,pairs,barePairs]
  ring

end Orient.Swap.Str
