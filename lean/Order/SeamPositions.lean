import Orient.Swap.End.Pieces
import Orient.Evo.Lower

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical ENNReal
namespace Orient.Swap.End
open Concrete

private lemma seam_square (M : ℕ) :
    let b : Lattice := ((M/2:ℕ),(M/2:ℕ))
    Concrete.square M = univ.image (fun i : Fin M × Fin M => Evo.Low.repIdx i-b) := by
  intro b
  ext v
  simp only [Concrete.square,mem_product,mem_Ico,mem_image,mem_univ,true_and]
  constructor
  · intro h
    let i : Fin M := ⟨(v.1+↑(M/2)).toNat,by omega⟩
    let k : Fin M := ⟨(v.2+↑(M/2)).toNat,by omega⟩
    refine ⟨(i,k),?_⟩
    apply Prod.ext <;> simp only [Evo.Low.repIdx,b,i,k,Prod.fst_sub,Prod.snd_sub] <;> omega
  rintro ⟨⟨i,k⟩,rfl⟩
  simp only [Evo.Low.repIdx,b,Prod.fst_sub,Prod.snd_sub]
  omega

theorem seam_positions {a : Params} {U : Correction} {j : ℕ} {p q : Period}
    {ν : Channel} {e : Seam} (hb : 0 < a.β)
    (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) (ht : e.periodic = true) (ho : e.oldCore = false) :
    let r := run a U
    let u := Run.periodField (r.a.M j) e.field
    ∃ x : Plane, e.physical = Evo.physical q (Evo.Low.placeField r j q u x) := by
  intro r u
  let b : Lattice := ((r.a.M j/2:ℕ),(r.a.M j/2:ℕ))
  let x := √r.a.β • ((rotP q.angle).symm (centre (r.a.R j) p ν) - triPoint (r.spacing j) b)
  have same (i : Evo.Index r j) :
      seamField r j p ν e (Evo.Low.repIdx i-b) = Evo.Low.placeField r j q u x i := by
    have ang : Concrete.angle (r.a.R j) p ν = q.angle := ha.symm
    have field : e.field (Evo.Low.repIdx i-b) = u i := rfl
    have pos : 0 < r.a.β := hb
    rw [seamField,Concrete.physical,motion,ang,field,← triPoint_sub,
      Evo.Low.placeField,Evo.positions,Evo.nominal]
    simp only [x,Evo.Low.repIdx,map_add,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply,
      smul_add,inv_smul_smul₀ (Real.sqrt_pos.mpr pos).ne']
    abel
  have core : e.core = ∅ := he.1.2.1 ho
  have period : seamPeriod p q e = q := by simp [seamPeriod,ht]
  have labels : supplied (a.R j) e.oldCore e.periodic = Concrete.square (r.a.M j) := by
    rw [ho,ht]
    change supplied (a.R j) false true = Concrete.square (100*a.R j)
    simp [supplied]
  refine ⟨x,?_⟩
  rw [physical_eq ref ha he,period,core,labels,seam_square]
  simp only [down,Run.move,sites,image_empty,union_empty,image_image,id_eq,Evo.physical]
  exact image_congr fun i _ => Prod.ext (congrArg q.wrap (same i)) rfl

end Orient.Swap.End
