import Order.DefectGraph

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma adjusted_components (u : b.Space) (t : Fin 6) (i : G.Sites) :
    G.components false u (adjust G.ext.layout t i) =
      (symmetry t false).Q.symm (G.components false u i) := by
  have compose (a t : Fin 6) (x : Plane) :
      (symmetry (a+t) false).Q x = (symmetry a false).Q ((symmetry t false).Q x) := by
    refine congrFun (ext_direction (A := (symmetry (a+t) false).Q)
      (B := fun z => (symmetry a false).Q ((symmetry t false).Q z))
      (d := pt (eu 0)) (Rigid.unit_norm 0) ?_ ?_ ?_ ?_) x
    · simp [symmetry_eu,indexDir]
    · simp [symmetry_normal,signed,symmetry_eu,indexDir]
    all_goals intros; simp only [map_add,map_smul]
  change (symmetry (i.2+t) false).Q.symm (G.lift u i.1) =
    (symmetry t false).Q.symm ((symmetry i.2 false).Q.symm (G.lift u i.1))
  apply (symmetry (i.2+t) false).Q.injective
  rw [LinearIsometryEquiv.apply_symm_apply,compose,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

lemma stride_energy (phys : Bool) (u : b.Space) (k : Fin 6) :
    (∑ i : G.Sites, ‖G.components phys u (stride G.frame k i)-G.components phys u i‖^2) =
      2*G.gradient phys u := by
  have invariant (t : Fin 6) (i j : G.Sites) :
      ‖G.components phys u (adjust G.ext.layout t i) -
        G.components phys u (adjust G.ext.layout t j)‖ =
      ‖G.components phys u i - G.components phys u j‖ := by
    cases phys
    · rw [adjusted_components,adjusted_components,← map_sub,LinearIsometryEquiv.norm_map]
    · rfl
  have shift (t : Fin 6) (i : G.Sites) :
      adjust G.ext.layout t (stride G.frame t i) =
        stride G.frame 0 (adjust G.ext.layout t i) := by
    have id0 (j : G.Sites) : adjust G.ext.layout 0 j = j := by
      change (j.1,j.2+0) = j
      rw [add_zero]
    simp only [stride,Equiv.trans_apply,id0,neg_zero]
    let j := G.fans.back (adjust G.ext.layout t i)
    change (j.1,j.2+(3 + -t)+t) = (j.1,j.2+(3+0))
    rw [add_assoc,add_assoc,neg_add_cancel]
  let cost (t : Fin 6) (i : G.Sites) :=
    ‖G.components phys u (stride G.frame t i) - G.components phys u i‖^2
  have same (t : Fin 6) : ∑ i, cost t i = ∑ i, cost 0 i := by
    refine Fintype.sum_equiv (adjust G.ext.layout t) _ _ fun i => ?_
    unfold cost
    rw [← shift,invariant]
  have single (t : Fin 6) : move G.frame (eu t) = stride G.frame t := by
    have len : hex (eu t) = 1 := Rigid.hex_one.mpr ⟨t,rfl⟩
    have dir : pathDir (eu t) 0 = t := by
      apply Rec.Fibre.eu_inj
      simpa only [len,pointAt,sum_range_one] using finish (eu t)
    rw [move,len,steps,dir]
    rfl
  have unit (t : Fin 6) : grad (G.samples phys u) (eu t) = ∑ i, cost 0 i := by
    refine Eq.trans ?_ (same t)
    change (∑ i : G.Sites, ‖G.diff phys u i (eu t)‖^2) = _
    simp only [diff_eq,single,cost]
  change (∑ i, cost k i) = _
  rw [same k,gradient,nearest,orbit,show R (R e) = eu 2 by decide,
    show R e = eu 1 by decide,show e = eu 0 by decide]
  simp only [unit]
  ring

theorem route_energy (phys : Bool) (u : b.Space) (v : Lattice) :
    (∑ i : G.Sites, ‖G.diff phys u i v‖^2) ≤ 2*(hex v:ℝ)^2*G.gradient phys u := by
  let X := G.components phys u
  let D (j : ℕ) (i : G.Sites) := X (steps G.frame v (j+1) i) - X (steps G.frame v j i)
  have along (i : G.Sites) : (∑ j ∈ range (hex v), D j i) = G.diff phys u i v := by
    rw [diff_eq]
    exact sum_range_sub (fun j => X (steps G.frame v j i)) (hex v)
  have per (j : ℕ) : (∑ i, ‖D j i‖^2) = 2*G.gradient phys u :=
    (Equiv.sum_comp (steps G.frame v j) (fun i =>
      ‖X (stride G.frame (pathDir v j) i) - X i‖^2)).trans (G.stride_energy phys u _)
  calc
    _ ≤ ∑ i : G.Sites, (hex v:ℝ) * ∑ j ∈ range (hex v), ‖D j i‖^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← along i]
      simpa only [card_range] using Mod.sum_square (range (hex v)) (fun j => D j i)
    _ = _ := by
      rw [← mul_sum,sum_comm]
      simp only [per,sum_const,card_range,nsmul_eq_mul]
      ring

end Orient.Vib.Pinned.Net
