import Order.OffsetFibre

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

variable {a : Params} {U : Correction} {l L : ℝ} {V : Finset Lattice}
    {z q : Patch}

lemma offset_linear (mar : Margin a l) (reg : Regular a.η L U) (nz : 0 ∉ V)
    (sep : Apart l z (insert 0 V)) (hz : z 0 = 0) (hq : q 0 = 0) (k : ℕ) :
    ∃ F : Patch →ₗ[ℝ] ℝ, ∀ u : Patch, u 0 = 0 →
      listDrift a U V k z q u 0 = F u := by
  let C (u : Patch) : Patch := fun i => u i - u 0
  let D (u : Patch) := listDrift a U V k z q (C u) 0
  have linear (u v : Patch) (r s : ℝ) :
      D (r • u + s • v) = r • D u + s • D v := by
    let Z (x : ℝ × ℝ) := z + (x.1 • C u + x.2 • C v)
    let F (x : ℝ × ℝ) := listDifference a U V k (Z x) q
    have sm : ContDiffAt ℝ 2 F 0 :=
      (difference_smooth (x := (0 : ℝ × ℝ)) (z := Z) (q := fun _ => q) mar reg nz
        (by simpa [Z] using sep) (by simp [Z,C,hz]) (fun _ => hq)
        (fun _ => contDiffAt_const.add ((contDiffAt_fst.smul contDiffAt_const).add
          (contDiffAt_snd.smul contDiffAt_const))) (fun _ => contDiffAt_const) k).of_le
        (by norm_num)
    have eq (b c : ℝ) : D (b • u + c • v) = fderiv ℝ F 0 (b,c) := by
      have cent : C (b • u + c • v) = b • C u + c • C v := by
        funext i
        simp only [C,Pi.add_apply,Pi.smul_apply,smul_sub,add_sub_add_comm]
      simpa only [D,cent,listDrift,F,Z,zero_add,Prod.smul_fst,Prod.smul_snd,
        smul_add,smul_smul,smul_eq_mul,smul_zero,add_zero] using (Line.along sm (b,c)).first.deriv
    have left := eq 1 0
    have right := eq 0 1
    simp only [one_smul,zero_smul,add_zero,zero_add] at left right
    rw [eq r s,left,right,← map_smul,← map_smul,← map_add]
    congr 1
    ext1 <;> simp
  let F : Patch →ₗ[ℝ] ℝ :=
    { toFun := D
      map_add' := fun u v => by simpa using linear u v 1 1
      map_smul' := fun r u => by simpa using linear u u r 0 }
  refine ⟨F,fun u hu => ?_⟩
  change _ = listDrift a U V k z q (C u) 0
  rw [show C u = u by funext i; simp [C,hu]]

lemma offset_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mar : Margin a l) (reg : Regular a.η L U) (nz : 0 ∉ V)
    (sep : Apart l z (insert 0 V)) (hz : z 0 = 0) (k : ℕ)
    (Q : E → Patch) (hQ : ∀ x, Q x 0 = 0) (sm : ∀ i, ContDiff ℝ 6 (fun x => Q x i))
    (u : Patch) (hu : u 0 = 0) :
    Continuous (fun x => listDrift a U V k z (Q x) u 0) := by
  let F (w : E × ℝ) := listDifference a U V k (z+w.2 • u) (Q w.1)
  have smooth (x : E) : ContDiffAt ℝ 2 F (x,0) :=
    (difference_smooth (x := (x,(0:ℝ))) (z := fun w => z+w.2 • u) (q := fun w => Q w.1)
      mar reg nz (by simpa using sep) (by simp [hz,hu]) (fun w => hQ w.1)
      (fun _ => contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const))
      (fun i => ((sm i).comp contDiff_fst).contDiffAt) k).of_le (by norm_num)
  have eq (x : E) : listDrift a U V k z (Q x) u 0 = fderiv ℝ F (x,0) (0,1) := by
    have path (t : ℝ) : (x,(0:ℝ)) + t • (0,1) = (x,t) := by simp
    simpa only [listDrift,smul_zero,add_zero,path,F] using (Line.along (smooth x) (0,1)).first.deriv
  rw [funext eq,continuous_iff_continuousAt]
  intro x
  have ev : ContinuousAt (fun w => fderiv ℝ F w (0,1)) (x,0) :=
    ((smooth x).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  exact ev.comp (f := fun y => (y,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const)

end Orient.Vib.Mod
