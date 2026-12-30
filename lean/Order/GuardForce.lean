import Order.GuardSums

/-! Subtract the rotation of the intrinsic list force. The remaining
change of force acts on physical displacement differences. -/
noncomputable section
open LJ Real Finset Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l L : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {U : Correction} {k : ℕ} {s : G.Sites}

lemma probe_zero (U : Correction) (θ : G.Angles) (k : ℕ) (s : G.Sites) (z : InputVec b) :
    G.probeList a U θ k s (z,0) = Mod.listDifference a U (offsets (listRadius a*2^k))
      k (triPoint l) (G.naturalRead s z) := by
  have zero : G.shiftRead θ s 0 = 0 := by
    funext i
    simp only [shiftRead,← G.tiltMap_apply,map_zero,Pi.zero_apply]
  rw [probeList,zero,add_zero]

lemma change_smooth (mar : Margin a (l/2)) (reg : Regular a.η L U) (θ : G.Angles)
    (sep : Apart (l/2) (triPoint l + G.chartError θ s)
      (insert 0 (offsets (listRadius a*2^k)))) :
    ContDiff ℝ 2 (G.changeList a U θ k s) := by
  have nat : ContDiff ℝ 2 (fun z => G.probeList a U θ k s (z,0)) :=
    (G.probe_smooth mar reg θ k s).comp (contDiff_id.prodMk contDiff_const)
  simp_rw [G.probe_zero] at nat
  apply ContDiff.sub _ nat
  rw [contDiff_iff_contDiffAt]
  intro z
  refine (Mod.difference_smooth (x := z) (q := G.movedRead θ s)
    (z := fun _ => triPoint l + G.chartError θ s) mar reg
    (by simp [offsets_iff]) sep (by simp [G.chartError_zero,triPoint_zero])
    (G.moved_zero θ s) (fun _ => contDiffAt_const) ?_ k).of_le (by norm_num)
  intro i
  simp only [movedRead,naturalRead,shiftRead,Pi.add_apply,← G.tiltMap_apply]
  exact ((G.sampleMap false s i).contDiff.add (G.tiltMap θ s i).contDiff).contDiffAt

lemma change_force (mar : Margin a (l/2)) (reg : Regular a.η L U) (θ : G.Angles)
    (sep : Apart (l/2) (triPoint l + G.chartError θ s)
      (insert 0 (offsets (listRadius a*2^k)))) (z v : InputVec b) :
    let V := offsets (listRadius a*2^k)
    fderiv ℝ (G.changeList a U θ k s) z v - G.listScore a U θ k s z v =
      Mod.listDrift a U V k (triPoint l + G.chartError θ s)
        (G.movedRead θ s z) 0 (G.movedRead θ s v) -
      Mod.listDrift a U V k (triPoint l) (G.naturalRead s z) 0 (G.movedRead θ s v) := by
  intro V
  let F := G.probeList a U θ k s
  let S := fderiv ℝ F (z,0)
  have zero : G.shiftRead θ s 0 = 0 := by
    funext i
    simp only [shiftRead,← G.tiltMap_apply,map_zero,Pi.zero_apply]
  have test (w : InputVec b) : Mod.listDrift a U V k (triPoint l)
      (G.naturalRead s z) 0 (G.naturalRead s v+G.shiftRead θ s w) = S (v,w) := by
    have scale (t : ℝ) : G.shiftRead θ s (t • w) = t • G.shiftRead θ s w := by
      simpa only [zero,zero_add] using G.shift_linear θ s 0 w t
    have eq (t : ℝ) : F ((z,0)+t • (v,w)) = Mod.listDifference a U V k (triPoint l)
        (G.naturalRead s z + t • (G.naturalRead s v+G.shiftRead θ s w)) := by
      simp only [F,probeList,V,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        G.natural_linear,scale,zero_add,smul_add,add_assoc]
    have line := (Mod.Line.along (x := (z,(0:InputVec b)))
      (G.probe_smooth mar reg θ k s).contDiffAt (v,w)).first.deriv
    change deriv (fun t : ℝ => F ((z,0)+t • (v,w))) 0 = S (v,w) at line
    simpa only [Mod.listDrift,eq,smul_zero,add_zero] using line
  have diff := Mod.Line.along (x := z) (G.change_smooth mar reg θ sep).contDiffAt v
  have prev := Mod.Line.along (x := (z,(0:InputVec b)))
    (G.probe_smooth mar reg θ k s).contDiffAt (v,0)
  have left : Mod.listDrift a U V k (triPoint l + G.chartError θ s)
      (G.movedRead θ s z) 0 (G.movedRead θ s v) =
        fderiv ℝ (G.changeList a U θ k s) z v + S (v,0) := by
    apply (diff.add prev).first.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
      Mod.listDifference a U V k (triPoint l + G.chartError θ s + t • 0)
        (G.movedRead θ s z+t • G.movedRead θ s v)) _ |>.deriv
    refine .of_forall fun t => ?_
    dsimp only
    rw [← G.moved_linear,show (z,(0:InputVec b))+t • (v,0) = (z+t • v,0) by simp,
      G.probe_zero,changeList,smul_zero,add_zero,sub_add_cancel]
  rw [left,movedRead,test,
    show (v,v) = (v,(0:InputVec b))+(0,v) by simp,map_add]
  change _ - S (0,v) = _
  ring

end Orient.Vib.Pinned.Net
