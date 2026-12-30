import Order.GuardRead

/-! The coefficient of the change of displacement map. Both entries of
the auxiliary product space are linear in the fields. The second is
set to zero before differentiating with respect to the sample. -/
noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l L : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {U : Correction}

def probeList {q : ℝ} (G : Net b p y l q) (a : Params) (U : Correction) (θ : G.Angles) (k : ℕ) (s : G.Sites)
    (w : InputVec b × InputVec b) :=
  Mod.listDifference a U (offsets (listRadius a*2^k)) k (triPoint l)
    (G.naturalRead s w.1 + G.shiftRead θ s w.2)

def listScore {q : ℝ} (G : Net b p y l q) (a : Params) (U : Correction) (θ : G.Angles) (k : ℕ) (s : G.Sites)
    (z : InputVec b) : InputVec b →L[ℝ] ℝ :=
  (fderiv ℝ (G.probeList a U θ k s) (z,0)).comp (ContinuousLinearMap.inr ℝ _ _)

lemma probe_smooth (mar : Margin a (l/2)) (reg : Regular a.η L U)
    (θ : G.Angles) (k : ℕ) (s : G.Sites) : ContDiff ℝ 2 (G.probeList a U θ k s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  let q (w : InputVec b × InputVec b) := G.naturalRead s w.1+G.shiftRead θ s w.2
  refine (Mod.difference_smooth (z := fun _ => triPoint l) (x := x) (q := q)
    (V := offsets (listRadius a*2^k)) mar reg (by simp [offsets_iff])
    (tri_apart (half_lt_self hl) _) (fun _ => triPoint_zero _)
    (fun w => by simp [q,G.natural_zero,G.shift_zero])
    (fun _ => contDiffAt_const) ?_ k).of_le (by norm_num)
  intro i
  simp only [q,Pi.add_apply,naturalRead,shiftRead,← G.tiltMap_apply]
  exact ((G.sampleMap false s i).contDiff.comp contDiff_fst).contDiffAt.add
    ((G.tiltMap θ s i).contDiff.comp contDiff_snd).contDiffAt

lemma listScore_smooth (mar : Margin a (l/2)) (reg : Regular a.η L U)
    (θ : G.Angles) (k : ℕ) (s : G.Sites) (v : InputVec b) :
    ContDiff ℝ 1 (fun x => G.listScore a U θ k s x v) := by
  have sm := (G.probe_smooth mar reg θ k s).fderiv_right (m := 1) (by norm_num)
  exact (sm.comp (contDiff_id.prodMk contDiff_const)).clm_apply (contDiff_const (c := (0,v)))

lemma shift_linear (θ : G.Angles) (s : G.Sites) (x v : InputVec b) (t : ℝ) :
    G.shiftRead θ s (x+t • v) = G.shiftRead θ s x + t • G.shiftRead θ s v := by
  funext i
  simp only [shiftRead,← G.tiltMap_apply,map_add,map_smul,Pi.add_apply,Pi.smul_apply]

lemma natural_linear (s : G.Sites) (x v : InputVec b) (t : ℝ) :
    G.naturalRead s (x+t • v) = G.naturalRead s x + t • G.naturalRead s v := by
  funext i
  simp only [naturalRead,map_add,map_smul,Pi.add_apply,Pi.smul_apply]

lemma moved_linear (θ : G.Angles) (s : G.Sites) (x v : InputVec b) (t : ℝ) :
    G.movedRead θ s (x+t • v) = G.movedRead θ s x + t • G.movedRead θ s v := by
  rw [movedRead,shift_linear,natural_linear,movedRead,movedRead,smul_add]
  abel

lemma listScore_eval (mar : Margin a (l/2)) (reg : Regular a.η L U)
    (θ : G.Angles) (k : ℕ) (s : G.Sites) (z v : InputVec b) :
    G.listScore a U θ k s z v =
      Mod.listDrift a U (offsets (listRadius a*2^k)) k (triPoint l)
        (G.naturalRead s z) 0 (G.shiftRead θ s v) := by
  have h := (Mod.Line.along ((G.probe_smooth mar reg θ k s).contDiffAt (x := (z,0))) (0,v))
  have zero : G.shiftRead θ s 0 = 0 := by
    funext i
    simp only [shiftRead,← G.tiltMap_apply,map_zero,Pi.zero_apply]
  have e (t : ℝ) : G.shiftRead θ s (t • v) = t • G.shiftRead θ s v := by
    simpa only [zero,zero_add] using G.shift_linear θ s 0 v t
  change fderiv ℝ (G.probeList a U θ k s) (z,0) (0,v) = _
  simpa only [Mod.listDrift,probeList,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,zero_add,e,smul_zero,add_zero] using h.first.deriv.symm

end Orient.Vib.Pinned.Net
