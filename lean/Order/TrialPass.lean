import Order.TrialMarginal
import Order.TrialChart

/-! A pass starts and ends in full coordinates. Only the coupling and
the counting estimate use the coordinates of the current strip. -/
noncomputable section
open LJ MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {j n k : ℕ} {p q : Period} {ν : Channel}
  {both o t : Bool} {c K b : ℝ} {Z : ℝ≥0∞} {F : Coordinates a j (n+1) both}

lemma TrialSplit.project_input (S : TrialSplit (run a U) j n p q ν both F)
    (nn : 0 ≤ size a j) (L : SeamLaw (run a U) j p q ν o t)
    {P : Measure Patch} (e : P.map F.white.project = L.fields.map F.white.project) :
    ∃ X : Input (S.system o t) (P.map F.white.project),
      MeasurePreserving (S.E o t).symm X.law L.law ∧ X.score = L.score := by
  rw [e]
  obtain ⟨X,eq,h⟩ := S.input nn L
  exact ⟨X,S.decode_mp eq,h⟩

set_option maxHeartbeats 1000000 in
theorem one_trial (nn : 0 ≤ size a j)
    (meas : ∀ o t, MeasurableSet (seamEvent (run a U) j p q ν o t) ∧
      Measurable (seamCost (run a U) j p q ν o t))
    (low : ∀ e, b ≤ trialCost (run a U) j p q ν e)
    (action : passes (run a U) j n p q ν both K c)
    (mass : seamMass (run a U) j p q ν both both ≤ Z)
    (F : Coordinates a j (n+1) both)
    (sub : strips (a.R j) (n+1) both ⊆ region (a.R j) k)
    (L : FieldLaws a j k)
    (X : SeamLaw (run a U) j p q ν true both)
    (Y : SeamLaw (run a U) j p q ν false true)
    (left : L.source.map F.white.project = X.fields.map F.white.project)
    (right : L.ideal = Y.read k)
    (src : ∀ᵐ z ∂X.law, passSource (run a U) j n p ν both (seamRead (run a U) j p q ν true both z))
    (fresh : ∀ᵐ z ∂Y.law, freshSeam (run a U) j p q ν K (seamRead (run a U) j p q ν false true z))
    (avg : ∀ D ∈ F.blocks, (∫ z, ‖mean D z‖^2 ∂Y.read k) ≤ a.β*a.lam^2*(1+(↑(n+1:ℕ):ℝ))) :
    let r := run a U
    ∃ H : Sample (r := r) F sub L, H.pass.start = X.score ∧ H.pass.fresh = Y.score ∧
      ∀ J : Plan H.slice, H.Local p q ν c J ∧
      ∀ O : H.pass.Outputs J, Integrable H.pass.minus.energy O.g.law →
        Counts H.pass.plus O.f Z ∧
        ∃ W : SeamLaw r j p q ν (!both) true,
          W.score = O.right ∧ W.read n = X.read n ∧
          ∀ᵐ z ∂W.law, secondTarget r j n p ν both (seamRead r j p q ν (!both) true z) := by
  intro r
  obtain ⟨S⟩ := trial_split (r := run a U) F meas
  obtain ⟨f,mp,perm⟩ := trial_perm r j n p ν both (F.mesh_pos.trans_le (mesh_le ..))
  have pr : L.ideal.map F.white.project = Y.fields.map F.white.project := by
    rw [right]; exact Y.project_read F sub
  obtain ⟨x,mx,sx⟩ := S.project_input nn X left
  obtain ⟨y,my,sy⟩ := S.project_input nn Y pr
  rw [← right] at avg
  let E := S.experiment (sub := sub) (L := L) x y f mp avg
  let T := E.sample.pass
  refine ⟨E.sample,E.start.trans sx,E.ideal_value.trans sy,fun J => ?_⟩
  obtain ⟨loc,joint⟩ := S.experiment_joint (sub := sub) (L := L) x y f mp avg
    perm action low (mx.quasiMeasurePreserving.ae src) (my.quasiMeasurePreserving.ae fresh) J
  refine ⟨loc,fun O i => ?_⟩
  have := E.sample.slice.source.1
  have := Couple.prob_of_coupled J.marginals
  have prob : IsProbabilityMeasure (T.inputs J).law := by unfold Pass.inputs; infer_instance
  have hp := S.joint_ae (o := both) (t := both) (A := trialSet r j p ν both both)
    prob O.fst (joint.mono fun _ h => h.1)
  have hm := S.joint_ae (o := !both) (t := true) (A := secondTarget r j n p ν both)
    prob O.snd (joint.mono fun _ h => h.2.1)
  refine ⟨S.counts (f := O.f) hp mass,?_⟩
  obtain ⟨W,eq,score⟩ := S.output (o := !both) (t := true) (f := O.g) J.hm O.gf i
    (hm.mono fun _ h => second_mem h)
  refine ⟨W,score,?_,?_⟩
  · have mz : MeasurePreserving (S.E (!both) true).symm O.g.law W.law :=
      ⟨(S.E (!both) true).symm.measurable,eq.symm⟩
    exact read_transport (X := X) (Z := W) (mx.comp (E.sources J).1)
      (mz.comp O.snd) (joint.mono fun _ h => h.2.2)
  rw [eq]
  exact (S.E (!both) true).symm.measurableEmbedding.ae_map_iff.mpr hm

end Orient.Swap.Str
