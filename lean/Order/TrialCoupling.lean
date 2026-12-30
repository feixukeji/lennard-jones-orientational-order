import Order.TrialPermutation

/-! Evaluate both outputs under the very same coupling. In addition to
the local bound, keep the inner cut for the next disintegration. -/
noncomputable section
open LJ MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {j n k : ℕ} {p q : Period} {ν : Channel}
    {both : Bool} {K c b : ℝ} {F : Coordinates a j (n+1) both}
    {sub : strips (a.R j) (n+1) both ⊆ region (a.R j) k}
    {L : FieldLaws a j k}

namespace TrialSplit

variable (S : TrialSplit (run a U) j n p q ν both F)
  (x : Input (S.system true both) (L.source.map F.white.project))
  (y : Input (S.system false true) (L.ideal.map F.white.project))
  (f : restMap a j n both)
  (mp : MeasurePreserving f
    ((trialVol (run a U) j n p ν both true both).prod (trialVol (run a U) j n p ν both false true))
    ((trialVol (run a U) j n p ν both both both).prod
      (trialVol (run a U) j n p ν both (!both) true)))
  (avg : ∀ D ∈ F.blocks, (∫ z, ‖mean D z‖^2 ∂L.ideal) ≤ a.β*a.lam^2*(1+(↑(n+1:ℕ):ℝ)))

def experiment : Experiment (r := run a U) F sub L :=
  ⟨S.system true both,S.system false true,S.system both both,S.system (!both) true,
    x,y,f,mp,avg⟩

private lemma energy_at {o t : Bool} (z : Vec F.white.dim × trialRest a j n both o t)
    {u : Seam} (e : S.decode o t z = u) (mem : u ∈ (run a U).seams j p ν) :
    (S.system o t).energy z = -(run a U).logWeight j p q ν u - log S.J := by
  change trialCost _ _ _ _ _ (S.decode o t z) - log S.J = _
  rw [e,trialCost,ite_eq_left mem]

lemma experiment_joint (perm : rearranges a j n both f)
    (action : passes (run a U) j n p q ν both K c)
    (low : ∀ e, b ≤ trialCost (run a U) j p q ν e)
    (src : ∀ᵐ z ∂x.law, passSource (run a U) j n p ν both (S.decode true both z))
    (fresh : ∀ᵐ z ∂y.law, freshSeam (run a U) j p q ν K (S.decode false true z))
    (J : Plan (S.experiment (sub := sub) (L := L) x y f mp avg).sample.slice) :
    let r := run a U
    let H := (S.experiment (sub := sub) (L := L) x y f mp avg).sample
    let T := H.pass
    H.Local p q ν c J ∧
    ∀ᵐ z ∂(T.inputs J).law,
      trialSet r j p ν both both (S.decode both both (T.fstOut z)) ∧
      secondTarget r j n p ν both (S.decode (!both) true (T.sndOut z)) ∧
      cut (region (a.R j) n) (S.decode (!both) true (T.sndOut z)).field =
        cut (region (a.R j) n) (S.decode true both (T.fstIn z)).field := by
  intro r H T
  obtain ⟨A,C,D,split,ha,hc,hd,cost,tail,point⟩ := action
  obtain ⟨mx,my⟩ := (S.experiment (sub := sub) (L := L) x y f mp avg).sources J
  have good := (mx.quasiMeasurePreserving.ae src).and (my.quasiMeasurePreserving.ae fresh)
  have joint : ∀ᵐ z ∂(T.inputs J).law,
      let X := S.decode true both (T.fstIn z)
      let Y := S.decode false true (T.sndIn z)
      let u := plusSeam r j n p q ν both X Y
      let v := minusSeam r j n p q ν both X Y
      (passSource r j n p ν both X ∧ freshSeam r j p q ν K Y) ∧
        S.decode both both (T.fstOut z) = u ∧ S.decode (!both) true (T.sndOut z) = v := by
    filter_upwards [good] with z hz
    exact ⟨hz,S.decode_perm perm z (point _ _ hz.1 hz.2).1⟩
  constructor
  · refine ⟨stripPart r j p ν,A,C,D,1,1,b-log S.J,split,ha,hc,hd,cost,tail,?_⟩
    filter_upwards [joint] with z hz
    let X := S.decode true both (T.fstIn z)
    let Y := S.decode false true (T.sndIn z)
    let u := plusSeam r j n p q ν both X Y
    let v := minusSeam r j n p q ν both X Y
    obtain ⟨⟨sx,sy⟩,eu,ev⟩ := hz
    obtain ⟨cross,_,_,load,smooth,wall⟩ := point X Y sx sy
    refine ⟨X,Y,u,v,stripLoad a j Y.field,cross,
      Prod.ext (S.decode_coord (o := true) (t := both) (T.fstIn z))
        (S.decode_coord (o := false) (t := true) (T.sndIn z)),
      sub_le_sub (low (S.decode both both (T.fstOut z))) le_rfl,
      sub_le_sub (low (S.decode (!both) true (T.sndOut z))) le_rfl,?_,load,smooth,wall⟩
    have ep := S.energy_at (T.fstOut z) eu cross.ha
    have em := S.energy_at (T.sndOut z) ev cross.hb
    have ex := S.energy_at (o := true) (t := both) (T.fstIn z) (u := X) rfl cross.hx
    have ey := S.energy_at (o := false) (t := true) (T.sndIn z) (u := Y) rfl cross.hy
    exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) ep em) (congrArg₂ (· + ·) ex ey)).trans
      (show (-r.logWeight j p q ν u - log S.J + (-r.logWeight j p q ν v - log S.J)) -
          (-r.logWeight j p q ν X - log S.J + (-r.logWeight j p q ν Y - log S.J)) =
          r.logWeight j p q ν X + r.logWeight j p q ν Y -
            (r.logWeight j p q ν u + r.logWeight j p q ν v) by ring)
  filter_upwards [joint] with z hz
  obtain ⟨⟨sx,sy⟩,eu,ev⟩ := hz
  obtain ⟨_,tu,tv,_⟩ := point _ _ sx sy
  rw [eu,ev]
  exact ⟨tu,tv,exchanged_cut _ _ (F.mesh_pos.trans_le (mesh_le ..)) both⟩

end TrialSplit
end Orient.Swap.Str
