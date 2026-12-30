import Order.TrialPass
import Order.IdealTrial
import Order.OldLaw
import Order.Localization
import Order.Total
import Orient.Swap.Exchange

/-! Proposition 7.1. The first periodic output is the entire source of
the second exchange. Counting the periodic lifts is needed only at the end. -/
noncomputable section
open LJ MeasureTheory Filter
open scoped Classical ENNReal
namespace Orient
open Concrete

namespace Swap.Str

private lemma next_strip {a : Params} {U : Correction} {j n : ℕ} {p q : Period} {ν : Channel}
    (X : SeamLaw (run a U) j p q ν true false)
    (W : SeamLaw (run a U) j p q ν true true) (eq : W.read (n+1) = X.read (n+1))
    (F : Coordinates a j (n+1) true) :
    (X.read (n+2)).map F.white.project = W.fields.map F.white.project ∧ W.read n = X.read n := by
  have sub : strips (a.R j) (n+1) true ⊆ region (a.R j) (n+2) :=
    (strips_in true).trans (region_mono (n+1).le_succ)
  refine ⟨(X.project_read F sub).trans ?_,?_⟩
  · exact (X.project_read F (strips_in true)).symm.trans
      ((congrArg (Measure.map F.white.project) eq.symm).trans (W.project_read F (strips_in true)))
  exact (W.read_smaller n.le_succ).symm.trans
    ((congrArg (Measure.map (cut (region (a.R j) n))) eq).trans (X.read_smaller n.le_succ))

set_option maxHeartbeats 1200000 in
theorem physical_trials : PhysicalTrials := by
  intro _ w
  obtain ⟨c,K,hc,hk,select⟩ := ideal_selection w
  filter_upwards [select,old_law w,physical_exchange w hc.1 hk,End.seam_context w,
    Evo.Low.small_event w,Evo.Low.fine_event w] with a ideal old action ctx sm fine
  intro num v cold U hu j hi sp _ _ _ persist p hp ν ok pos q ref ang split
  let r := run a U
  obtain ⟨nn,large,meas,⟨b,low⟩,newMass,pinMass,X,score,src⟩ :=
    old num v cold U hu j hi sp p hp ν ok pos q ref ang
  have context := (ctx num v cold U j sp p q hp ref ν ang pos).1
  obtain ⟨Y,fresh,avg,reference⟩ := ideal_trial context sm fine large nn (meas false true).2
    (ideal num v cold U hu j hi)
  have work := action num v cold U hu j hi sp persist p hp ν pos q ref ang split
  refine ⟨c,pairLaws X Y,hc,?_⟩
  intro n hn F G
  let L := pairLaws X Y (n+2)
  obtain ⟨B,value,finish⟩ := reference X n
  obtain ⟨H,start,initial,test⟩ := one_trial nn meas low (work (n+1) hn false) newMass
    F (strips_in false) L X Y (X.project_read F (strips_in false)) rfl src fresh
    (avg _ _ _ F (strips_in false))
  refine ⟨X.selected Y src _,B,H,score.trans_eq start.symm,value.trans_eq initial.symm,
    fun J => ⟨(test J).1,?_⟩⟩
  intro O _ gi
  obtain ⟨count,W,mid,eq,cont⟩ := (test J).2 O gi
  obtain ⟨left,agree⟩ := next_strip X W eq G
  have sub : strips (a.R j) (n+1) true ⊆ region (a.R j) (n+2) :=
    (strips_in true).trans (region_mono (n+1).le_succ)
  obtain ⟨H',start',initial',test'⟩ := one_trial nn meas low
    (work n (Nat.le_trans (Nat.le_succ _) hn) true) pinMass G sub L W Y left rfl cont fresh
    (avg _ _ _ G sub)
  refine ⟨count,H',(mid.symm.trans start'.symm).le,value.trans_eq initial'.symm,
    fun J' => ⟨(test' J').1,?_⟩⟩
  intro O' _ gi'
  obtain ⟨pinned,Z,last,eq',_⟩ := (test' J').2 O' gi'
  obtain ⟨A,hA⟩ := finish Z (eq'.trans agree)
  exact ⟨pinned,A,last.symm.trans_le hA⟩

end Swap.Str

theorem exchanges : Exchanges D := Swap.exchanges_of_trials Swap.Str.physical_trials

theorem proposition71 : Uniform D fun r _ => ∀ j, r.Input j → r.Ratio j := by
  intro w
  filter_upwards [exchanges brascampLieb midpointTransport w,Vib.free_uniform w,
    four_integrals w,proposition51 w] with a exchange free four rare
  intro num valid cold U hu j input
  obtain ⟨fe,sp⟩ := free num valid cold U hu j input
  exact exchange num valid cold U hu j input sp (gates valid hu j) fe
    (four num valid cold U hu j input) (rare num valid cold U hu j input)

end Orient
