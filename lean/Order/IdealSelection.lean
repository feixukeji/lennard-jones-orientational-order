import Order.IdealScale
import Order.IdealReadout
import Order.IdealWalls
import Order.Stability

/-! One conditioning of the complete pinned ensemble for all strips.
The auxiliary constants are independent of the section and the period. -/
noncomputable section
open LJ Real MeasureTheory Filter Set
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def idealSelection (r : Run) (j : ℕ) (c K : ℝ) :=
  ∃ (hm : 0 < r.a.M j) (d : ℕ) (T : Field (r.a.M j) ≃L[ℝ] Vec d)
    (J : ℝ) (G : Gibbs d) (Y : Ideal r.a j G c) (A : Set (Vec d)),
    0 < J ∧ (volume : Measure (Field (r.a.M j))).map T = ENNReal.ofReal J • volume ∧
    G.Z = logZ (r.ideal j) ∧
    G.support = modelSupport r.a (r.a.topBit j) T ∧
    G.K = modelEnergy r.a (r.zeroBit j) (r.a.topBit j) (r.spacing j) (r.a.R j)
      (idealConstant r j) J T ∧
    (∀ x, Y.read x = fullRead hm (T.symm x)) ∧
    Conditioned Y K (Finset.univ : Finset (Vib.Mod.Idx (r.a.M j) (r.a.topBit j)))
      (fun i x => wallCoord r.a T i x) colFactor colWeight A

theorem ideal_selection (w : Window) :
    ∃ c K : ℝ, c ∈ Ioc (0:ℝ) 1 ∧ 0 < K ∧
      ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U → ∀ j,
        (run a U).Input j → idealSelection (run a U) j c K := by
  obtain ⟨c,C,hc,valid⟩ := ideal_scale w
  obtain ⟨K,hK,budget⟩ := col_budget
  have hc' : 0 < curvature c/4 := div_pos (curvature_pos hc) (by norm_num)
  refine ⟨curvature c/4,K,⟨hc',by linarith [show curvature c ≤ 1 from min_le_left _ _]⟩,hK,?_⟩
  filter_upwards [valid,cold_enough w hc' K,Vib.free_uniform w] with a law temp free
  intro n v cold U hu j inp
  let r := run a U
  obtain ⟨hr,size,p,large⟩ := law.2 U n v cold j inp
  have hm : 0 < a.M j := by unfold Params.M; omega
  have hp : (pinSet (a.R j) (a.M j)).Nonempty := Vib.pin_nonempty hr
  obtain ⟨d,T,metric⟩ := metric_coords hp
  obtain ⟨fe,_⟩ := free n v cold U hu j inp
  have pos : 0 < r.ideal j := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le fe.2.2.2.1
  obtain ⟨J,G,hJ,vol,eq,supp,energy,center⟩ :=
    model_law p metric hp (ideal_normalized a U j pos fe.2.2.2.2)
  have strong := model_strong p metric supp energy
  obtain ⟨Y,read⟩ := ideal_readout (a := a) (j := j) hm T metric center strong
  have walls := ideal_walls p metric supp energy center size law.1
  obtain ⟨A,cond⟩ := conditioning midpointTransport Y hc' hK (temp n) walls
    (s := colFactor) (u := colWeight) (fun _ _ _ _ => by
      simp only [colWeight]; split <;> positivity)
    (budget (a.R j) (a.topBit j) (singleRate a c) large)
  exact ⟨hm,d,T,J,G,Y,A,hJ,vol,eq,supp,energy,read,cond⟩

end Orient.Swap.Str
