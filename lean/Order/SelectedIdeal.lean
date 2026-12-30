import Order.IdealSelection
import Order.IdealSewing
import Order.MiddleLoad

noncomputable section
open LJ LJ.Local Set Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def sampledSeam (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (Y : Patch) : Seam :=
  let y := cut (Concrete.square (r.a.M j)) Y
  ⟨false,true,∅,idealCloud r.a j (r.spacing j) p q ν y,y,(r.a.M j)^2⟩

def IdealSample (r : Run) (j : ℕ) (p _q : Period) (ν : Channel) (K : ℝ) (e : Seam) :=
  e ∈ r.seams j p ν ∧
    (∀ i, clearance (r.a.R j) < 1-‖argument r.a j i e.field‖) ∧
    (∑ v ∈ Concrete.square (r.a.M j), stripLoad r.a j e.field v ^ 4) ≤ K*(r.a.R j:ℝ)^2

theorem ideal_sample {a : Params} {U : Correction} {j d : ℕ} {p q : Period} {ν : Channel}
    {G : Gibbs d} {c K J : ℝ} {Y : Ideal a j G c} {A : Set (Vec d)}
    (n : Numeric a) (v : a.Valid) (cold : a.Cold) (sm : Evo.Low.Small a) (fine : Evo.Low.Fine a)
    (sp : (run a U).Spaced j) (ref : (run a U).reference j q)
    (ang : q.angle = (run a U).fitAngle j p ν) (hm : 0 < a.M j)
    (large : 16*a.scale j ≤ a.R j) (T : Field (a.M j) ≃L[ℝ] Vec d)
    (supp : G.support = modelSupport a (a.topBit j) T)
    (en : G.K = modelEnergy a ((run a U).zeroBit j) (a.topBit j) ((run a U).spacing j) (a.R j)
      (idealConstant (run a U) j) J T)
    (read : ∀ x, Y.read x = fullRead hm (T.symm x))
    (good : Conditioned Y K (Finset.univ : Finset (Vib.Mod.Idx (a.M j) (a.topBit j)))
      (fun i x => wallCoord a T i x) colFactor colWeight A) {x : Vec d} (hx : x ∈ A) :
    let r := run a U
    let e := sampledSeam r j p q ν (Y.read x)
    IdealSample r j p q ν K e ∧ -r.logWeight j p q ν e = G.K x + log J := by
  intro r
  rw [read x]
  intro e
  obtain ⟨mem,pos,margin,cost⟩ := good.2.2.1 x hx
  have hb : 0 < a.b := v.2.2.2.2.2.2.2.1
  rw [supp] at mem
  have fin : convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.M j) (T.symm x) ≠ ⊤ :=
    (clear_iff hb).mpr mem
  have bound : ∀ w ∈ Concrete.square (a.M j), ‖fullRead hm (T.symm x) w‖ ≤ displacement (a.R j) := by
    rw [← read x]
    exact pos
  obtain ⟨sew,period⟩ := ideal_sewing n v cold sm fine sp ref ang hm (T.symm x) fin bound
  have eq (w) (m : w ∈ supplied (a.R j) true false) : e.field w = fullRead hm (T.symm x) w :=
    ite_eq_left (Finset.mem_filter.mp m).1
  refine ⟨⟨sew,middle_clearance hb large eq (fun i => margin i (Finset.mem_univ _)),?_⟩,?_⟩
  · refine le_trans (Finset.sum_le_sum fun w _ => ?_) cost
    refine pow_le_pow_left₀ ?_ (middle_load hb large eq w) 4
    unfold stripLoad load
    refine Finset.sum_nonneg fun i _ => ?_
    unfold middleWeight middleScale wallH
    split_ifs <;> positivity
  have pe : Run.periodField (a.M j) e.field = T.symm x := period
  change -(idealConstant r j -
    (r.complete j (r.spacing j) (a.M j) (Run.periodField (a.M j) e.field)).toReal -
    pinEnergy (a.R j) (Run.periodField (a.M j) e.field)) = G.K x + log J
  rw [pe,en,modelEnergy,sub_add_cancel]
  change -(idealConstant r j - (r.complete j (r.spacing j) (a.M j) (T.symm x)).toReal -
    pinEnergy (a.R j) (T.symm x)) =
    (r.complete j (r.spacing j) (a.M j) (T.symm x)).toReal +
      pinEnergy (a.R j) (T.symm x) - idealConstant r j
  ring

end Orient.Swap.Str
