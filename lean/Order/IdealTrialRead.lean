import Order.IdealTrialChart

noncomputable section
open LJ MeasureTheory Real
open scoped Classical ENNReal
namespace Orient.Swap.Str.IdealTrial
open Concrete

variable {a : Params} {U : Correction} {j d : ℕ} {p q : Period} {ν : Channel}
  {G : Gibbs d} {c J : ℝ} {I : Ideal a j G c} {T : Field (a.M j) ≃L[ℝ] Vec d}

lemma decode_field (hm : 0 < a.M j) (read : ∀ x, I.read x = fullRead hm (T.symm x))
    (x : Vec d) :
    fieldRead a j false true (decode T x) = cut (Concrete.square (a.M j)) (I.read x) := by
  have eq : Run.periodField (a.M j) (fieldRead a j false true (decode T x)) =
      Run.periodField (a.M j) (I.read x) := by
    rw [← back T,encode_decode,read,read_period]
  funext v
  rw [cut]
  split
  next m =>
    rw [← labels_square] at m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact congrFun eq i
  next m =>
    rw [← square_eq] at m
    exact dite_eq_right m

lemma decode_seam (r : Run) (j : ℕ) (p q : Period) (ν : Channel)
    {Y : Patch} {z : seamSpace r.a j false true}
    (field : fieldRead r.a j false true z = cut (Concrete.square (r.a.M j)) Y)
    (empty : Evo.Dyn.draw z.2 = ∅) :
    seamRead r j p q ν false true z = sampledSeam r j p q ν Y := by
  change outputSeam r j p q ν false true (Evo.Dyn.draw z.2) (fieldRead r.a j false true z) = _
  rw [empty,field]
  simp only [outputSeam,sampledSeam,↓reduceIte,complete_count,End.down_rep,End.sites,
    Finset.image_empty,Finset.union_empty,Finset.image_image]
  rw [square_eq]
  rfl

lemma decode_cut (hm : 0 < a.M j) (read : ∀ x, I.read x = fullRead hm (T.symm x))
    (n : ℕ) (x : Vec d) :
    cut (region (a.R j) n) (fieldRead a j false true (decode T x)) =
      cut (region (a.R j) n) (I.read x) := by
  rw [decode_field hm read]
  funext v
  by_cases m : v ∈ region (a.R j) n
  · have sq : v ∈ Concrete.square (a.M j) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    simp only [cut,ite_eq_left m,ite_eq_left sq]
  simp only [cut,ite_eq_right m]

lemma encode_cut (hm : 0 < a.M j) (read : ∀ x, I.read x = fullRead hm (T.symm x))
    (n : ℕ) (z : seamSpace a j false true) :
    cut (region (a.R j) n) (I.read (encode T z)) =
      cut (region (a.R j) n) (fieldRead a j false true z) := by
  rw [← decode_cut hm read,fieldRead,decode_fst]
  rfl

lemma encode_lp (T : Field (a.M j) ≃L[ℝ] Vec d) (nn : 0 ≤ size a j)
    (Z : SeamLaw (run a U) j p q ν false true) :
    MemLp id 2 (Z.law.map (encode T)) := by
  let P : Measure (seamSpace a j false true) := Z.law
  have : IsProbabilityMeasure P := Z.prob
  change MemLp id 2 (P.map (encode T))
  rw [memLp_map_measure_iff aestronglyMeasurable_id (encode_meas T).aemeasurable]
  refine MemLp.of_bound (encode_meas T).aestronglyMeasurable
    (‖T.toContinuousLinearMap‖*size a j) ?_
  have bound : ∀ᵐ z ∂P, ‖z.1‖ ≤ size a j :=
    Z.support.mono fun _ hz => seam_size nn hz
  filter_upwards [bound] with z hz
  refine (T.toContinuousLinearMap.le_opNorm (relabel a j z.1)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg nn).mpr fun i => ?_
  rw [relabel_apply]
  exact (pi_norm_le_iff_of_nonneg nn).mp hz _

lemma encode_cost (hb : 0 < a.b) (supp : G.support = modelSupport a (a.topBit j) T)
    (en : G.K = modelEnergy a ((run a U).zeroBit j) (a.topBit j) ((run a U).spacing j)
      (a.R j) (idealConstant (run a U) j) J T) (z : seamSpace a j false true)
    (hz : seamRead (run a U) j p q ν false true z ∈ (run a U).seams j p ν) :
    encode T z ∈ G.support ∧
      G.K (encode T z) = seamCost (run a U) j p q ν false true z - log J := by
  let r := run a U
  let u := Run.periodField (a.M j) (fieldRead a j false true z)
  have fin : convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.M j) u ≠ ⊤ :=
    hz.2.2
  constructor
  · rw [supp,modelSupport,Set.mem_preimage,back]
    exact (clear_iff hb).mp fin
  have cost : seamCost (run a U) j p q ν false true z =
      -r.logWeight j p q ν (seamRead r j p q ν false true z) := ite_eq_left hz
  rw [en,modelEnergy,back,cost]
  change (r.complete j (r.spacing j) (a.M j) u).toReal + pinEnergy (a.R j) u -
    idealConstant r j - log J = -(idealConstant r j -
      (r.complete j (r.spacing j) (a.M j) u).toReal - pinEnergy (a.R j) u) - log J
  ring

end Orient.Swap.Str.IdealTrial
