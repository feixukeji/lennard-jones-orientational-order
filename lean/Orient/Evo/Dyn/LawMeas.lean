import Orient.Evo.Dyn.Dilation
import Orient.Evo.Dyn.Factors

noncomputable section
open LJ LJ.Local Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {C A : α → Cloud}
  {z : α → Plane} {V : α → Patch} {j : ℕ}
  {r : Run} {p : Period} {a : Params} {U : Correction} {L : ℝ}

lemma clipped_meas {W : ℕ → Correction} (h : Regular a.η L (W j))
    (p : Period) (mz : Measurable z) (c : Many C) (V : α → Patch) (d : Many A) :
    Measurable fun i => localH a (fun i => clipped a (W i)) j p (z i,C i,V i) (A i) := by
  have t := up_many p mz c
  unfold localH average
  dsimp only
  apply t.powersum
  intro δ _ g mg D md
  refine Measurable.mul ?_ (convolve_meas h _ (mz.comp mg) md ((up_many p mz d).comp mg))
  apply (t.comp mg).prod
  intro κ _ f mf x hx
  have q := (cap_meas (3*K₀ a*a.R j)).comp (hx.fst.sub ((mz.comp mg).comp mf)).norm
  exact Measurable.ite ((md.comp mf).list.item _ hx) q ((measurable_const (a := (1:ℝ))).sub q)

lemma refill_meas (v : a.Valid) (b : BitMeas (run a U) p)
    (h : Regular a.η L ((run a U).U j)) (hr : 0 < a.R j)
    (mz : Measurable z) (c : Many C) (w : Measurable V) (d : Many A) :
    Measurable fun i => refillDensity (run a U) j p (z i,C i,V i) (A i) := by
  let r := run a U
  have f : Measurable fun i => r.refill j p (z i,C i,V i) (A i) :=
    selection_meas a r.spacing _ _ false mz c w d
  have g := gamma_meas b j z w c d
  have q := clipped_meas (W := r.U) h p mz c V d
  convert ((f.mul g).mul q.exp).ennreal_ofReal using 1
  funext i
  simp only [refillDensity,Pi.mul_apply]
  by_cases s : separated p a.η (C i ∪ A i)
  · have e : (run a U).localH j p (z i,C i,V i) (A i) =
        localH a (fun i => clipped a (r.U i)) j p (z i,C i,V i) (A i) :=
      local_clip v.2.2.1 hr s r.U _ _
    rw [e]
  have z₀ : (run a U).gamma j p (z i,C i,V i) (A i) = 0 := by
    rw [Run.gamma]
    exact ite_eq_right fun t => s t.1
  rw [z₀,mul_zero,zero_mul,zero_mul]

theorem kernel_measurable (v : a.Valid) (q : a.τ ≤ 1/100)
    (h : Regular a.η L ((run a U).U j)) (hr : 0 < a.R j) (p : Period) :
    KernelMeas (run a U) j p := by
  let r := run a U
  refine ⟨?_,?_,?_,?_⟩
  · intro δ _ z X m n
    exact prelim_meas a r.spacing j p m n
  · intro δ _ z C v x m _ w d
    exact polygon_meas a j p m C w d
  · intro δ _ z C v A m n w d
    exact old_meas a r.spacing j p m n w d
  · intro δ _ z C u A m n w d
    exact refill_meas v (bit_meas v q U p) h hr m n w d

theorem meas_events (v : a.Valid) (num : Numeric a) (q : a.τ ≤ 1/100)
    (h : (run a U).Input j) (p : Period) : MeasEvents (run a U) j p := by
  refine events (bit_meas v q U p) fun i hi => kernel_measurable v q (h.1 i hi.le).1 ?_ p
  exact Nat.cast_pos.mp (show 0 < (a.R i:ℝ) by
    nlinarith [num.span i,Nat.cast_nonneg (α := ℝ) i])

end Orient.Evo.Dyn
