import Orient.Evo.Dyn.Completion

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {α : Type} [MeasurableSpace α] {z : α → Plane} {C A : α → Cloud} {V Y : α → Patch}

lemma regularity_meas (a : Params) (j : ℕ) (m : Measurable Y) (v : Measurable V) :
    Measurable fun i => regularity a j (Y i) (V i) := by
  unfold regularity
  dsimp only
  have d : Measurable (fun i => Y i - V i) := m.sub v
  refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_
  · refine Finset.measurable_fun_prod _ fun k _ => ?_
    exact (cap_meas _).comp (((measurable_pi_apply k).comp d).norm)
  · refine Finset.measurable_fun_prod _ fun k _ => ?_
    split
    · exact (cap_meas _).comp ((((measurable_pi_apply k.1).comp d).sub
        ((measurable_pi_apply (k.1+eu k.2)).comp d)).norm)
    exact measurable_const
  · refine Finset.measurable_fun_prod _ fun k _ => Finset.measurable_fun_prod _ fun i _ => ?_
    exact lengths_meas m k i (f := fun z => rise 1 2 ((a.R j:ℝ)*(1-Real.sqrt (2^i)*z/a.b)))
      (by fun_prop)
  refine Finset.measurable_fun_prod _ fun k _ => ?_
  exact list_meas (rectangles a (a.R j) k)
    (fun D i => cap (a.C₁*a.lam*((a.R j:ℝ)/mesh a (a.R j) k)^(1/8:ℝ)) ‖mean D (Y i-V i)‖)
    fun D _ => (cap_meas _).comp (mean_meas D d).norm

lemma detect_meas (a : Params) (j : ℕ) (l : ℝ) (p : Period)
    (u : Measurable z) (W : α → Cloud) (v : Measurable V) (d : Many A) :
    Measurable fun i => detect a j l p (z i,W i,V i) (A i) := by
  have t := centre_meas (a.R j) p u W v
  have r := angle_meas (a.R j) p u W v
  have f := matrix_meas (a.R j) p u W v
  unfold detect
  dsimp only
  refine Measurable.mul (Measurable.mul ((cap_meas _).comp
    (frob_meas.comp (f.sub ((rot_meas r _).prodMk (rot_meas r _))))) ((cap_meas _).comp
      (u.sub t).norm)) (Measurable.sub measurable_const ?_)
  apply d.prod
  intro δ _ g mg x mx
  exact measurable_const.sub (((cap_meas _).comp
    (((liftAt_meas p (u.comp mg) mx.fst).sub (t.comp mg)).norm)).mul
      (trigger_meas (lift_listed (d.comp mg) p) mx a l j))

lemma selection_meas (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (o : Bool)
    (u : Measurable z) (c : Many C) (v : Measurable V) (d : Many A) :
    Measurable fun i => weight a l j p (z i,C i,V i) (A i) o := by
  let R := a.R j
  let H := patch R o
  let lo := if o then a.τ/2 else a.τ/10
  let hi := if o then a.τ else a.τ/8
  let F := fun i (X : Patch) =>
    (∏ w ∈ H.filter (· ∈ band a j), cap (K₀ a*R) ‖X w-z i‖) *
    (∏ w ∈ H, Concrete.star (Concrete.support p (C i ∪ A i)) (l j) lo hi 1.3 (X w)
      (fun k => X (w+eu k))) *
    if o then regularity a j X (motion R (l j) p (z i,C i,V i)) *
      detect a j (l j) p (z i,C i,V i) (C i ∪ A i) else 1
  refine (measurable_const (a := (0:ℝ))).max
    ((completion_listed a j p o u c v d).tsum (f := F) ?_)
  intro X m
  have q (k) := (measurable_pi_apply k).comp m
  have s := lift_listed (c.union d) p
  unfold F
  refine Measurable.mul (Measurable.mul (Finset.measurable_fun_prod _ fun w _ =>
    (cap_meas _).comp ((q w).sub u).norm) (Finset.measurable_fun_prod _ fun w _ =>
      star_meas s (q w) (Measurable.of_eval fun i => q (w+eu i)) _ _ _ _)) ?_
  split
  · exact (regularity_meas a j m (motion_meas R _ p u C v)).mul
      (detect_meas a j _ p u C v (c.union d))
  exact measurable_const

lemma keep_meas (k : ℕ) (c : Many C) : Many fun a => keepBits k (C a) := by
  unfold keepBits
  apply c.map
  intro δ _ _ _ y m
  exact m.fst.prodMk ((measurable_of_countable (fun w : Bits => w.filter (· ≤ k))).comp m.snd)

lemma prelim_meas (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period)
    (u : Measurable z) (c : Many C) :
    Measurable fun i => prelim a l j p (z i) (C i) := by
  have h := keep_meas (a.topBit j) c
  unfold prelim Concrete.total
  apply h.powersum
  intro δ _ g mg B mb
  have y := (h.comp mg).diff mb
  exact (labels_listed (run a 0) j y).tsum
    (f := fun i w => weight a l j p (z (g i),keepBits (a.topBit j) (C (g i)) \ B i,w) (B i) true)
    fun w m => selection_meas _ _ _ _ _ (u.comp mg) y m mb

lemma old_meas (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period)
    (u : Measurable z) (c : Many C) (v : Measurable V) (d : Many A) :
    Measurable fun i => old a l j p (z i,C i,V i) (A i) :=
  (selection_meas a l j p true u c v d).div
    ((measurable_const (a := (1:ℝ))).add (prelim_meas a l j p u (c.union d)))

end Orient.Evo.Dyn
