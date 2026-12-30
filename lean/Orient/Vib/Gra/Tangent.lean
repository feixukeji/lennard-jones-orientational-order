import Orient.Vib.Gra.Force

/-! The physical tangent is taken at the intrinsic argument of each
retained wall, so it needs no wall bound on the rotated intrinsic sample.
All deterministic force components are integrated against centred laws. -/
noncomputable section
open MeasureTheory Finset Orient.Couple
namespace Orient.Vib

variable {d : ℕ}

structure MovingWall (d : ℕ) where
  ψ : Vec 4 → ℝ
  L : Vec d →L[ℝ] Vec 4
  E : Vec d →L[ℝ] Vec 4
  b : Vec 4
  tangent : ∀ x y, ψ x + fderiv ℝ ψ x (y-x) ≤ ψ y

namespace MovingWall
variable (w : MovingWall d)

def charge (u : Vec d) := w.ψ (w.b + (w.L + w.E) u)
def value (v : Vec d) := w.ψ (w.L v) + fderiv ℝ w.ψ (w.L v) (w.b + w.E v)
def force (v z : Vec d) := fderiv ℝ w.ψ (w.L v) ((w.L+w.E) z)

lemma lower (v u : Vec d) : w.value v + w.force v (u-v) ≤ w.charge u := by
  have e : w.b + (w.L + w.E) u - w.L v = w.b + w.E v + (w.L+w.E) (u-v) := by
    simp only [add_apply,map_sub]; abel
  have a := w.tangent (w.L v) (w.b + (w.L + w.E) u)
  rw [e,map_add (fderiv ℝ w.ψ _),← add_assoc] at a
  exact a

end MovingWall

variable {K : Vec d → ℝ} {P Q : Measure (Vec d)}

/-- `smooth` includes the positive mass on the physical side, and `tilt`
is the linear functional subtracted from the intrinsic energy. Omitted
walls occur in `K` but do not occur among the `wall` indices. -/
structure Physical (d : ℕ) where
  smooth : Vec d → ℝ
  tilt : Vec d →L[ℝ] ℝ
  count : ℕ
  wall : Fin count → MovingWall d

namespace Physical
variable (a : Physical d)

def total (u : Vec d) := a.smooth u + ∑ i, (a.wall i).charge u
def defect (K : Vec d → ℝ) (v : Vec d) :=
  K v + a.tilt v - a.smooth v - ∑ i, (a.wall i).value v
def diff (K : Vec d → ℝ) (v z : Vec d) :=
  fderiv ℝ K v z + a.tilt z - fderiv ℝ a.smooth v z - ∑ i, (a.wall i).force v z

end Physical

structure Tangent (K : Vec d → ℝ) (P : Measure (Vec d)) (a : Physical d) where
  g : ForceFamily K P
  loss : Vec d → ℝ
  curvature : ∀ v z, a.smooth v + fderiv ℝ a.smooth v z + g.penalty z ≤ a.smooth (v+z)
  change : ∀ v z, a.diff K v z ≤ g.eval v z + g.penalty z/2 + loss v
  integrable : Integrable (fun v => a.defect K v + loss v) P

namespace Tangent
variable {a : Physical d} (w : Tangent K P a)

def expense := (∫ v, a.defect K v + w.loss v ∂P) + w.g.expense/2

lemma pointwise (v u : Vec d) :
    work K (v,u) + K v ≤ a.total u + (a.defect K v + w.loss v) + w.g.scatter v/2 +
      (w.g.mean-a.tilt) u - w.g.mean v := by
  have hs := w.curvature v (u-v)
  rw [add_sub_cancel] at hs
  have ht := sum_le_sum (s := univ) fun i _ => (a.wall i).lower v u
  rw [sum_add_distrib] at ht
  have hf := w.change v (u-v)
  have hy := w.g.young v (u-v)
  rw [Physical.diff,map_sub a.tilt] at hf
  rw [map_sub w.g.mean] at hy
  rw [Physical.total,Physical.defect,sub_apply]
  change fderiv ℝ K v (u-v) + K v ≤ _
  linarith only [hs,ht,hf,hy]

private lemma mean_zero {P : Measure (Vec d)} (p : Integrable (fun x => x) P)
    (h : (∫ x, x ∂P) = 0) (A : Vec d →L[ℝ] ℝ) : (∫ x, A x ∂P) = 0 := by
  rw [A.integral_comp_comm p,h,map_zero]

private lemma first {J : Measure (Vec d × Vec d)} (hj : Coupled P Q J) {f : Vec d → ℝ}
    (h : Integrable f P) : (∫ z, f z.1 ∂J) = ∫ x, f x ∂P := by
  have m := h.aestronglyMeasurable
  rw [← hj.1] at m
  rw [← integral_map measurable_fst.aemeasurable m,hj.1]

private lemma second {J : Measure (Vec d × Vec d)} (hj : Coupled P Q J) {f : Vec d → ℝ}
    (h : Integrable f Q) : (∫ z, f z.2 ∂J) = ∫ x, f x ∂Q := by
  have m := h.aestronglyMeasurable
  rw [← hj.2] at m
  rw [← integral_map measurable_snd.aemeasurable m,hj.2]

set_option maxHeartbeats 500000 in
theorem work_bound (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (p0 : (∫ x, x ∂P) = 0) [IsProbabilityMeasure Q] (q2 : MemLp id 2 Q)
    (q0 : (∫ x, x ∂Q) = 0) (i : Integrable a.total Q)
    {J : Measure (Vec d × Vec d)} (hj : Coupled P Q J) :
    (∫ z, work K z ∂J) + (∫ v, K v ∂P) ≤ (∫ u, a.total u ∂Q) + w.expense := by
  have := hp.1
  have p2 := gibbs_second hk hp
  have p : Integrable (fun x => x) P := p2.integrable (by norm_num)
  have q : Integrable (fun x => x) Q := q2.integrable (by norm_num)
  let B := w.g.mean-a.tilt
  let D := fun x => a.defect K x+w.loss x
  let V := fun x => w.g.scatter x/2
  have iD : Integrable D P := w.integrable
  have iV : Integrable V P := w.g.integrable.div_const _
  have iK := integrable_energy hk p2
  have iB : Integrable B Q := B.integrable_comp q
  have iA : Integrable w.g.mean P := w.g.mean.integrable_comp p
  have k := (fst_mp hj).integrable_comp_of_integrable iK
  have t := (snd_mp hj).integrable_comp_of_integrable i
  have g := (fst_mp hj).integrable_comp_of_integrable iD
  have v := (fst_mp hj).integrable_comp_of_integrable iV
  have y := (snd_mp hj).integrable_comp_of_integrable iB
  have x := (fst_mp hj).integrable_comp_of_integrable iA
  have j := work_integrable hk p2 q2 hj
  have s := integral_mono (j.add k) ((((t.add g).add v).add y).sub x)
    (fun z => w.pointwise z.1 z.2)
  rw [integral_add' j k,integral_sub' (((t.add g).add v).add y) x,
    integral_add' ((t.add g).add v) y,integral_add' (t.add g) v,integral_add' t g] at s
  simp only [Function.comp_def,first hj iK,second hj i,first hj iD,first hj iV,second hj iB,
    first hj iA,mean_zero q q0 B,mean_zero p p0 w.g.mean,add_zero,sub_zero] at s
  unfold expense
  change _ ≤ _ + ((∫ x, D x ∂P) + w.g.expense/2)
  unfold V at s
  rw [integral_div] at s
  linarith only [s,w.g.trace_variance bl hk hp]

end Tangent
end Orient.Vib
