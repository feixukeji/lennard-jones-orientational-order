import Order.PushKernel
import Order.PushMeasure

/-! Equality of the two integrands before the binomial identity.
The two factors involving a full density are products, including at
zeros of an exterior bit probability. -/
noncomputable section
open LJ Real Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

private lemma weights {b u c v g d : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hv : 0 ≤ v) (hg : 0 ≤ g) (w f : ℝ≥0∞) (l t s r y x : ℝ) :
    ENNReal.ofReal b * (w * ENNReal.ofReal g * ENNReal.ofReal (exp (y-t*s))) *
      (ENNReal.ofReal (u*c) * (ENNReal.ofReal (v*d*exp l) * f)) =
    (w * ENNReal.ofReal d * ENNReal.ofReal (exp (x-t*r)) * f) *
      ENNReal.ofReal (|b*u*c*v*g*exp (l-t*(s-r))| * exp (y-x)) := by
  have eq : exp (l-t*(s-r)) * exp (y-x) = exp (y-t*s)*exp l / exp (x-t*r) := by
    rw [← exp_add,← exp_add,← exp_sub]; congr 1; ring
  rw [abs_of_nonneg (by positivity),mul_assoc (b*u*c*v*g),eq,
    ENNReal.ofReal_mul' (exp_pos _).le,ENNReal.ofReal_mul hv,ENNReal.ofReal_mul hu,
    ENNReal.ofReal_mul (show 0 ≤ b*u*c*v*g by positivity),
    ENNReal.ofReal_mul' hg,ENNReal.ofReal_mul' hv,ENNReal.ofReal_mul' hc,
    ENNReal.ofReal_mul hb,ENNReal.ofReal_div_of_pos (exp_pos _),ENNReal.ofReal_mul (exp_pos _).le,
    div_eq_mul_inv]
  let m := ENNReal.ofReal (exp (x-t*r))
  have inv : m*m⁻¹ = 1 := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    ENNReal.ofReal_ne_top
  conv_lhs => rw [← mul_one (_ * _),← inv]
  unfold m
  ring

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {t : ℝ} {f : Fn} {z : Plane}
  {C A D X : Cloud}

def incomingTerm (r : Run) (j : ℕ) (p : Period) (z : Plane) (t : ℝ)
    (C A D : Cloud) (v : Patch) :=
  ENNReal.ofReal (|r.coeff j p z t C D v A id| *
    exp (movingPart r j p t (C ∪ A)-movingPart r j p t (C ∪ D)))

lemma jump_identity (h : Stage (run a U) j p) (prot : Swap.Protected (run a U) j p)
    (tag : ∀ x ∈ C ∪ D, x.1 ∈ p.domain ∧ ∀ i ∈ x.2, i ≤ a.topBit j)
    (bits : ∀ x ∈ A, ∀ i ∈ x.2, i < a.topBit j+1) (v : (run a U).labels j C)
    (t : ℝ) (f : Fn) (z : Plane) :
    let r := run a U
    jumpTerm r j p t f z C A D v.val =
      (current r j p t (C ∪ D) * f (C ∪ D)) * incomingTerm r j p z t C A D v.val := by
  intro r
  let ν : Channel := (z,C,v.val)
  have dn : 0 ≤ r.refill j p ν D := le_max_left _ _
  rcases dn.eq_or_lt with zero|pos
  · have ne : r.coeff j p z t C D v.val A id = 0 := by
      have c := Swap.move_id (p := p) (X := C) fun _ hx => (tag _ (Finset.mem_union_left _ hx)).1
      have d := Swap.move_id (p := p) (X := D) fun _ hx => (tag _ (Finset.mem_union_right _ hx)).1
      have e : (fun i => if i ∈ r.band j then p.wrap (id (v.val i)) else 0) = v.val := by
        funext i
        by_cases m : i ∈ r.band j
        · obtain ⟨x,hx,b⟩ := v.property.2.1 i m
          rw [ite_eq_left m,id_eq,b,Swap.wrap_id (tag x (Finset.mem_union_left _ hx)).1]
        rw [ite_eq_right m,v.property.2.2 i m]
      simp only [Run.coeff,c,d,e]
      split
      · rw [← show 0 = r.refill j p (z,C,v.val) D from zero,mul_zero,zero_mul,zero_mul]
      rfl
    simp only [jumpTerm,refillDensity,incomingTerm,ne,← show 0 = r.refill j p (z,C,v.val) D
      from zero,zero_mul,mul_zero,abs_zero,ENNReal.ofReal_zero]
  obtain ⟨_,g⟩ := Swap.completion (a := a) (l := r.spacing) (p := p) (ν := ν)
    (j := j) (A := D) (o := false) pos
  have ok : r.sectorOK j p (C ∪ D) := ⟨g.1,tag⟩
  have co := Swap.coeff_id (Swap.sector_sub ok Finset.subset_union_left)
    (Swap.sector_sub ok Finset.subset_union_right) v A z t
  dsimp only at co
  have on : 0 ≤ r.old j p ν A := old_nonneg a U j p ν A
  rcases on.eq_or_lt with zero|old
  · have nz : r.coeff j p z t C D v.val A id = 0 := by
      rw [co]
      split
      · simp only [← show 0 = r.old j p (z,C,v.val) A from zero,mul_zero,zero_mul]
      rfl
    simp only [jumpTerm,incomingTerm,nz,← show 0 = r.old j p (z,C,v.val) A from zero,
      zero_mul,mul_zero,abs_zero,ENNReal.ofReal_zero]
  obtain ⟨_,s⟩ := Swap.old_completion (a := a) (l := r.spacing) (p := p) (ν := ν)
    (j := j) (A := A) old
  have before : r.sectorOK j p (C ∪ A) := by
    refine ⟨s.1,fun x hx => ?_⟩
    rcases Finset.mem_union.mp hx with m|m
    · exact tag _ (Finset.mem_union_left _ m)
    exact ⟨(s.2.2.2.1 _ m).1,fun i b => Nat.le_of_lt_succ (bits _ m i b)⟩
  rw [ite_eq_left (show ∀ x ∈ A, x.1 ∈ r.polygon j p (z,C,v.val) from s.2.2.2.1)] at co
  have inA := factor_current (a := a) (ν := ν) (A := A) h.s.η prot old before s.2.1 s.2.2.2.1 t
  have inD := factor_current (a := a) (ν := ν) (A := D) h.s.η prot old ok g.2.1 g.2.2.2.1 t
  dsimp only [ν] at inA inD
  simp only [jumpTerm,incomingTerm,co,refillDensity]
  unfold r
  rw [inA,inD]
  exact weights (mul_pos h.s.κ h.s.β).le old.le (Swap.cutoff_pos _ _ _) pos.le
    (Swap.gamma_range (a := a) (U := U) j p ν A).1
    _ _ _ _ _ _ _ _

theorem Stage.joint_jump {r : Run} (h : Stage r j p) (ht : t ∈ unitTime) (m : Borel f) :
    JointJump (jumpDensity r j p t f) := by
  intro α _ w C A D mw c b d
  exact (labels_listed r j c).tsum (f := fun i v =>
    jumpTerm r j p t f (w i) (C i) (A i) (D i) v) fun v mv => h.jump_meas ht m mw c b d mv

end Orient.Evo.Dyn
