import Order.InteriorJets
import Order.NormalizerBounds

/-! Fixed-period bounds for the coefficient of the positive linear equation.
The time dependence is a scalar exponential of a difference of exit rates. -/
noncomputable section
open LJ Set Filter Topology Real
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {X C D A : Cloud} {t s : ℝ} {g h : Fun} {K M : ℝ}

lemma raw_nn (v : a.Valid) (c : a.Cold) (U : Correction) (j : ℕ) (p : Period)
    (z : Plane) (t : ℝ) (C D : Cloud) (f : Patch) (A : Cloud) (u : Map) :
    0 ≤ raw (run a U) j p z t C D f A u := by
  let r := run a U
  have kp : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos kp c.1).le
    (old_nonneg a r.spacing j p _ A)) (le_max_left _ _)) (gamma_range ..).1) (exp_pos _).le

lemma raw_envelope (v : a.Valid) (c : a.Cold) (hi : (run a U).Input j)
    (hr : 0 < a.R j) (p : Period) :
    let r := run a U
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : Plane), z ∈ p.domain → ∀ t ∈ Icc (0:ℝ) 1,
      ∀ C D, r.sectorOK j p C → ∀ f A, |raw r j p z t C D f A id| ≤ B := by
  intro r
  obtain ⟨N,count⟩ := count_domain v.2.2.1 p
  obtain ⟨H,hn,gamma⟩ := CrossDecay.gamma_cross v c U j p N
  obtain ⟨B,bn,refill⟩ := CrossDecay.refill_local v hi hr p N
  let L := (N:ℝ) ^ (extend (patch (a.R j) true)).card
  let E := exp (Evo.Dyn.intensity r j p)
  have kp : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have kb := mul_pos kp c.1
  have l : 0 ≤ L := by unfold L; positivity
  have ep : 0 < E := exp_pos _
  refine ⟨a.κ*a.β*L*B*E*H,by positivity,fun z hz t ht C D hc f A => ?_⟩
  by_cases on : raw r j p z t C D f A id ≠ 0
  case neg => rw [not_ne_iff.mp on,abs_zero]; positivity
  let ν := moved r j p z C f id
  let d := Run.move p id D
  obtain ⟨_,old,fill⟩ := raw_on hc hz on
  have na := (supp_count (old_completion (a := a) (l := r.spacing) (j := j)
    (p := p) (ν := ν) (A := A) old) count).2
  have nd := (supp_count (completion (a := a) (l := r.spacing) (j := j)
    (p := p) (ν := ν) (A := d) (o := false) fill) count).2
  let T := -(t*(r.exitRate j p (ν.2.1 ∪ A)-r.exitRate j p (ν.2.1 ∪ d)))
  have gt : exp T ≤ E := CrossDecay.tilt v c U j p ht _ _
  have gm := (gamma ν A na).trans (mul_le_of_le_one_right hn (cross_range ..).2)
  have gn : 0 ≤ r.gamma j p ν A := (gamma_range ..).1
  have lm : r.old j p ν A ≤ L := CrossDecay.old_bound r.spacing na
  rw [abs_of_nonneg (raw_nn v c ..)]
  change a.κ*a.β*r.old j p ν A*r.refill j p ν d*r.gamma j p ν A*
    exp (r.localH j p ν d + T) ≤ _
  rw [exp_add]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left lm kb.le) (refill ν d nd)
      (mul_nonneg fill.le (exp_pos _).le) (mul_nonneg kb.le l)) gt (exp_pos _).le
        (mul_nonneg (mul_nonneg kb.le l) bn)) gm gn (by positivity))

private lemma exp_error {x : ℝ} : |exp x - 1| ≤ |x| * exp |x| := by
  have h := one_le_exp (abs_nonneg x)
  have l := Real.add_one_le_exp x
  have m := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at m
  apply abs_le.mpr
  constructor
  · linarith [le_mul_of_one_le_right (abs_nonneg x) h,neg_le_abs x]
  linarith [mul_le_mul (le_abs_self x) (exp_le_exp.mpr (le_abs_self x)) (exp_pos x).le
    (abs_nonneg x)]

theorem exponential_change (nn : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (X : Cloud) (g : Fun), Bound X 8 g K →
      ∀ c : ℝ, |c| ≤ 1 → Bound X 8 (fun u => exp (c*g u)-1) (L*|c|) := by
  obtain ⟨d,large⟩ := exp_jets 1
  obtain ⟨R,jet,hR,hr⟩ := (large.and ((eventually_ge_atTop (2^8*K)).and
    (eventually_ge_atTop (1:ℝ)))).exists
  let B := R^d*exp K
  have bp : 0 ≤ B := by unfold B; positivity
  refine ⟨K*exp K+2^7*(B*(2^8*K)),by positivity,fun X g b c hc => ?_⟩
  let f : Fun := fun u => c*g u
  have cost : |f id| ≤ K := by
    rw [show f id = c*g id from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans b.value
  have val : |exp (c*g id)-1| ≤ K*exp K*|c| := by
    refine (exp_error (x := f id)).trans ?_
    rw [mul_right_comm K, mul_comm K, show f id = c*g id from rfl,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left b.value (abs_nonneg c))
      (exp_le_exp.mpr (by simpa only [f,abs_mul] using cost)) (exp_pos _).le (by positivity)
  have a : Bound X 8 f (2^8*(|c| * K)) := (fixed_bound X c 8).mul b
  have ex : Bound X 8 (exp ∘ f) B := by
    refine (jet X f (a.weaken ?_)).weaken
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_abs_self _).trans cost)) (by positivity))
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left nn hc) (by positivity)).trans hR
  have ex' := ex.down
  rw [Bound] at a ⊢
  rw [add_mul]
  refine ⟨val.trans (le_add_of_nonneg_right (by positivity)),fun i hi =>
    (a.2.1 i hi).mono fun _ d => d.exp.sub_const 1,fun i hi => ?_⟩
  refine ((ex'.mul (a.2.2 i hi)).weaken
    ((le_of_eq (by ring)).trans (le_add_of_nonneg_left (by positivity)))).congr ?_
  filter_upwards [a.2.1 i hi] with u hu
  have e := (hu.hasDerivAt.exp.sub_const 1).deriv
  rw [at_zero] at e
  exact e.symm

def rateChange (r : Run) (j : ℕ) (p : Period) (C D A : Cloud) : Fun :=
  fun u => r.exitRate j p (Run.move p u C ∪ A) -
    r.exitRate j p (Run.move p u C ∪ Run.move p u D)

lemma raw_change (r : Run) (j : ℕ) (p : Period) (z : Plane) (C D : Cloud)
    (f : Patch) (A : Cloud) (t s : ℝ) (u : Map) :
    raw r j p z t C D f A u =
      raw r j p z s C D f A u * exp ((s-t)*rateChange r j p C D A u) := by
  rw [raw,raw,rateChange,mul_assoc _ (exp _) (exp _),← exp_add]
  congr 2
  ring

set_option maxHeartbeats 800000 in
lemma active_change (hr : 0 < a.R j) (hx : (run a U).sectorOK j p (C ∪ D))
    (dis : Disjoint C D) (hz : z ∈ p.domain) (rates : exitJets a U j d p z)
    (f : Patch) (on : raw (run a U) j p z t C D f A id ≠ 0) :
    Bound (C ∪ D) 8 (rateChange (run a U) j p C D A) ((a.R j:ℝ)^d) := by
  let r := run a U
  have hc := sector_sub hx (C := C) Finset.subset_union_left
  have hd := sector_sub hx (C := D) Finset.subset_union_right
  obtain ⟨_,old,fill⟩ := raw_on hc hz on
  let ν := moved r j p z C f id
  have e : ν.2.1 = C := move_id (fun x hx => (hc.2 _ hx).1)
  rw [move_id (fun x hx => (hd.2 _ hx).1)] at fill
  obtain ⟨_,good⟩ := old_completion (l := r.spacing) (a := a) (j := j)
    (p := p) (ν := ν) (A := A) old
  have pos : 0 < weight a r.spacing j p ν A true := by
    by_contra! h
    exact old.not_ge (div_nonpos_of_nonpos_of_nonneg h
      (add_nonneg zero_le_one (prelim_nonneg ..)))
  have near : ∀ x ∈ A ∪ D, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j := by
    intro x h
    rcases Finset.mem_union.mp h with h|h
    · exact selected_radius (a := a) (j := j) (l := r.spacing) (o := true)
        (ν := ν) (A := A) (p := p) (x := x) hr pos (Finset.mem_union_left _ h)
    exact selected_radius (a := a) (j := j) (l := r.spacing) (o := false)
      (ν := ν) (A := D) (p := p) (x := x) hr fill (Finset.mem_union_left _ h)
  have dom : ∀ x ∈ C ∪ A ∪ D, x.1 ∈ p.domain := by
    intro x h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact (hc.2 _ h).1
      exact (good.2.2.2.1 _ h).1
    exact (hd.2 _ h).1
  exact (rates C A D dom (e ▸ good.1) hx.1 (e ▸ good.2.1) dis near (C ∪ D) true).2

end Orient.Swap.Jet
