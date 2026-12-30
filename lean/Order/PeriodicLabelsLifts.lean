import Order.SeamFibre
import Order.StitchGeometry
import Orient.Swap.Pin

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical ENNReal
namespace Orient.Swap.Str.PeriodicLabels
open Concrete

abbrev Pair (R : ℕ) := supplySpace R true true × (supplied R true true → Lattice)

def fieldOf (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (b : Pair (r.a.R j)) : Patch :=
  extendByZero (supplied (r.a.R j) true true)
    (scaledInput r.a j (r.spacing j) p ν (shiftedLabels q b.1 b.2))

def coreOf (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (A : Cloud)
    (b : Pair (r.a.R j)) :=
  up q (centre (r.a.R j) p ν) (A \ zeroLabels b.1)

def term (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (A : Cloud)
    (b : Pair (r.a.R j)) :=
  if Function.Injective b.1 ∧ zeroLabels b.1 ⊆ A then
    physicalWeight r j p q ν true true (coreOf r j p q ν A b) (shiftedLabels q b.1 b.2)
  else 0

-- Drop only the core window cutoff; retain the entire sum over lattice shifts.
lemma fibre_le (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (A : Cloud) :
    fibreMass r j p q ν true true A ≤ ∑' b, term r j p q ν A b := by
  rw [ENNReal.tsum_prod' (f := term r j p q ν A)]
  simp only [fibreMass,term,↓reduceIte]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases h : Function.Injective x ∧ zeroLabels x ⊆ A
  · simp only [ite_eq_left h,liftedDensity,coreOf]
    split
    · rfl
    exact bot_le
  rw [ite_eq_right h]
  exact bot_le

variable {r : Run} {j : ℕ} {p q : Period} {ν : Channel} {A : Cloud}

private lemma in_domain {R : ℕ} (dom : ∀ z ∈ A, z.1 ∈ q.domain)
    {b : Pair R} (sub : zeroLabels b.1 ⊆ A) (i : supplied R true true) :
    b.1 i ∈ q.domain :=
  dom (b.1 i,∅) (sub (mem_image_of_mem _ (mem_univ i)))

private lemma read (hb : 0 < r.a.β) (b : Pair (r.a.R j)) (i : supplied (r.a.R j) true true) :
    physical r.a j (r.spacing j) p ν (fieldOf r j p q ν b) i = b.1 i + q.shift (b.2 i) :=
  scaled_read hb (shiftedLabels q b.1 b.2) i

lemma field_inj (hb : 0 < r.a.β) (dom : ∀ z ∈ A, z.1 ∈ q.domain)
    {b d : Pair (r.a.R j)} (sb : zeroLabels b.1 ⊆ A) (sd : zeroLabels d.1 ⊆ A)
    (eq : fieldOf r j p q ν b = fieldOf r j p q ν d) : b = d := by
  have eqs (i : supplied (r.a.R j) true true) : b.1 i = d.1 i ∧ b.2 i = d.2 i := by
    apply q.unique (in_domain dom sb i) (in_domain dom sd i)
    rw [← read (p := p) (ν := ν) hb b i,eq,read]
    exact hb
  exact Prod.ext (funext fun i => (eqs i).1) (funext fun i => (eqs i).2)

private lemma reconstruct (hb : 0 < r.a.β) (dom : ∀ z ∈ A, z.1 ∈ q.domain)
    {b : Pair (r.a.R j)} (sub : zeroLabels b.1 ⊆ A) :
    (outputSeam r j p q ν true true (coreOf r j p q ν A b) (fieldOf r j p q ν b)).physical = A := by
  let Y := physical r.a j (r.spacing j) p ν (fieldOf r j p q ν b)
  have wrap (i : supplied (r.a.R j) true true) : q.wrap (Y i) = b.1 i := by
    unfold Y
    rw [read hb,q.wrap_shift (in_domain dom sub i)]
  have labels : wrappedSites q Y (supplied (r.a.R j) true true) = zeroLabels b.1 := by
    rw [wrapped_labels]
    ext z
    simp only [zeroLabels,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,Prod.ext (wrap ⟨i,hi⟩).symm rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨i,i.property,Prod.ext (wrap i) rfl⟩
  change wrappedSites q Y (supplied (r.a.R j) true true) ∪ End.down q (coreOf r j p q ν A b) = A
  have rest : End.down q (coreOf r j p q ν A b) = A \ zeroLabels b.1 :=
    Swap.down_up (z := centre (r.a.R j) p ν) (fun z hz => dom z (mem_sdiff.mp hz).1)
  rw [labels,rest,union_sdiff_of_subset sub]

private lemma cancel_jacobian {β W : ℝ} (hb : 0 < β) (hw : 0 < W) (n : ℕ) (P : ℝ) :
    ENNReal.ofReal (β^n) * ENNReal.ofReal (exp (log W - P - n*log β)) =
      ENNReal.ofReal W * ENNReal.ofReal (exp (-P)) := by
  have eq : exp (n*log β) = β^n := by rw [exp_nat_mul,exp_log hb]
  rw [← ENNReal.ofReal_mul (pow_pos hb n).le,← eq,← exp_add,add_sub_cancel,
    sub_eq_add_neg,exp_add,exp_log hw,ENNReal.ofReal_mul hw.le]

structure Accepted (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (A : Cloud)
    (b : Pair (r.a.R j)) : Prop where
  sub : zeroLabels b.1 ⊆ A
  sewn : ∃ D, sewing r.a j (r.spacing j) p ν true true A (fieldOf r j p q ν b) D
  sep : separated q r.a.η A
  bad : r.bad j q A
  pos : 0 < r.W j q A
  cost : term r j p q ν A b = ENNReal.ofReal (r.W j q A) *
    ENNReal.ofReal (exp (-pinEnergy (r.a.R j) (Run.periodField (r.a.M j) (fieldOf r j p q ν b))))

lemma accepted {a : Params} {U : Correction} (c : End.Context a U j p q ν)
    (dom : ∀ z ∈ A, z.1 ∈ q.domain) {b : Pair (a.R j)}
    (nonzero : term (run a U) j p q ν A b ≠ 0) : Accepted (run a U) j p q ν A b := by
  let r := run a U
  let D := coreOf r j p q ν A b
  let u := fieldOf r j p q ν b
  let e := outputSeam r j p q ν true true D u
  have sub : Function.Injective b.1 ∧ zeroLabels b.1 ⊆ A := by
    by_contra h
    exact nonzero (ite_eq_right h)
  have val : term r j p q ν A b = ENNReal.ofReal (r.a.β^(supplied (r.a.R j) true true).card) *
      (if trialSet r j p ν true true e then ENNReal.ofReal (exp (r.logWeight j p q ν e))
       else 0) := ite_eq_left sub
  have hit : trialSet r j p ν true true e := by
    by_contra h
    exact nonzero (val.trans (by rw [ite_eq_right h,mul_zero]))
  have he : e ∈ (run a U).seams j p ν := hit
  have phys : e.physical = A := reconstruct (r := r) c.cold.1 dom sub.2
  have tor : torus r.a j (r.spacing j) p ν = q :=
    torus_eq (r := r) (p := p) (ν := ν) c.ref c.angle_eq
  have facts : r.sectorOK j q A ∧ r.bad j q A ∧ 0 < r.W j q A := by
    rw [← phys,← tor]
    exact he.2.2
  refine ⟨sub.2,⟨D,?_⟩,facts.1.1,facts.2.1,facts.2.2,?_⟩
  · rw [← phys]
    exact he.1
  refine val.trans ?_
  rw [ite_eq_left hit]
  change ENNReal.ofReal (r.a.β^(supplied (r.a.R j) true true).card) *
    ENNReal.ofReal (exp (log (r.W j q e.physical) -
      pinEnergy (r.a.R j) (Run.periodField (r.a.M j) u) -
      (supplied (r.a.R j) true true).card * log r.a.β)) = _
  rw [phys]
  exact cancel_jacobian c.cold.1 facts.2.2 _ _

end Orient.Swap.Str.PeriodicLabels
