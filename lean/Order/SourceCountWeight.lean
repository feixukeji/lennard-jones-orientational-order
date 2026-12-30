import Order.SeamFibre
import Order.StitchGeometry

/-! The physical labels of a prescribed fibre and its change of variables. -/
noncomputable section
open LJ LJ.Local Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str.SourceCount
open Concrete

variable {r : Run} {j : ℕ} {p q : Period} {ν : Channel} {o : Bool} {D A : Cloud}
  {Y : supplySpace (r.a.R j) o false}

abbrev sample (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (o : Bool) (D : Cloud)
    (Y : supplySpace (r.a.R j) o false) :=
  outputSeam r j p q ν o false D (extendByZero (supplied (r.a.R j) o false)
    (scaledInput r.a j (r.spacing j) p ν Y))

lemma sample_read (hb : 0 < r.a.β) (i : supplied (r.a.R j) o false) :
    physical r.a j (r.spacing j) p ν (sample r j p q ν o D Y).field i = Y i :=
  scaled_read hb Y i

lemma accepted (ne : physicalWeight r j p q ν o false D Y ≠ 0) :
    trialSet r j p ν o false (sample r j p q ν o D Y) := by
  by_contra off
  apply ne
  rw [physicalWeight,seamWeight,ite_eq_right off,mul_zero]

private lemma cancel {β g h : ℝ} (b : 0 < β) (pos : 0 < g) (n : ℕ) :
    ENNReal.ofReal (β^n) * ENNReal.ofReal (exp (log g + h - n*log β)) =
      ENNReal.ofReal (g * exp h) := by
  rw [← ENNReal.ofReal_mul (by positivity),exp_sub,exp_add,exp_log pos,exp_nat_mul,exp_log b,
    mul_div_cancel₀ _ (pow_ne_zero _ b.ne')]

lemma weight_value (hb : 0 < r.a.β) (pos : 0 < r.gamma j p ν A)
    (on' : trialSet r j p ν o false (sample r j p q ν o D Y))
    (eq : (sample r j p q ν o D Y).physical = A) :
    physicalWeight r j p q ν o false D Y =
      ENNReal.ofReal (r.gamma j p ν A * exp (r.localH j p ν A)) := by
  rw [physicalWeight,seamWeight,ite_eq_left on']
  change ENNReal.ofReal (r.a.β^(supplied (r.a.R j) o false).card) *
    ENNReal.ofReal (exp (log (r.gamma j p ν (sample r j p q ν o D Y).physical) +
      r.localH j p ν (sample r j p q ν o D Y).physical -
      (supplied (r.a.R j) o false).card * log r.a.β)) = _
  rw [eq]
  exact cancel hb pos _

lemma labelled (hb : 0 < r.a.β) (q : Period) (ν : Channel)
    (x : supplySpace (r.a.R j) o false) (v : supplied (r.a.R j) o false → Lattice)
    (dom : ∀ i, x i ∈ p.domain) :
    (sample r j p q ν o ∅ (shiftedLabels p x v)).physical = zeroLabels x := by
  let e := sample r j p q ν o ∅ (shiftedLabels p x v)
  let V := supplied (r.a.R j) o false
  let Z := physical r.a j (r.spacing j) p ν e.field
  have wrap (i : V) : p.wrap (Z i) = x i := by
    have read : Z i = x i + p.shift (v i) :=
      sample_read (r := r) (p := p) (q := q) (ν := ν) (D := ∅) (Y := shiftedLabels p x v) hb i
    rw [read,p.wrap_shift (dom i)]
  change wrappedSites p Z V ∪ End.down p ∅ = _
  rw [wrapped_labels,End.down,Run.move,Finset.image_empty,Finset.union_empty]
  ext y
  simp only [zeroLabels,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,Prod.ext (wrap ⟨i,hi⟩).symm rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,i.property,Prod.ext (wrap i) rfl⟩

end Orient.Swap.Str.SourceCount
