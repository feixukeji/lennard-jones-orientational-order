import Orient.Evo.Extension

/-! Affine tests of the charge. Only the first summand needs to be measurable
when distributing an integral over an addition. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ} {f g : Test}

lemma integrate_add {k : ℕ} {A : Set Plane} {u : Cloud → ℝ≥0∞}
    (h : SectorMeas k A u) (v : Cloud → ℝ≥0∞) :
    integrate k A (u+v) = integrate k A u + integrate k A v := by
  unfold integrate
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  simp only [Pi.add_apply,Finset.sum_add_distrib,← mul_add]
  exact congrArg (_ * ·) (lintegral_add_left' (h n) (integrand k v n))

lemma attempt_add (h : MeasAttempt r p j f) (g : Test) :
    attempt r p j (f+g) = attempt r p j f + attempt r p j g := by
  have e (X c z) : atCentre r p j (f+g) X c z =
      atCentre r p j f X c z + atCentre r p j g X c z := by
    unfold atCentre
    rw [Pi.add_apply,Pi.add_apply,mul_add,add_add_add_comm,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    let ν : Channel := (z,X \ A,u)
    have eq : fill r p j (f+g) ν (c+A.card) = fill r p j f ν (c+A.card) +
        fill r p j g ν (c+A.card) := by
      funext D
      simp [fill,mul_add]
    dsimp only
    rw [eq,integrate_add (h.2 ν _),mul_add]
  funext X c
  change _ * (∫⁻ z in p.domain, atCentre r p j (f+g) X c z) = _
  simp only [e,lintegral_add_left' (h.1 X c),mul_add]
  rfl

lemma iter_add (h : ∀ n : ℕ, MeasAttempt r p j ((attempt r p j)^[n] f)) (g : Test) (n : ℕ) :
    (attempt r p j)^[n] (f+g) = (attempt r p j)^[n] f + (attempt r p j)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,attempt_add (h n)]

lemma jump_add (h : ∀ n : ℕ, MeasAttempt r p j ((attempt r p j)^[n] f)) (g : Test) :
    jump r p j (f+g) = jump r p j f + jump r p j g := by
  funext X c
  simp only [jump,iter_add h,Pi.add_apply,mul_add,ENNReal.tsum_add]

lemma install_add (r : Run) (p : Period) (j : ℕ) (f g : Test) :
    install r p j (f+g) = install r p j f + install r p j g := by
  funext X c
  simp only [install,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma back_add (h : MeasBack r p j f) (g : Test) :
    back r p j (f+g) = back r p j f + back r p j g := by
  induction j generalizing f g with
  | zero => exact install_add _ _ _ _ _
  | succ j ih =>
    rw [MeasBack] at h
    simp only [back_succ,install_add,jump_add h.1,ih h.2]

def BackMeas (r : Run) (j : ℕ) (p : Period) (f : Test) :=
  MeasBack r p j f ∧ AEMeasurable (fun z : Config × Config =>
    back r p j f (plain z.2 p) (initialCost p z)) (initial r p)

lemma expected_add (h : BackMeas r j p f) (g : Test) :
    expected r j p (f+g) = expected r j p f + expected r j p g := by
  simp only [expected,back_add h.1,Pi.add_apply]
  exact lintegral_add_left' h.2 _

def shift (f : Test) (k : ℕ) : Test := fun X c => f X (k+c)

lemma shift_attempt (r : Run) (j : ℕ) (p : Period) (f : Test) (k : ℕ) :
    shift (attempt r p j f) k = attempt r p j (shift f k) := by
  funext X c
  simp only [attempt,shift,add_assoc]

lemma shift_jump (r : Run) (j : ℕ) (p : Period) (f : Test) (k : ℕ) :
    shift (jump r p j f) k = jump r p j (shift f k) := by
  have e (n : ℕ) : shift ((attempt r p j)^[n] f) k = (attempt r p j)^[n] (shift f k) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',shift_attempt,ih]
  funext X c
  simp only [jump,← e,shift]

lemma attempt_scale {a : ℝ≥0∞} (ha : a ≠ ⊤) (r : Run) (j : ℕ) (p : Period) (f : Test) :
    attempt r p j (fun X c => a * f X c) = fun X c => a * attempt r p j f X c := by
  have eq (X c z) : atCentre r p j (fun X c => a * f X c) X c z =
      a * atCentre r p j f X c z := by
    unfold atCentre
    rw [mul_add,mul_left_comm a,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    let ν : Channel := (z,X \ A,v)
    have e : fill r p j (fun X c => a * f X c) ν (c+A.card) =
        fun D => a * fill r p j f ν (c+A.card) D := by
      funext D
      exact mul_left_comm _ _ _
    dsimp only
    rw [e,integrate_const_mul _ _ _ _ ha,mul_left_comm a]
  funext X c
  change _ * (∫⁻ z in p.domain, atCentre r p j (fun X c => a * f X c) X c z) = _
  simp only [eq,lintegral_const_mul' _ _ ha]
  exact mul_left_comm _ _ _

lemma jump_scale {a : ℝ≥0∞} (ha : a ≠ ⊤) (r : Run) (j : ℕ) (p : Period) (f : Test) :
    jump r p j (fun X c => a * f X c) = fun X c => a * jump r p j f X c := by
  have e (n : ℕ) : (attempt r p j)^[n] (fun X c => a * f X c) =
      fun X c => a * (attempt r p j)^[n] f X c := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,attempt_scale ha]
  funext X c
  simp only [jump,e,← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

end Orient.Evo.Dyn
