import Orient.Evo.Coupling

/-! Countable additivity by moving a nonnegative sum through the backward
recursion. Only the individual scalar integrands need to be measurable;
no σ-algebra on the dependent space of channel labels is involved. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

private lemma interchange {ι : Type} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞) :
    ∑ i ∈ s, ∑' n, f n i = ∑' n, ∑ i ∈ s, f n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,ih,ENNReal.tsum_add]

def integrand (k : ℕ) (f : Cloud → ℝ≥0∞) (m : ℕ) (x : Fin m → Plane) :=
  ∑ σ : Fin m → Fin k → Bool, f (Finset.univ.image fun i =>
    (x i,(Finset.univ.filter (fun b => σ i b)).image Fin.val))

def SectorMeas (k : ℕ) (D : Set Plane) (f : Cloud → ℝ≥0∞) :=
  ∀ m : ℕ, AEMeasurable (integrand k f m) (volume.restrict (univ.pi fun _ => D))

lemma integrate_tsum {k : ℕ} {D : Set Plane} {f : ℕ → Cloud → ℝ≥0∞}
    (h : ∀ n, SectorMeas k D (f n)) :
    integrate k D (fun X => ∑' n, f n X) = ∑' n, integrate k D (f n) := by
  have e (m) (x : Fin m → Plane) :
      integrand k (fun X => ∑' n, f n X) m x = ∑' n, integrand k (f n) m x :=
    interchange _ _
  unfold integrate
  conv_rhs => rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  rw [ENNReal.tsum_mul_left]
  change _ * (∫⁻ x in univ.pi fun _ => D, integrand k (fun X => ∑' n, f n X) m x) = _
  simp only [e]
  rw [lintegral_tsum (fun n => h n m)]
  rfl

def series (f : ℕ → Test) : Test := fun X c => ∑' n, f n X c

variable {r : Run} {j : ℕ} {p : Period}

def fill (r : Run) (p : Period) (j : ℕ) (f : Test) (ν : Channel) (n : ℕ) (D : Cloud) :=
  ENNReal.ofReal (r.refill j p ν D * r.gamma j p ν D * Real.exp (r.localH j p ν D)) *
    f (ν.2.1 ∪ D) (n+D.card)

def atCentre (r : Run) (p : Period) (j : ℕ) (f : Test) (X : Cloud) (n : ℕ) (z : Plane) :=
  ENNReal.ofReal (1/(1+r.prelim j p z X))*f X n +
  ∑ A ∈ X.powerset, ∑' g : r.labels j (X \ A),
    let ν : Channel := (z,X \ A,g)
    ENNReal.ofReal (r.old j p ν A * r.cutoff j (r.Zn j p ν)) *
      integrate (r.a.topBit j+1) (r.polygon j p ν) (fill r p j f ν (n+A.card))

def MeasAttempt (r : Run) (p : Period) (j : ℕ) (f : Test) :=
  (∀ X n, AEMeasurable (atCentre r p j f X n) (volume.restrict p.domain)) ∧
  ∀ ν n, SectorMeas (r.a.topBit j+1) (r.polygon j p ν) (fill r p j f ν n)

lemma attempt_tsum {f : ℕ → Test} (h : ∀ n, MeasAttempt r p j (f n)) :
    attempt r p j (series f) = series (fun n => attempt r p j (f n)) := by
  have e (ν n) : fill r p j (series f) ν n = fun D => ∑' k, fill r p j (f k) ν n D := by
    funext D
    simp only [fill,series,ENNReal.tsum_mul_left]
  have u (X n z) : atCentre r p j (series f) X n z = ∑' k, atCentre r p j (f k) X n z := by
    unfold atCentre
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,← interchange]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun A _ => ?_)
    conv_rhs => rw [ENNReal.tsum_comm]
    refine tsum_congr fun g => ?_
    let ν : Channel := (z,X \ A,g)
    dsimp only
    rw [e,integrate_tsum (fun k => (h k).2 ν (n+A.card)),ENNReal.tsum_mul_left]
  funext X n
  change (ENNReal.ofReal p.area)⁻¹ * (∫⁻ z in p.domain, atCentre r p j (series f) X n z) =
    ∑' k, (ENNReal.ofReal p.area)⁻¹ * ∫⁻ z in p.domain, atCentre r p j (f k) X n z
  simp only [u,lintegral_tsum (fun k => (h k).1 X n),ENNReal.tsum_mul_left]

lemma install_tsum (r : Run) (p : Period) (j : ℕ) (f : ℕ → Test) :
    install r p j (series f) = series (fun n => install r p j (f n)) := by
  funext X c
  simp only [install,series,← ENNReal.tsum_mul_left]
  exact interchange _ _

lemma jump_tsum {f : ℕ → Test}
    (h : ∀ n m : ℕ, MeasAttempt r p j ((attempt r p j)^[m] (f n))) :
    jump r p j (series f) = series (fun n => jump r p j (f n)) := by
  have e (m : ℕ) : (attempt r p j)^[m] (series f) =
      series (fun n => (attempt r p j)^[m] (f n)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Function.iterate_succ_apply',ih]
      exact attempt_tsum fun n => h n m
  funext X c
  simp only [jump,e,series,← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

def MeasBack (r : Run) (p : Period) : ℕ → Test → Prop
  | 0,_ => True
  | i+1,f =>
    let g := install r p (i+1) f
    (∀ m : ℕ, MeasAttempt r p i ((attempt r p i)^[m] g)) ∧
      MeasBack r p i (jump r p i g)

theorem back_tsum {f : ℕ → Test} (h : ∀ n, MeasBack r p j (f n)) :
    back r p j (series f) = series (fun n => back r p j (f n)) := by
  induction j generalizing f with
  | zero => exact install_tsum _ _ _ _
  | succ i ih =>
    simp only [MeasBack] at h
    simp only [back_succ,install_tsum]
    rw [jump_tsum (fun n => (h n).1)]
    exact ih fun n => (h n).2

def terminal (r : Run) (j : ℕ) (p : Period) (B : Set Output) (S : Config) : Test :=
  fun X c => B.indicator (fun _ => (1:ℝ≥0∞))
    (p.lift S,p.lift (points X),c,decide (r.bad j p X))

def event (r : Run) (j : ℕ) (p : Period) (B : Set Output) (z : Config × Config) :=
  back r p j (terminal r j p B z.1) (plain z.2 p) (p.central z.1 \ p.central z.2).ncard

def MeasEvents (r : Run) (j : ℕ) (p : Period) :=
  ∀ B, MeasurableSet B → AEMeasurable (event r j p B) (initial r p) ∧
    ∀ S, MeasBack r p j (terminal r j p B S)

theorem additive_of_measurable (h : MeasEvents r j p) : Additive r j p := by
  intro B m dis
  have e (S) : terminal r j p (⋃ n, B n) S = series fun n => terminal r j p (B n) S := by
    funext X c
    let x := (p.lift S,p.lift (points X),c,decide (r.bad j p X))
    change (⋃ n, B n).indicator (fun _ => (1:ℝ≥0∞)) x =
      ∑' n, (B n).indicator (fun _ => (1:ℝ≥0∞)) x
    by_cases hx : x ∈ ⋃ n, B n
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      rw [indicator_of_mem hx,tsum_eq_single k,indicator_of_mem hk]
      exact fun i ne => indicator_of_notMem (disjoint_left.mp (dis ne.symm) hk) _
    have z (n) : (B n).indicator (fun _ => (1:ℝ≥0∞)) x = 0 :=
      indicator_of_notMem (fun a => hx (mem_iUnion.mpr ⟨n,a⟩)) _
    simp only [indicator_of_notMem hx,z,tsum_zero]
  have u (z) : event r j p (⋃ n, B n) z = ∑' n, event r j p (B n) z := by
    unfold event
    rw [e,back_tsum (fun i => (h _ (m i)).2 z.1)]
    rfl
  change ∫⁻ z, event r j p (⋃ n, B n) z ∂initial r p = _
  simp only [u]
  exact lintegral_tsum fun n => (h _ (m n)).1

theorem realize_of_measurable (h : MeasEvents r j p) : Realized r j p :=
  realize (additive_of_measurable h)

def initialCost (p : Period) (z : Config × Config) :=
  (p.central z.1 \ p.central z.2).ncard

def expected (r : Run) (j : ℕ) (p : Period) (f : Test) :=
  ∫⁻ z, back r p j f (plain z.2 p) (initialCost p z) ∂initial r p

def tally : Test := fun _ n => n

theorem total_cost (h : MeasEvents r j p) :
    ∑' n, law r j p (tail n) = expected r j p tally := by
  have e (S) : series (fun n => terminal r j p (tail n) S) = tally := by
    funext X c
    change (∑' n, terminal r j p (tail n) S X c) = (c:ℝ≥0∞)
    rw [tsum_eq_sum (s := Finset.range c) (fun n hn => by
      have w : ¬ n < c := mt Finset.mem_range.mpr hn
      simp [terminal,tail,indicator,w])]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) (fun n hn => by
      simp [terminal,tail,indicator,Finset.mem_range.mp hn])]
    simp
  have g (z : Config × Config) :
      back r p j tally (plain z.2 p) (initialCost p z) = ∑' n, event r j p (tail n) z := by
    rw [← e z.1,back_tsum (fun n => (h _ (tail_meas n)).2 z.1)]
    rfl
  simp only [expected,g]
  exact (lintegral_tsum fun n => (h _ (tail_meas n)).1).symm

end Orient.Evo
