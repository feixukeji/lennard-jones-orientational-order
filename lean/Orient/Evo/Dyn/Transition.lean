import Orient.Evo.Dyn.Normalize

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

def intensity (r : Run) (j : ℕ) (p : Period) := r.a.κ*r.a.β*p.area/(r.a.R j:ℝ)^2

lemma intensity_nonneg (s : Schedule r (j+1) p) : 0 ≤ intensity r j p := by
  have := s.κ
  have := s.β
  have := p.area_pos
  unfold intensity
  positivity

def iterate (r : Run) (j : ℕ) (p : Period) (f : Test) (n : ℕ) (X : Cloud) :=
  (attempt r p j)^[n] f X 0

def orbit (r : Run) (j : ℕ) (p : Period) (f : Test) (n : ℕ) (t : ℝ) :=
  (instant r j p (iterate r j p f n) t).toReal

def Observable (r : Run) (j : ℕ) (p : Period) (f : Test) :=
  (∀ n, SectorMeas (r.a.topBit j+1) p.domain
    (fun X => ENNReal.ofReal (r.W j p X) * iterate r j p f n X)) ∧
  ∀ n, ∀ t ∈ Icc (0:ℝ) 1, instant r j p (iterate r j p f n) t ≠ ⊤

lemma eval_jump (s : Schedule r (j+1) p) (pr : r.Propagated j)
    {f : Test} (m : Observable r j p f) :
    eval r j p (fun X => jump r p j f X 0) =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-intensity r j p) * intensity r j p ^ n/n.factorial) *
        ENNReal.ofReal (orbit r j p f n 0) := by
  let K := intensity r j p
  let a := fun n : ℕ => ENNReal.ofReal (Real.exp (-K)*K^n/n.factorial)
  let g := fun n X => ENNReal.ofReal (r.W j p X) * iterate r j p f n X
  have d (X : Cloud) : ENNReal.ofReal (r.W j p X) * jump r p j f X 0 =
      ∑' n : ℕ, a n * g n X := by
    unfold jump
    dsimp only
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => mul_left_comm _ _ _
  have ma (n : ℕ) : SectorMeas (r.a.topBit j+1) p.domain (fun X => a n * g n X) := by
    intro l
    have e : integrand (r.a.topBit j+1) (fun X => a n * g n X) l =
        fun x => a n * integrand (r.a.topBit j+1) (g n) l x := by
      funext x
      simp only [integrand,Finset.mul_sum]
    rw [e]
    exact (m.1 n l).const_mul _
  unfold eval
  simp only [d]
  rw [integrate_tsum ma]
  refine tsum_congr fun n => ?_
  rw [integrate_const_mul _ _ _ _ (show a n ≠ ⊤ from ENNReal.ofReal_ne_top),
    orbit,ENNReal.ofReal_toReal (m.2 _ _ (left_mem_Icc.mpr zero_le_one)),instant_zero s.η pr]
  rfl

def testing (r : Run) (j : ℕ) (p : Period) (f : Cloud → ℝ≥0∞) :=
  install r p (j+1) (liftTest f)

def pull (r : Run) (j : ℕ) (p : Period) (f : Cloud → ℝ≥0∞) (X : Cloud) :=
  jump r p j (testing r j p f) X 0

lemma lift_pull (f : Cloud → ℝ≥0∞) :
    liftTest (pull r j p f) = jump r p j (testing r j p f) := by
  have d (n : ℕ) : ∀ X c, (attempt r p j)^[n] (testing r j p f) X 0 =
      (attempt r p j)^[n] (testing r j p f) X c := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro X c
      simp only [Function.iterate_succ_apply',attempt]
      simp only [← ih]
  funext X c
  simp only [liftTest,pull,jump,← d]

lemma expected_succ (f : Cloud → ℝ≥0∞) :
    expected r (j+1) p (liftTest f) = expected r j p (liftTest (pull r j p f)) := by
  rw [lift_pull]
  simp only [expected,back_succ,testing]

def WeakTest (r : Run) (j : ℕ) (p : Period) (f : Cloud → ℝ≥0∞) :=
  let H := testing r j p f
  Observable r j p H ∧
  (∃ B : ℝ, ∀ n, ∀ t ∈ Icc (0:ℝ) 1, orbit r j p H n t ≤ B) ∧
  Forward (intensity r j p) (orbit r j p H) 0

theorem transition (s : Schedule r (j+1) p) (pr : r.Propagated j)
    (tr : Trim r j p) {f : Cloud → ℝ≥0∞} (w : WeakTest r j p f) :
    eval r j p (pull r j p f) = eval r (j+1) p f := by
  obtain ⟨m,⟨B,b⟩,h⟩ := w
  rw [show pull r j p f = fun X => jump r p j (testing r j p f) X 0 from rfl,
    eval_jump s pr m,forward_poisson (intensity_nonneg s) h
      (B := B) (fun n t ht => ⟨ENNReal.toReal_nonneg,b n t ht⟩),orbit,
    ENNReal.ofReal_toReal (m.2 _ _ (right_mem_Icc.mpr zero_le_one))]
  exact install_density s tr pr f

def Trace (r : Run) (p : Period) : ℕ → (Cloud → ℝ≥0∞) → Prop
  | 0,f => ∀ n : ℕ, Measurable fun x : Fin n → Plane => install r p 0 (liftTest f) (bare x) 0
  | i+1,f => WeakTest r i p f ∧ Trace r p i (pull r i p f)

theorem trace_eval (s : Schedule r j p) (hu : r.a.Thin (r.U 0))
    (step : ∀ i < j, r.Propagated i ∧ Trim r i p)
    {f : Cloud → ℝ≥0∞} (h : Trace r p j f) :
    expected r j p (liftTest f) = (gasMass r p)⁻¹ * eval r j p f := by
  induction j generalizing f with
  | zero => exact initial_evaluation s hu h
  | succ i ih =>
    rw [Trace] at h
    obtain ⟨pr,tr⟩ := step i (Nat.lt_succ_self _)
    rw [expected_succ,ih s.restrict (fun k hk => step k (Nat.lt_succ_of_lt hk)) h.2,
      transition s pr tr h.1]

end Orient.Evo.Dyn
