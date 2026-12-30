import Orient.Evo.Dyn.Integrable

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ} {f g : Test} {b : ℝ≥0∞}

def Below (r : Run) (j : ℕ) (p : Period) (f g : Test) :=
  ∀ X, r.sectorOK j p X → ∀ c, f X c ≤ g X c

lemma Below.attempt (h : Below r j p f g) (s : Schedule r (j+1) p) :
    Below r j p (attempt r p j f) (attempt r p j g) := by
  intro X hx c
  unfold Concrete.attempt
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun z => add_le_add
    (mul_le_mul_of_nonneg_left (h _ hx _) bot_le)
    (Finset.sum_le_sum fun A _ => ENNReal.tsum_le_tsum fun v => ?_)) bot_le
  dsimp only
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply integrate_mono
  intro D hd
  let ν : Channel := (z,X \ A,v)
  by_cases d : r.refill j p ν D = 0
  · simp [show r.refill j p (z,X \ A,v) D = 0 from d]
  by_cases w : separated p r.a.η ((X \ A) ∪ D) ∧ Disjoint (X \ A) D
  · refine mul_le_mul_of_nonneg_left (h _ ⟨w.1,?_⟩ _) bot_le
    intro x m
    rcases Finset.mem_union.mp m with y|y
    · exact hx.2 _ (Finset.mem_sdiff.mp y).1
    exact ⟨s.refill _ (Nat.lt_succ_self _) _ _ d x y,fun i hi => Nat.le_of_lt_succ (hd x y i hi)⟩
  simp [Run.gamma,w]

def nextFn (r : Run) (j : ℕ) (p : Period) (f : Fn) : Fn :=
  fun X => attempt r p j (liftTest f) X 0

lemma Borel.test {f : Fn} (h : Borel f) : MeasTest fun _ => liftTest f :=
  fun _ _ _ _ _ _ m _ => h _ m

lemma test_zero {f : Config → Test} (m : MeasTest f) (S : Config) :
    Borel fun X => f S X 0 := fun _ _ _ h => m _ measurable_const h measurable_const

namespace Stage
variable (h : Stage r j p)
include h

lemma below_const (d : Below r j p f (fun _ _ => b)) (fin : b ≠ ⊤) :
    Below r j p (attempt r p j f) (fun _ _ => b) := by
  intro X hx c
  refine (d.attempt h.s X hx c).trans_eq ?_
  have q := h.s.step j (Nat.lt_succ_self _) 1 (fun _ _ _ => rfl) X hx c
  have a := congrFun (congrFun (attempt_scale fin r j p 1) X) c
  simpa only [Pi.one_apply,mul_one,q] using a

lemma next_bound {f : Fn} (bf : Bounded r j p f b) (fin : b ≠ ⊤) :
    Bounded r j p (nextFn r j p f) b :=
  fun _ ok => h.below_const (f := liftTest f) (fun _ e _ => bf _ e) fin _ ok 0

lemma next_nice {f : Fn} (m : Nice r j p f) : Nice r j p (nextFn r j p f) := by
  obtain ⟨b,fin,bf⟩ := m.bound
  exact ⟨test_zero (h.kernel.attempt_meas m.meas.test) (points ∅),b,fin,h.next_bound bf fin⟩

lemma prep_bound {f : Fn} (bf : Bounded r (j+1) p f b) :
    Below r j p (testing r j p f) (fun _ _ => b) := by
  intro X hx c
  refine le_trans ?_ (install_const h.s.η (h.s.gates _ le_rfl) (h.s.minL _ le_rfl)
    (next_before h.s.hb hx) (f := fun _ _ => b) (c := c) (a := b) (fun _ _ _ => rfl)).le
  let I := fresh r (j+1)
  have ok (σ : X → I → Bool) : r.sectorOK (j+1) p (added X I σ) := by
    refine ⟨?_,?_⟩
    · intro y hy z hz ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hz
      exact hx.1 a.val a.property d.val d.property (fun e => ne (by rw [Subtype.ext e]))
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨(hx.2 _ a.property).1,fun k hk => ?_⟩
    rcases Finset.mem_union.mp hk with old|new
    · exact (next_before h.s.hb hx).1.2 _ a.property |>.2 _ old
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
    exact Nat.le_of_lt_succ (Finset.mem_Ico.mp i.property).2
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (bf _ (ok σ)) bot_le

lemma test_iter_bound {f : Fn} (bf : Bounded r (j+1) p f b) (fin : b ≠ ⊤) (n : ℕ) :
    Below r j p ((attempt r p j)^[n] (testing r j p f)) (fun _ _ => b) := by
  induction n with
  | zero => exact h.prep_bound bf
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.below_const ih fin

lemma test_iter_nice {f : Fn} (m : Nice r (j+1) p f) (n : ℕ) :
    Nice r j p (iterate r j p (testing r j p f) n) := by
  obtain ⟨b,fin,bf⟩ := m.bound
  exact ⟨test_zero (h.kernel.iter_meas (m.meas.test.install h.bits (j+1)) n) (points ∅),
    b,fin,fun X ok => h.test_iter_bound bf fin n X ok 0⟩

lemma pull_nice {f : Fn} (m : Nice r (j+1) p f) : Nice r j p (pull r j p f) := by
  obtain ⟨b,fin,bf⟩ := m.bound
  refine ⟨test_zero (h.kernel.jump_meas (m.meas.test.install h.bits (j+1))) (points ∅),
    b,fin,fun X ok => ?_⟩
  have z : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-intensity r j p) *
      intensity r j p ^ n/n.factorial) * b = b := by
    rw [ENNReal.tsum_mul_right,poisson _ (intensity_nonneg h.s),one_mul]
  exact le_trans (ENNReal.tsum_le_tsum fun n =>
    mul_le_mul_of_nonneg_left (h.test_iter_bound bf fin n X ok 0) bot_le) z.le

end Stage
end Orient.Evo.Dyn
