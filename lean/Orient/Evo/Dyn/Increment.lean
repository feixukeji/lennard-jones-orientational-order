import Orient.Evo.Dyn.Transition
import Orient.Evo.Dyn.Add

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ} {f g : Test}

def Agree (r : Run) (j : ℕ) (p : Period) (f g : Test) :=
  ∀ X, r.sectorOK j p X → ∀ c, f X c = g X c

lemma Agree.attempt (h : Agree r j p f g)
    (sup : ∀ ν D, r.refill j p ν D ≠ 0 → ∀ x ∈ D, x.1 ∈ p.domain) :
    Agree r j p (attempt r p j f) (attempt r p j g) := by
  intro X hx c
  have e (z : Plane) (A : Cloud) (v : r.labels j (X \ A)) :
      let ν : Channel := (z,X \ A,v)
      integrate (r.a.topBit j+1) (r.polygon j p ν) (fill r p j f ν (c+A.card)) =
        integrate (r.a.topBit j+1) (r.polygon j p ν) (fill r p j g ν (c+A.card)) := by
    intro ν
    have d (D : Cloud) (hd : ∀ y ∈ D, ∀ i ∈ y.2, i < r.a.topBit j+1) :
        fill r p j f ν (c+A.card) D = fill r p j g ν (c+A.card) D := by
      by_cases a : r.refill j p ν D = 0
      · simp [fill,a]
      by_cases b : separated p r.a.η (ν.2.1 ∪ D) ∧ Disjoint ν.2.1 D
      · have ok : r.sectorOK j p (ν.2.1 ∪ D) := by
          refine ⟨b.1,fun x h' => ?_⟩
          rcases Finset.mem_union.mp h' with u|u
          · exact hx.2 x (Finset.mem_sdiff.mp u).1
          exact ⟨sup _ _ a x u,fun i hi => Nat.le_of_lt_succ (hd x u i hi)⟩
        rw [fill,fill,h _ ok]
      simp [fill,Run.gamma,b]
    exact le_antisymm (integrate_mono fun _ u => (d _ u).le) (integrate_mono fun _ u => (d _ u).ge)
  change (ENNReal.ofReal p.area)⁻¹ * (∫⁻ z in p.domain, atCentre r p j f X c z) =
    (ENNReal.ofReal p.area)⁻¹ * (∫⁻ z in p.domain, atCentre r p j g X c z)
  simp only [atCentre,h X hx c,e]

lemma Agree.jump (h : Agree r j p f g) (s : Schedule r (j+1) p) :
    Agree r j p (jump r p j f) (jump r p j g) := by
  have e (n : ℕ) : Agree r j p ((Concrete.attempt r p j)^[n] f) ((Concrete.attempt r p j)^[n] g) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ih.attempt (s.refill j (Nat.lt_succ_self _))
  intro X hx c
  simp only [Concrete.jump,fun n => e n X hx c]

lemma Agree.install (h : Agree r j p f g) (_s : Schedule r j p)
    {X : Cloud} (hx : Before r j p X) (c : ℕ) :
    install r p j f X c = install r p j g X c := by
  let I := fresh r j
  have e (σ : X → I → Bool) : r.sectorOK j p (added X I σ) := by
    refine ⟨?_,?_⟩
    · intro y hy z hz ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hz
      exact hx.1.1 a.val a.property b.val b.property (fun e => ne (by rw [Subtype.ext e]))
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨(hx.1.2 _ a.property).1,fun k hk => ?_⟩
    rcases Finset.mem_union.mp hk with old|new
    · exact (hx.1.2 _ a.property).2 k old
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
    exact Nat.le_of_lt_succ (Finset.mem_Ico.mp i.property).2
  exact Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (h _ (e σ) c)

lemma Agree.back (h : Agree r j p f g) (s : Schedule r j p)
    {X : Cloud} (hx : Before r 0 p X) (c : ℕ) : back r p j f X c = back r p j g X c := by
  induction j generalizing f g with
  | zero => exact h.install s hx c
  | succ i ih =>
    rw [back_succ,back_succ]
    apply ih _ s.restrict
    apply Agree.jump _ s
    exact fun _ u => h.install s (next_before s.hb u)

def bill (r : Run) (j : ℕ) (p : Period) := install r p (j+1) tally
def extra (r : Run) (j : ℕ) (p : Period) (X : Cloud) := jump r p j (bill r j p) X 0

lemma bill_affine (s : Schedule r (j+1) p) (m : MeasBack r p (j+1) tally) :
    Agree r j p (jump r p j (bill r j p)) (tally + liftTest (extra r j p)) := by
  intro X hx c
  let u := install r p (j+1) 1
  have d : shift (bill r j p) c = bill r j p + fun X k => (c:ℝ≥0∞) * u X k := by
    funext Y k
    simp only [shift,bill,install,tally,Nat.cast_add,u,Pi.add_apply,Pi.one_apply,
      mul_one,mul_add,← Finset.sum_mul,Finset.sum_add_distrib]
    rw [add_comm,mul_comm (c:ℝ≥0∞),Finset.sum_mul]
  have e : jump r p j u X 0 = 1 :=
    jump_one s.β s.κ (s.step _ (Nat.lt_succ_self _))
      (f := u) (fun Y hy k => install_const s.η (s.gates _ le_rfl) (s.minL _ le_rfl)
        (next_before s.hb hy) (fun _ _ _ => rfl)) _ hx 0
  rw [MeasBack] at m
  change shift (jump r p j (bill r j p)) c X 0 = (c:ℝ≥0∞) + jump r p j (bill r j p) X 0
  rw [shift_jump,d,jump_add (f := bill r j p) m.1,jump_scale (ENNReal.natCast_ne_top c),
    Pi.add_apply,Pi.add_apply,e,mul_one,add_comm]

theorem expected_increment (s : Schedule r (j+1) p) (hu : r.a.Thin (r.U 0))
    (m : BackMeas r j p tally) (m' : MeasBack r p (j+1) tally) :
    expected r (j+1) p tally = expected r j p tally + expected r j p (liftTest (extra r j p)) := by
  rw [← expected_add m]
  have a := initial_law (r := r) s.η s.β hu (s.minL 0 (Nat.zero_le _))
  unfold expected
  apply lintegral_congr_ae
  filter_upwards [a.2.2.1] with z hz
  rw [back_succ]
  exact (bill_affine s m').back s.restrict (plain_before hz.2) _

end Orient.Evo.Dyn
