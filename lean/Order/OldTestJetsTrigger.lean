import Order.OldTestJetsOrbit
import Order.OldTestJetsScale

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

def particle (p : Period) (M : Cloud) (u : Map) (x : Plane × Bits) :=
  (p.wrap (mobile M u x.1),x.2)

private lemma trigger_wrap (a : Params) (j : ℕ) (p : Period) (Y : Cloud)
    (l : ℝ) (x : Plane) (σ : Bits) :
    trigger a l j (support p Y) (p.wrap x,σ) = trigger a l j (support p Y) (x,σ) := by
  have eq : End.view (support p Y) (p.wrap x) = End.view (support p Y) x := by
    ext t
    change t+p.wrap x ∈ support p Y ↔ t+x ∈ support p Y
    obtain ⟨i,hi⟩ := wrap_lift p x
    rw [show t+x = t+p.wrap x+p.shift i by rw [add_assoc,← hi]]
    refine ⟨fun m => support_shift m i,fun m => ?_⟩
    simpa only [p.shift_neg,← sub_eq_add_neg,add_sub_cancel_right] using support_shift m (-i)
  rw [← End.trigger_shift _ (p.wrap x) (p.wrap x),← End.trigger_shift _ x x,
    sub_self,sub_self,eq]

def TriggerRule (a : Params) (j : ℕ) (l : ℝ) (p : Period) (Y M : Cloud) (d : ℕ) :=
  ∀ x ∈ Y, ∀ X, TwoCuts X (a.R j) d (fun u =>
    trigger a l j (support p (Run.move p (mobile M u) Y)) (particle p M u x))

theorem trigger_jets (w : Window) : ∃ d : ℕ, ∀ᶠ a in table w, ∀ j l,
    Scale a j l → ∀ p : Period, a.radius j ≤ p.L → ∀ Y, separated p a.η Y →
    (∀ y ∈ Y, y.1 ∈ p.domain) → ∀ M, TriggerRule a j l p Y M d := by
  obtain ⟨d,stars⟩ := star_jets w 4
  refine ⟨d,?_⟩
  filter_upwards [stars] with a star
  intro j l s p hp Y sep dom M x hx X
  let T := shiftSite p M
  let S := fun u => support p (Run.move p (mobile M u) Y)
  have eq (u) : trigger a l j (S u) (particle p M u x) =
      trigger a l j (S u) (T u x.1,x.2) := by
    rw [particle,trigger_wrap]
    exact congrArg (fun b => trigger a l j (S u) (b,x.2))
      (liftMotion_apply (dom _ hx) (mobile M u)).symm
  have mem : x.1 ∈ support p Y := (support_wrap dom _).mpr
    (by rw [wrap_id (dom _ hx)]; exact Finset.mem_image_of_mem _ hx)
  have rp := zero_lt_one.trans_le s.one
  have lt : a.tol j < upper a j := sub_pos.mp (lt_of_lt_of_le (by positivity) s.gap)
  have one := fixed_cuts X s.one d (y := 1) ⟨zero_le_one,le_rfl⟩
  by_cases bits : ∃ k ∈ x.2, k ≤ a.topBit j
  · exact one.congr (.of_forall fun u => ((eq u).trans (ite_eq_left bits)).symm)
  have read (u) : trigger a l j (S u) (particle p M u x) =
      1-row (S u) (T u x.1) l (a.tol j) (upper a j) :=
    (eq u).trans (ite_eq_right bits)
  rcases moving_orbit s.valid.2.2.1 sep dom mem s.pos lt s.top M with off|⟨y,hy,on⟩
  · refine one.congr ?_
    filter_upwards [off] with u h
    exact ((read u).trans ((congrArg (1-·) h).trans (sub_zero _))).symm
  have le : (a.R j:ℝ) ≤ (a.R j:ℝ)^4 := le_self_pow₀ s.one (by decide)
  have cut := star s.num s.valid j p hp Y sep dom l (a.tol j) (upper a j) 1.31
    ((inv_anti₀ rp le).trans s.length) s.ub
    (s.ub.trans ((show K₀ a ≤ (a.R j:ℝ) by linarith only [s.ksmall,K_large a]).trans le))
    s.low s.gap (by linarith only [s.top]) (by constructor <;> norm_num) _ mem y hy M X
  exact cut.flip.congr (on.mono fun u h => (congrArg (1-·) h.symm).trans (read u).symm)

end Orient.Swap.Jet.OldTest
