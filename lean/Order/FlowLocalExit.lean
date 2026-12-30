import Order.FlowLocalWeights

/-! In an exit increment, centres outside the window cancel. At centres
inside the window both preliminary factors see the same neighbourhood. -/
noncomputable section
open LJ Set MeasureTheory
open scoped Classical
namespace Orient.Evo.FlowLocal
open Concrete Swap

variable {a : Params} {U : Correction} {j i : ℕ} {p : Period} {z w : Plane}
  {C E A D X Y : Cloud} {f : Patch}

private lemma same_intensity (q : Data a U j p) (ij : i ≤ j)
    (x : CloudOK a p X) (y : CloudOK a p Y) (ag : Swap.Agree p w (reach a i) X Y) :
    Swap.intensity a U i p X w = Swap.intensity a U i p Y w := by
  have e := prelim_local q.size.τ (q.one i) (spacing_range q.valid q.spaced ij)
    ag x.sep y.sep x.dom y.dom
  simp only [Swap.intensity,e]

private lemma inside_window (h : Pair a j p z C E) (q : Data a U j p) (ij : i ≤ j)
    (hw : Close p z (35*K₀ a*a.R j) w) :
    Swap.intensity a U i p C w = Swap.intensity a U i p E w := by
  refine same_intensity q ij h.left h.right fun x hx => h.agree x ((close_triangle hw hx).mono ?_)
  have k := zero_le_one.trans (K_large a)
  unfold nearRadius
  linarith only [q.reach_le ij,mul_nonneg k (Nat.cast_nonneg (α := ℝ) (a.R j))]

private lemma outside_window (q : Data a U j p) (ij : i ≤ j)
    (hw : ¬ Close p z (35*K₀ a*a.R j) w) (na : Near a j p z A)
    (c : CloudOK a p C) (ca : CloudOK a p (C ∪ A)) :
    Swap.intensity a U i p (C ∪ A) w = Swap.intensity a U i p C w := by
  have change : LocalChange p z (2*K₀ a*a.R j) (C ∪ A) C := by
    intro x hx
    have out : x ∉ A := fun m => hx (na x m)
    simp [out]
  have k := zero_le_one.trans (K_large a)
  exact same_intensity q ij ca c (change.outside fun e => hw (e.mono (by
    linarith only [q.reach_le ij,mul_nonneg k (Nat.cast_nonneg (α := ℝ) (a.R j))])))

private lemma exit_sub (q : Data a U j p) (i : ℕ) (X Y : Cloud) :
    (run a U).exitRate i p X - (run a U).exitRate i p Y =
      (∫ w in p.domain, Swap.intensity a U i p X w - Swap.intensity a U i p Y w) /
        (a.R i:ℝ)^2 := by
  rw [integral_sub (intensity_int q.valid q.cold) (intensity_int q.valid q.cold),sub_div]
  rfl

lemma Pair.exit_add (h : Pair a j p z C E) (q : Data a U j p) (ij : i ≤ j)
    (na : Near a j p z A) (ok : CloudOK a p (C ∪ A)) :
    let r := run a U
    r.exitRate i p (C ∪ A) - r.exitRate i p C = r.exitRate i p (E ∪ A) - r.exitRate i p E := by
  intro r
  have g := h.add q na ok
  rw [exit_sub q,exit_sub q]
  refine congrArg (· / (a.R i:ℝ)^2) (setIntegral_congr_fun p.domain_measurable fun w _ => ?_)
  by_cases hw : Close p z (35*K₀ a*a.R j) w
  · rw [inside_window g q ij hw,inside_window h q ij hw]
  rw [outside_window q ij hw na h.left g.left,outside_window q ij hw na h.right g.right,
    sub_self,sub_self]

lemma Pair.exit_change (h : Pair a j p z C E) (q : Data a U j p)
    (sa : Selected a j p z C A f) (sd : Selected a j p z C D f) :
    let r := run a U
    r.exitRate j p (C ∪ A) - r.exitRate j p (C ∪ D) =
      r.exitRate j p (E ∪ A) - r.exitRate j p (E ∪ D) := by
  simpa only [sub_sub_sub_cancel_right] using
    congrArg₂ (· - ·) (h.exit_add q le_rfl sa.near sa.ok) (h.exit_add q le_rfl sd.near sd.ok)

private lemma chem_sub (r : Run) (j : ℕ) (p : Period) (dis : Disjoint C A) :
    r.chem j p (C ∪ A) - r.chem j p C = r.a.β*r.a.μ*A.card -
      ∑ i ∈ Finset.range j, (r.exitRate i p (C ∪ A) - r.exitRate i p C) := by
  rw [Run.chem,Run.chem,Finset.card_union_of_disjoint dis,Nat.cast_add,Finset.sum_sub_distrib]
  ring

lemma Pair.chem (h : Pair a j p z C E) (q : Data a U j p) (s : Selected a j p z C A f) :
    let r := run a U
    r.chem j p (C ∪ A) - r.chem j p C = r.chem j p (E ∪ A) - r.chem j p E := by
  intro r
  rw [chem_sub r j p s.dis,chem_sub r j p (h.disjoint s.near s.dis)]
  exact congrArg (r.a.β*r.a.μ*A.card - ·) (Finset.sum_congr rfl fun i hi =>
    h.exit_add q (Finset.mem_range.mp hi).le s.near s.ok)

end Orient.Evo.FlowLocal
