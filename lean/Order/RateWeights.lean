import Order.RateCompletion

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Swap.End
open Concrete

def readTerm (a : Params) (l : ℕ → ℝ) (i : ℕ) (p : Period) (w : Plane)
    (C A : Cloud) (f : Patch) :=
  (completions a i p (channelAt a i p w C f) (down p A) true).indicator
    (centreTerm a l i p (down p C) (down p A) (repLabel a i p f) (p.fold w) (p.fold w))

lemma old_as_sum (a : Params) (l : ℕ → ℝ) (i : ℕ) (p : Period) (w : Plane)
    (C A : Cloud) (f : Patch) :
    weight a l i p (channelAt a i p w C f) (down p A) true =
      max 0 (∑' F, readTerm a l i p w C A f F) := by
  unfold readTerm
  rw [← _root_.tsum_subtype]
  rfl

variable {a : Params} {i : ℕ} {L : ℝ} {z w : Plane} {C A : Cloud} {P f : Patch}
  {p q : Period} {l : ℕ → ℝ}

lemma read_slide (h : RateCloud L z (C ∪ A) p) (k : RateCloud L z (C ∪ A) q)
    (hw : ‖w-z‖ ≤ 10*L) (ts : TestScale a) (hr : Rec.LargeR a)
    (mp : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (hl : l i ∈ Set.Ioc (0:ℝ) (K₀ a)) (d : reach a i ≤ L) (lab : f ∈ labels a i C)
    (sep : separated none a.η (C ∪ A)) (dis : Disjoint C A)
    (nz : readTerm a l i p w C A f P ≠ 0) :
    readTerm a l i q w C A f (slide a i (centreShift p q w) P) =
      readTerm a l i p w C A f P := by
  have m : P ∈ completions a i p (channelAt a i p w C f) (down p A) true :=
    by_contra fun e => nz (Set.indicator_of_notMem e _)
  have n := slide_completion h k hw (by have := Rec.radius_large hr i; omega) lab sep dis m
  rw [readTerm,Set.indicator_of_mem m] at nz
  rw [readTerm,readTerm,Set.indicator_of_mem m,Set.indicator_of_mem n]
  exact rate_term h k hw ts hr mp hl d
    (match_band (h.sub subset_union_left) (k.sub subset_union_left) hw lab)
    (fun _ hv => ite_eq_left hv) nz

theorem rate_weight (h : RateCloud L z (C ∪ A) p) (k : RateCloud L z (C ∪ A) q)
    (hw : ‖w-z‖ ≤ 10*L) (ts : TestScale a) (hr : Rec.LargeR a)
    (mp : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (hl : l i ∈ Set.Ioc (0:ℝ) (K₀ a)) (d : reach a i ≤ L) (lab : f ∈ labels a i C)
    (sep : separated none a.η (C ∪ A)) (dis : Disjoint C A) :
    weight a l i p (channelAt a i p w C f) (down p A) true =
      weight a l i q (channelAt a i q w C f) (down q A) true := by
  rw [old_as_sum,old_as_sum,← (slideEquiv a i (centreShift p q w)).tsum_eq
    (readTerm a l i q w C A f)]
  refine congrArg (max 0) (tsum_congr fun F => ?_)
  change readTerm a l i p w C A f F = readTerm a l i q w C A f (slide a i (centreShift p q w) F)
  by_cases pos : readTerm a l i p w C A f F = 0
  · by_cases pos' : readTerm a l i q w C A f (slide a i (centreShift p q w) F) = 0
    · exact pos.trans pos'.symm
    have e := read_slide k h hw ts hr mp hl d lab sep dis pos'
    rwa [revert_shift p q,slide_restore] at e
  exact (read_slide h k hw ts hr mp hl d lab sep dis pos).symm

end Orient.Swap.End
