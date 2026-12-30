import Order.ActionKernel

noncomputable section
open LJ Set Filter Topology Real
open scoped Classical
namespace Orient.Evo.Action
open Swap Swap.Jet Concrete

variable {r : Run} {p : Period} {j : ℕ} {C D A : Cloud} {t s K M N : ℝ} {z : Plane}
  {w : Cloud → ℝ} {u : Map}

def density (r : Run) (j : ℕ) (p : Period) (b : Bool) (t s : ℝ) (w : Cloud → ℝ)
    (C D : Cloud) (f : Patch) (x : ChangeSample r j) :=
  combine b (actionTerm r j p t w C D f x) (actionTerm r j p s w C D f x)

def leftWeight (r : Run) (j : ℕ) (p : Period) :=
  Dyn.masked r j p (fun X => exp (-r.smooth j p X))

def rightWeight (r : Run) (j : ℕ) (p : Period) (w : Cloud → ℝ) :=
  Dyn.masked r j p (fun X => exp (r.smooth j p X)*w X)

private lemma factor (h : coefficientControl r j p K) (hc : Central r j p)
    (hx : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (f : r.labels j C)
    (hz : z ∈ p.domain) (x : Sample (r.a.topBit j+1)) (ht : t ∈ Icc (0:ℝ) 1)
    (w : Cloud → ℝ) :
    let A := cloud x
    actionTerm r j p t w C D f.val (z,x) =
      r.coeff j p z t C D f.val A id * rightWeight r j p w (C ∪ A) *
        leftWeight r j p (C ∪ D) := by
  intro A
  change (if z ∈ p.domain then |r.coeff j p z t C D f.val A id| *
    exp (r.smooth j p (C ∪ A) - r.smooth j p (C ∪ D)) * w (C ∪ A) else 0) = _
  have nn : 0 ≤ r.coeff j p z t C D f.val A id := (h C D hx dis z hz f A t ht).1
  rw [ite_eq_left hz,abs_of_nonneg nn]
  by_cases off : r.coeff j p z t C D f.val A id = 0
  · rw [off,zero_mul,zero_mul,zero_mul,zero_mul]
  have ok := ActionMeasure.sector_of_coeff hc hx dis (ActionMeasure.sample_colours x) off
  rw [rightWeight,leftWeight,Dyn.masked,Dyn.masked,ite_eq_left ok,ite_eq_left hx,
    sub_eq_add_neg,exp_add]
  ring

private lemma factor_moved (h : coefficientControl r j p K) (hc : Central r j p)
    (hu : Ready p (C ∪ D) u) (hx : r.sectorOK j p (Run.move p u (C ∪ D)))
    (dis : Disjoint C D) (f : r.labels j C)
    (hz : z ∈ p.domain) (x : Sample (r.a.topBit j+1)) (ht : t ∈ Icc (0:ℝ) 1)
    (w : Cloud → ℝ) :
    let A := cloud x
    actionTerm r j p t w (Run.move p u C) (Run.move p u D) (relabel r j p f.val u) (z,x) =
      r.coeff j p z t C D f.val A u * rightWeight r j p w (Run.move p u C ∪ A) *
        leftWeight r j p (Run.move p u (C ∪ D)) := by
  intro A
  let f' : r.labels j (Run.move p u C) := ⟨_,label_ready (hu.sub Finset.subset_union_left) f⟩
  rw [coeff_rebase hu f A z t,Function.comp_apply,rebase_self,
    show Run.move p u (C ∪ D) = Run.move p u C ∪ Run.move p u D from Finset.image_union ..]
  exact factor h hc (moved_sector hx) (hu.disjoint dis) f' hz x ht w

theorem density_regular (h : coefficientControl r j p K) (kn : 1 ≤ K)
    (η : 0 < r.a.η) (hc : Central r j p) (hx : r.sectorOK j p (C ∪ D))
    (dis : Disjoint C D) (f : r.labels j C)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (b : Bool)
    (l : sectorWords r j p (leftWeight r j p) N)
    (q : sectorWords r j p (rightWeight r j p w) (N*M)) (mn : 0 ≤ M)
    (x : ChangeSample r j) :
    RegularAt (C ∪ D) 7 (fun v => density r j p b t s w (Run.move p v C) (Run.move p v D)
      (relabel r j p f.val v) x) (2^7*(2^7*(K*price b t s*(N*M))*N)) := by
  obtain ⟨z,y⟩ := x
  by_cases hz : z ∈ p.domain
  case neg =>
    have nn := (abs_nonneg _).trans (l.1 ∅)
    have cost := price_nonneg b t s
    have zero : RegularAt (C ∪ D) 7 (fun _ => 0) 0 := ⟨zero_bound ..,constant_words _ _ _⟩
    refine (zero.weaken (by positivity)).congr (.of_forall fun v => ?_)
    cases b <;> simp [density,combine,actionTerm,hz]
  have a := target_product h η hc hx dis hz f (ActionMeasure.sample_colours y) ht hs b q
  refine (source_product η l hx a rfl).congr ?_
  filter_upwards [sector_near hx η] with v hv
  dsimp only [density,combined]
  rw [factor_moved h hc hv.1 hv.2 dis f hz y ht w,factor_moved h hc hv.1 hv.2 dis f hz y hs w]
  cases b <;> simp only [combine,Bool.false_eq_true,↓reduceIte,sub_mul]

end Orient.Evo.Action
