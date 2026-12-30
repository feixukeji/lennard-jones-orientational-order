import Order.SourceCountWeight
import Orient.Swap.Loc.Unique

/-! A refill with empty core determines both the order of the labels and
their translates. Thus the two sums together charge at most one completion. -/
noncomputable section
open LJ LJ.Local Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str.SourceCount
open Concrete

variable {a : Params} {U : Correction} {r : Run} {j : ℕ} {p q : Period} {ν : Channel} {A : Cloud}

private def entry (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (A : Cloud)
    (x : supplySpace (r.a.R j) false false) (v : supplied (r.a.R j) false false → Lattice) :=
  if Function.Injective x ∧ zeroLabels x = A then
    physicalWeight r j p q ν false false ∅ (shiftedLabels p x v)
  else 0

private lemma empty_core (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (A : Cloud) :
    fibreMass r j p q ν false false A = ∑' x, ∑' v, entry r j p q ν A x v := by
  unfold fibreMass
  refine tsum_congr fun x => ?_
  by_cases h : Function.Injective x ∧ zeroLabels x = A
  · rw [ite_eq_left (And.intro h.1 h.2.le)]
    simp [liftedDensity,entry,h.1,h.2,up]
  have off (v) : entry r j p q ν A x v = 0 := ite_eq_right h
  simp only [off,tsum_zero,Bool.false_eq_true,↓reduceIte]
  split
  next hx =>
    unfold liftedDensity
    refine ite_eq_right fun inside => h ⟨hx.1,Subset.antisymm hx.2 ?_⟩
    intro y hy
    by_contra out
    exact (show liftAt p (centre (r.a.R j) p ν) y.1 ∈ (∅ : Set Plane) from
      inside y (mem_sdiff.mpr ⟨hy,out⟩)).elim
  rfl

private lemma entry_data {x : supplySpace (r.a.R j) false false}
    {v : supplied (r.a.R j) false false → Lattice} (h : entry r j p q ν A x v ≠ 0) :
    zeroLabels x = A ∧ finalRefill r j p ν (sample r j p q ν false ∅ (shiftedLabels p x v)) ∧
    entry r j p q ν A x v = physicalWeight r j p q ν false false ∅ (shiftedLabels p x v) := by
  unfold entry at h ⊢
  split at h
  next ok => exact ⟨ok.2,accepted h,ite_eq_left ok⟩
  exact (h rfl).elim

private lemma witness (c : End.Context a U j p q ν) (dom : ∀ y ∈ A, y.1 ∈ p.domain)
    {x : supplySpace (a.R j) false false} {v : supplied (a.R j) false false → Lattice}
    (h : entry (run a U) j p q ν A x v ≠ 0) :
    let r := run a U
    entry r j p q ν A x v = ENNReal.ofReal (r.refill j p ν A * r.gamma j p ν A *
      exp (r.localH j p ν A)) ∧ (∀ i, x i ∈ p.domain) ∧
    ∃ F ∈ completions a j p ν A false, refillTerm a r.spacing j p ν A F = 1 ∧
      ∀ i : supplied (a.R j) false false, F i = x i + p.shift (v i) := by
  intro r
  let e := sample r j p q ν false ∅ (shiftedLabels p x v)
  obtain ⟨labels,final,wt⟩ := entry_data h
  have dx (i) : x i ∈ p.domain := by
    apply dom (x i,∅)
    rw [← labels]
    exact mem_image_of_mem _ (mem_univ i)
  have eq : e.physical = A :=
    (labelled (r := r) (j := j) (o := false) (p := p) c.cold.1 q ν x v dx).trans labels
  have valid : 0 < r.gamma j p ν A ∧ r.refill j p ν A = 1 := by
    rw [← eq]
    exact final.1.2.2
  refine ⟨?_,dx,?_⟩
  · rw [valid.2,one_mul]
    exact wt.trans (weight_value (r := r) (q := q) (o := false) (D := ∅)
      (Y := shiftedLabels p x v) c.cold.1 valid.1 final eq)
  obtain ⟨F,good,unit,read⟩ := final.2.2.2
  change F ∈ completions a j p ν e.physical false at good
  change refillTerm a r.spacing j p ν e.physical F = 1 at unit
  rw [eq] at good unit
  refine ⟨F,good,unit,fun i => ?_⟩
  have hi : rad i.val < 5*a.R j := (mem_filter.mp i.property).2.2.resolve_left (by decide)
  exact (read i hi).trans (sample_read (r := r) (j := j) (p := p) (q := q) (ν := ν)
    (o := false) (D := ∅) (Y := shiftedLabels p x v) c.cold.1 i)

private lemma single_pair {ι κ : Type} (f : ι → κ → ℝ≥0∞) (b : ℝ≥0∞)
    (value : ∀ x v, f x v ≠ 0 → f x v = b)
    (unique : ∀ x v y w, f x v ≠ 0 → f y w ≠ 0 → x = y ∧ v = w) :
    (∑' x, ∑' v, f x v) ≤ b := by
  by_cases h : ∃ x v, f x v ≠ 0
  · obtain ⟨x,v,hx⟩ := h
    rw [tsum_eq_single x]
    · rw [tsum_eq_single v,value x v hx]
      intro w ne
      by_contra hw
      exact ne (unique x w x v hw hx).2
    intro y ne
    apply ENNReal.tsum_eq_zero.mpr
    intro w
    by_contra hy
    exact ne (unique y w x v hy hx).1
  push Not at h
  simp [h]

lemma refill_term (c : End.Context a U j p q ν) (sc : SpokeScale a)
    (dom : ∀ y ∈ A, y.1 ∈ p.domain) :
    let r := run a U
    fibreMass r j p q ν false false A ≤ ENNReal.ofReal
      (r.refill j p ν A * r.gamma j p ν A * exp (r.localH j p ν A)) := by
  intro r
  rw [empty_core]
  refine single_pair _ _ (fun _ _ h => (witness c dom h).1) ?_
  intro x v y w hx hy
  obtain ⟨_,dx,F,g,t,read⟩ := witness c dom hx
  obtain ⟨_,dy,G,g',t',read'⟩ := witness c dom hy
  have same := refill_unique sc c.valid c.Rpos (spacing_range c.valid c.spaced le_rfl)
    g g' rfl rfl (t.trans_ne one_ne_zero) (t'.trans_ne one_ne_zero) rfl
  have pair (i) : x i = y i ∧ v i = w i :=
    p.unique (dx i) (dy i) ((read i).symm.trans ((congrFun same i.val).trans (read' i)))
  exact ⟨funext fun i => (pair i).1,funext fun i => (pair i).2⟩

end Orient.Swap.Str.SourceCount
