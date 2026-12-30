import Order.ActionRebase
import Order.ActionMeasure
import Order.ActionEnergy

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Action
open Swap Swap.Jet

def combine (b : Bool) (x y : ℝ) := if b then x-y else x
def price (b : Bool) (t s : ℝ) := if b then |t-s| else 1

def combined (b : Bool) (F : ℝ → Fun) (t s : ℝ) : Fun :=
  fun u => combine b (F t u) (F s u)

variable {r : Run} {p : Period} {j : ℕ} {C D A X : Cloud} {t s K M N : ℝ} {z : Plane}
  {w : Cloud → ℝ} {u : Map}

lemma price_nonneg (b : Bool) (t s : ℝ) : 0 ≤ price b t s := by
  unfold price
  split <;> positivity

lemma coefficientControl.both (h : coefficientControl r j p K)
    (hx : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (hz : z ∈ p.domain)
    (f : r.labels j C) (A : Cloud) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (b : Bool) :
    let g := fun a => r.coeff j p z a C D f.val A
    Here (C ∪ D) id 8 (combined b g t s) (K*price b t s) ∧
      (g t id = 0 → Here (C ∪ D) id 8 (combined b g t s) 0) := by
  intro g
  obtain ⟨_,base,off,lip⟩ := h C D hx dis z hz f A t ht
  cases b
  · rw [show price false t s = 1 from rfl,mul_one]
    exact ⟨base.here,fun e => (off e t ht).here⟩
  refine ⟨(lip s hs).here,fun e => ?_⟩
  change Here (C ∪ D) id 8 (fun v => g t v - g s v) 0
  simpa only [add_zero,sub_eq_add_neg] using ((off e t ht).add (off e s hs).neg).here

lemma moved_sector (h : r.sectorOK j p (Run.move p u (C ∪ D))) :
    r.sectorOK j p (Run.move p u C ∪ Run.move p u D) := by
  simpa only [Run.move,Finset.image_union] using h

lemma combined_rebase (h : Ready p (C ∪ D) u) (f : r.labels j C) (A : Cloud) (z : Plane)
    (t s : ℝ) (b : Bool) :
    combined b (fun a => r.coeff j p z a C D f.val A) t s =
      combined b (fun a => r.coeff j p z a (Run.move p u C) (Run.move p u D)
        (relabel r j p f.val u) A) t s ∘ rebase p (C ∪ D) u := by
  funext v
  simp only [combined,Function.comp_apply,coeff_rebase h f A z t,coeff_rebase h f A z s]

lemma coefficientControl.nearby (h : coefficientControl r j p K)
    (hx : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (hz : z ∈ p.domain)
    (f : r.labels j C) (A : Cloud) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (b : Bool) (η : 0 < r.a.η) :
    let g := fun a => r.coeff j p z a C D f.val A
    ∀ᶠ u in 𝓝 (id : Map), Here (C ∪ D) u 8 (combined b g t s) (K*price b t s) ∧
      (g t u = 0 → Here (C ∪ D) u 8 (combined b g t s) 0) := by
  intro g
  filter_upwards [sector_near hx η] with u hu
  let f' : r.labels j (Run.move p u C) :=
    ⟨_,label_ready (hu.1.sub Finset.subset_union_left) f⟩
  have a := h.both (moved_sector hu.2) (hu.1.disjoint dis) hz f' A ht hs b
  have eq : Run.move p u (C ∪ D) = Run.move p u C ∪ Run.move p u D := Finset.image_union ..
  unfold g
  rw [combined_rebase hu.1 f,coeff_rebase hu.1 f A z t,Function.comp_apply,rebase_self]
  refine ⟨Here.pull hu.1 ?_,fun e => Here.pull hu.1 ?_⟩
  · rw [eq]
    exact a.1
  rw [eq]
  exact a.2 e

lemma active_target (hc : Central r j p) (hu : Ready p (C ∪ D) u)
    (hx : r.sectorOK j p (Run.move p u (C ∪ D))) (dis : Disjoint C D) (f : r.labels j C)
    (col : ∀ x ∈ A, ∀ i ∈ x.2, i < r.a.topBit j+1)
    (on : r.coeff j p z t C D f.val A u ≠ 0) :
    r.sectorOK j p (Run.move p u C ∪ A) ∧ Disjoint (Run.move p u C) A := by
  constructor
  · rw [coeff_rebase hu f A z t,Function.comp_apply,rebase_self] at on
    exact ActionMeasure.sector_of_coeff hc (moved_sector hx) (hu.disjoint dis) col on
  by_contra bad
  have e : r.gamma j p (moved r j p z C f.val u) A = 0 :=
    ite_eq_right (fun h => bad h.2)
  unfold moved at e
  simp only [Run.coeff,e,mul_zero,zero_mul,ite_self,ne_eq,not_true_eq_false] at on

lemma target_product (h : coefficientControl r j p K) (η : 0 < r.a.η)
    (hc : Central r j p) (hx : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D)
    (hz : z ∈ p.domain) (f : r.labels j C) (col : ∀ x ∈ A, ∀ i ∈ x.2, i < r.a.topBit j+1)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (b : Bool)
    (hw : sectorWords r j p w M) :
    let g := combined b (fun a => r.coeff j p z a C D f.val A) t s
    RegularAt (C ∪ D) 7 (fun v => g v*w (Run.move p v C ∪ A)) (2^7*(K*price b t s*M)) := by
  intro g
  have near := h.nearby hx dis hz f A ht hs b η
  have read : Reads (C ∪ D) g := by
    intro u v e
    exact congrArg₂ (combine b) (coeff_reads f A D z t p u v e) (coeff_reads f A D z s p u v e)
  have base : RegularAt (C ∪ D) 7 g (K*price b t s) :=
    regular_of_next read (near.mono fun _ i => i.1)
  have alt (v) (hv : Ready p (C ∪ D) v ∧ r.sectorOK j p (Run.move p v (C ∪ D)))
      (off : r.coeff j p z t C D f.val A v = 0 → Here (C ∪ D) v 8 g 0) :
      Here (C ∪ D) v 7 g 0 ∨
        Here (C ∪ D) v 7 (fun u => w (Run.move p u C ∪ A)) M ∧
        (v = id → ContWords (C ∪ D) 7 (fun u => w (Run.move p u C ∪ A))) := by
    by_cases e : r.coeff j p z t C D f.val A v = 0
    · exact .inl (here_down (off e))
    obtain ⟨ok,apart⟩ := active_target hc hv.1 hv.2 dis f col e
    exact .inr (target_here η hw (hv.1.sub Finset.subset_union_left) ok apart _)
  have ev := (near.and (sector_near hx η)).mono fun v i => alt v i.2 i.1.2
  exact clipped_product base
    ⟨ev.mono fun _ i => i.imp_right And.left,ev.self_of_nhds.imp_right fun i => i.2 rfl⟩
    ((abs_nonneg _).trans (hw.1 ∅))

end Orient.Evo.Action
