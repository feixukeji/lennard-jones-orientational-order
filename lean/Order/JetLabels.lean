import Order.JetTerm
import Order.ExitJets

/-! Fixed labels in the moving sector. Repetitions are ruled out on the
original set of positions, including across the cut of the period. -/
noncomputable section
open LJ LJ.Local Finset Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {r : Run} {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {C A Y : Cloud} {u : Map}

def weightJets (a : Params) (U : Correction) (j d : ℕ) (p : Period) :=
  let r := run a U
  ∀ (z : Plane) (C A : Cloud), separated p a.η (C ∪ A) → Disjoint C A →
    (∀ x ∈ C ∪ A, x.1 ∈ p.domain) → ∀ f : r.labels j C, ∀ o m (X : Cloud),
      RelativeCut X (a.R j) d (fun u => weight a r.spacing j p
        (moved r j p z C f.val u) (localMove p u m A) o)

lemma Ready.pairs (h : Ready p Y u) :
    Set.InjOn (fun x : Plane × Bits => (p.wrap (u x.1),x.2)) ↑Y := by
  intro x hx y hy eq
  exact Prod.ext (h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (congrArg Prod.fst eq))
    (show x.2 = y.2 from (Prod.mk.inj eq).2)

lemma relabel_twice (h : Ready p Y u) (s : C ⊆ Y)
    (dom : ∀ x ∈ C, x.1 ∈ p.domain) (f : r.labels j C) :
    relabel r j p (relabel r j p f.val u) (rebase p Y u id) = f.val := by
  have e := (moved_change h s 0 f id).trans (moved_self dom 0 f)
  exact congrArg (fun b : Channel => b.2.2) e

lemma move_labels (h : Ready p C u) :
    ∃ e : ↥(r.labels j C) ≃ ↥(r.labels j (Run.move p u C)),
      ∀ f, (e f).val = relabel r j p f.val u := by
  let F := fun f : r.labels j C =>
    (⟨_,label_ready h f⟩ : r.labels j (Run.move p u C))
  have mem (f : r.labels j C) {i} (hi : i ∈ r.band j) : f.val i ∈ C.image Prod.fst := by
    obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
    exact mem_image.mpr ⟨x,hx,e.symm⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩,fun _ => rfl⟩
  · intro f g eq
    refine Subtype.ext (funext fun i => ?_)
    by_cases m : i ∈ r.band j
    · have e : relabel r j p f.val u i = relabel r j p g.val u i :=
        congrFun (congrArg Subtype.val eq) i
      simp only [relabel,ite_eq_left m] at e
      exact h (mem _ m) (mem _ m) e
    exact (f.property.2.2 i m).trans (g.property.2.2 i m).symm
  intro g
  let V := (↑(C.image Prod.fst) : Set Plane)
  let back := Function.invFunOn (p.wrap ∘ u) V
  let f : Patch := fun i => if i ∈ r.band j then back (g.val i) else 0
  have good (i) (hi : i ∈ r.band j) : f i ∈ V ∧ p.wrap (u (f i)) = g.val i := by
    obtain ⟨x,hx,e⟩ := g.property.2.1 i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [show f i = back (g.val i) from ite_eq_left hi]
    exact Function.invFunOn_pos (show g.val i ∈ (p.wrap ∘ u) '' V from
      ⟨y.1,mem_image_of_mem _ hy,e.symm⟩)
  have val : f ∈ r.labels j C := by
    refine ⟨?_,?_,fun _ hi => ite_eq_right hi⟩
    · intro i hi k hk eq
      apply g.property.1 hi hk
      rw [← (good _ hi).2,← (good _ hk).2,eq]
    intro i hi
    obtain ⟨b,m,e⟩ := mem_image.mp (good i hi).1
    exact ⟨b,m,e.symm⟩
  refine ⟨⟨f,val⟩,Subtype.ext (funext fun i => ?_)⟩
  by_cases hi : i ∈ r.band j
  · exact (ite_eq_left hi).trans (good i hi).2
  exact (ite_eq_right hi).trans (g.property.2.2 i hi).symm

def labelValue (a : Params) (U : Correction) (j : ℕ) (p : Period) (z : Plane)
    (Y A : Cloud) (f : (run a U).labels j (Y \ A)) : Fun :=
  fun u => weight a (run a U).spacing j p (moved (run a U) j p z (Y \ A) f.val u)
    (Run.move p u A) true

lemma moved_total (a : Params) (U : Correction) (j : ℕ) (z : Plane) (h : Ready p Y u) :
    let r := run a U
    total a r.spacing j p z (Run.move p u Y) =
      ∑ A ∈ Y.powerset, ∑' f, labelValue a U j p z Y A f u := by
  intro r
  rw [total,Run.move,powerset_image,sum_image (image_injOn_powerset_of_injOn h.pairs)]
  refine sum_congr rfl fun A hA => ?_
  have sub := mem_powerset.mp hA
  rw [← image_sdiff_of_injOn h.pairs sub]
  obtain ⟨E,e⟩ := move_labels (r := r) (j := j) (h.sub (C := Y \ A) sdiff_subset)
  change (∑' f : r.labels j (Run.move p u (Y \ A)),
    weight a r.spacing j p (z,Run.move p u (Y \ A),f.val) (Run.move p u A) true) = _
  rw [← E.tsum_eq]
  refine tsum_congr fun f => ?_
  rw [e]
  rfl

lemma kept_moves (k : ℕ) (Y : Cloud) (p : Period) (u : Map) :
    keepBits k (Run.move p u Y) = Run.move p u (keepBits k Y) := by
  simp only [keepBits,Run.move,image_image,Function.comp_def]

end Orient.Swap.Jet
