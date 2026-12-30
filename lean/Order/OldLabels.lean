import Orient.Swap.Cover
import Orient.Rec.Fibre.Entries

/-! The labels used to read a successful annulus are the central
representatives of its retained patch. The old interior consists of
all particles selected by the polygon of these labels. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def outsideLabels (a : Params) (i : ℕ) (p : Period) (W : Patch) : Patch :=
  fun v => if v ∈ Concrete.band a i then p.wrap (W v) else 0

lemma collar_patch {a : Params} {i : ℕ} {v : Lattice} (hv : v ∈ Concrete.band a i) :
    v ∈ patch (a.R i) true := by
  unfold Concrete.band at hv
  simp only [Set.mem_ofPred_eq] at hv
  exact Swap.in_patch (by omega) (by omega)

theorem old_labels {a : Params} {i : ℕ} {p : Period} {z : Plane} {W : Patch} {Y : Cloud}
    (hR : 0 < a.R i) (sep : separated p a.η Y) (dom : ∀ x ∈ Y, x.1 ∈ p.domain) :
    let V := patch (a.R i) true
    let I := extend V
    let f := outsideLabels a i p W
    (∀ v ∈ I, W v ∈ support p Y) →
    (∀ v ∈ V, ∀ x ∈ Y, x.1 = p.wrap (W v) → x.2 = ∅) →
    (∀ v ∈ I, ‖W v-z‖ ≤ p.L/4) →
    (∀ v ∈ I, inside (5*a.R i) W (W v) ↔ rad v < 5*a.R i) →
    (∀ v ∉ I, W v = 0) → Set.InjOn W ↑I → embedded V W (support p Y) →
    0 < (∑ v ∈ Concrete.boundary (5*a.R i), Local.cross (W v) (W (Concrete.next v))) →
    ∃ A ⊆ Y, W ∈ completions a i p (z,Y \ A,f) A true := by
  intro V I f live zero near wind off inj embed area
  let Ω := polygon a i p (z,∅,f)
  let A := Y.filter fun x => x.1 ∈ Ω
  have sub : A ⊆ Y := filter_subset _ _
  have union : (Y \ A) ∪ A = Y := sdiff_union_of_subset sub
  have lift (v) (hv : v ∈ I) : liftAt p z (p.wrap (W v)) = W v := by
    rw [Fibre.lift_wrap]
    exact Code.liftAt_eq ((Code.gauge_bound p _).trans_lt (by linarith only [near v hv,p.pos]))
  have band_lift (v) (hv : v ∈ Concrete.band a i) : liftAt p z (f v) = W v := by
    rw [show f v = p.wrap (W v) from ite_eq_left hv]
    exact lift v (Swap.in_extended (collar_patch hv))
  have boundary (v) (hv : v ∈ Concrete.boundary (5*a.R i)) :
      (liftAt p z ∘ f) v = W v := by
    have e := Swap.boundary_iff.mp hv
    exact band_lift v ⟨e.ge,by omega⟩
  have read (v) (hv : v ∈ I) :
      ∃ x ∈ Y, x.1 = p.wrap (W v) ∧ (x ∈ A ↔ rad v < 5*a.R i) := by
    obtain ⟨x,hx,e⟩ := Code.support_wrap (live v hv)
    refine ⟨x,hx,e,?_⟩
    have hn : 0 < 5*a.R i := by positivity
    show x ∈ Y.filter (fun x => x.1 ∈ Ω) ↔ _
    rw [mem_filter,and_iff_right hx]
    change x.1 ∈ p.domain ∧ inside _ (liftAt p z ∘ f) (liftAt p z x.1) ↔ _
    rw [and_iff_right (dom x hx),e,lift v hv,← wind v hv]
    exact ⟨Swap.inside_congr hn boundary,Swap.inside_congr hn (fun v hv => (boundary v hv).symm)⟩
  have labels : f ∈ Concrete.labels a i (Y \ A) := by
    refine ⟨?_,?_,fun v hv => ite_eq_right hv⟩
    · intro v hv w hw h
      exact inj (Swap.in_extended (collar_patch hv)) (Swap.in_extended (collar_patch hw))
        ((band_lift _ hv).symm.trans ((congrArg _ h).trans (band_lift _ hw)))
    intro v hv
    obtain ⟨x,hx,e,t⟩ := read v (Swap.in_extended (collar_patch hv))
    exact ⟨x,mem_sdiff.mpr ⟨hx,fun m => (t.mp m).not_ge hv.1⟩,(ite_eq_left hv).trans e.symm⟩
  refine ⟨A,sub,union.symm ▸ sep,sdiff_disjoint,labels,fun _ h => (mem_filter.mp h).2,?_,
    fun _ m => (band_lift _ m).symm,?_,fun h => (Bool.false_ne_true h.symm).elim,off,inj,?_,area⟩
  · intro x m
    obtain ⟨hx,out⟩ := mem_sdiff.mp m
    exact ⟨dom _ hx,fun h => out (mem_filter.mpr ⟨hx,h⟩)⟩
  · intro v hv
    obtain ⟨x,hx,e,t⟩ := read v hv
    refine ⟨x,show x ∈ (Y \ A) ∪ A by rwa [union],by rw [e,lift v hv],t,?_⟩
    intro h k hk
    rw [zero v h x hx e] at hk
    contradiction
  · change embedded V W (support p ((Y \ A) ∪ A))
    rwa [union]

end Orient.Rec
