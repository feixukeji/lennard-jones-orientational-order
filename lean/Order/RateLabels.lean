import Order.RateCloud

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

def repLabel (a : Params) (i : ℕ) (p : Period) (f : Patch) : Patch :=
  fun v => if v ∈ band a i then p.wrap (f v) else 0

namespace RateCloud
variable {L : ℝ} {z : Plane} {X A : Cloud} {p : Period}

theorem label_equiv (h : RateCloud L z X p) (a : Params) (i : ℕ) :
    ∃ E : ↥(labels a i X) ≃ ↥(labels a i (down p X)),
      ∀ f, (E f).val = repLabel a i p f.val := by
  have mem (f : labels a i X) {v} (hv : v ∈ band a i) : f.val v ∈ X.image Prod.fst := by
    obtain ⟨x,hx,e⟩ := f.property.2.1 v hv
    exact mem_image.mpr ⟨x,hx,e.symm⟩
  have valid (f : labels a i X) : repLabel a i p f.val ∈ labels a i (down p X) := by
    refine ⟨?_,?_,fun v hv => ite_eq_right hv⟩
    · intro v hv w hw eq
      simp only [repLabel,ite_eq_left hv,ite_eq_left hw] at eq
      exact f.property.1 hv hw (h.inj (mem f hv) (mem f hw) eq)
    intro v hv
    obtain ⟨x,hx,e⟩ := f.property.2.1 v hv
    exact ⟨rep p x,mem_image_of_mem (rep p) hx,by rw [repLabel,ite_eq_left hv,e]; rfl⟩
  let F : labels a i X → labels a i (down p X) := fun f => ⟨_,valid f⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩,fun _ => rfl⟩
  · intro f g eq
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ band a i
    · have ev : repLabel a i p f.val v = repLabel a i p g.val v :=
        congrFun (congrArg Subtype.val eq) v
      simp only [repLabel,ite_eq_left hv] at ev
      exact h.inj (mem f hv) (mem g hv) ev
    exact (f.property.2.2 v hv).trans (g.property.2.2 v hv).symm
  intro f
  let g : Patch := fun v => if v ∈ band a i then liftAt p z (f.val v) else 0
  have back (v) (hv : v ∈ band a i) : p.wrap (g v) = f.val v := by
    obtain ⟨x,hx,e⟩ := f.property.2.1 v hv
    simp only [g,ite_eq_left hv,e,wrap_liftAt z (down_dom p X x hx)]
  have hg : g ∈ labels a i X := by
    refine ⟨?_,?_,fun v hv => ite_eq_right hv⟩
    · intro v hv w hw eq
      apply f.property.1 hv hw
      rw [← back v hv,← back w hw,eq]
    intro v hv
    obtain ⟨x,hx,e⟩ := f.property.2.1 v hv
    rw [← h.undo]
    exact ⟨(liftAt p z x.1,x.2),mem_image.mpr ⟨x,hx,rfl⟩,by simp only [g,ite_eq_left hv,e]⟩
  refine ⟨⟨g,hg⟩,Subtype.ext ?_⟩
  change repLabel a i p g = f.val
  funext v
  by_cases hv : v ∈ band a i
  · exact (ite_eq_left hv).trans (back v hv)
  exact (ite_eq_right hv).trans (f.property.2.2 v hv).symm

theorem down_sdiff (h : RateCloud L z X p) (sub : A ⊆ X) :
    down p X \ down p A = down p (X \ A) := by
  exact (image_sdiff_of_injOn h.injective sub).symm

theorem powerset_down (h : RateCloud L z X p) :
    (down p X).powerset = X.powerset.image (down p) ∧
      Set.InjOn (down p) ↑X.powerset := by
  exact ⟨powerset_image (s := X) (f := rep p),image_injOn_powerset_of_injOn h.injective⟩

lemma keep_down (p : Period) (X : Cloud) (k : ℕ) :
    keepBits k (down p X) = down p (keepBits k X) := by
  simp only [keepBits,down_rep,image_image,Function.comp_def,rep]

end RateCloud
end Orient.Swap.End
