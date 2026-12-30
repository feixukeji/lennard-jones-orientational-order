import Order.VolumeCompletionGeometry
import Order.VolumeCompletionAxes

/-! Transfer labels in common coordinates, then take representatives.
Both steps give equivalences, with zero padding off the collar. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End StarTransport

variable {a : Params} {j : ℕ} {p q : Period} {z : Plane} {C : Cloud} {f : Patch}
  {e : Plane ≃ᵢ Plane} {b : Bool} {v : Lattice}

lemma twist_label (e : Plane ≃ᵢ Plane) (b : Bool) (lab : f ∈ labels a j C) :
    twist a j e b f ∈ labels a j (act e C) := by
  refine ⟨?_,?_,fun _ hv => ite_eq_right hv⟩
  · intro u hu w hw eq
    simp only [twist,ite_eq_left hu,ite_eq_left hw] at eq
    exact axis_injective b (lab.1 ((axis_band b).mpr hu) ((axis_band b).mpr hw) (e.injective eq))
  intro i hi
  obtain ⟨x,hx,eq⟩ := lab.2.1 _ ((axis_band b).mpr hi)
  exact ⟨imagePoint e x,act_mem e hx,by rw [twist,ite_eq_left hi,eq]; rfl⟩

lemma twist_inverse (e : Plane ≃ᵢ Plane) (b : Bool) (lab : f ∈ labels a j C) :
    twist a j e.symm b (twist a j e b f) = f := by
  funext i
  by_cases hi : i ∈ band a j
  · rw [twist,ite_eq_left hi,twist_axis _ _ _ hi,e.symm_apply_apply]
  exact (ite_eq_right hi).trans (lab.2.2 _ hi).symm

lemma act_inverse (e : Plane ≃ᵢ Plane) (C : Cloud) : act e.symm (act e C) = C := by
  rw [act,act,Finset.image_image]
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  exact fun x _ => Prod.ext (e.symm_apply_apply x.1) rfl

def twist_equiv (a : Params) (j : ℕ) (e : Plane ≃ᵢ Plane) (b : Bool) (C : Cloud) :
    ↥(labels a j C) ≃ ↥(labels a j (act e C)) where
  toFun f := ⟨_,twist_label e b f.property⟩
  invFun g := ⟨twist a j e.symm b g.val,by
    have h := twist_label e.symm b g.property
    rwa [act_inverse] at h⟩
  left_inv f := Subtype.ext (twist_inverse e b f.property)
  right_inv g := Subtype.ext (twist_inverse e.symm b g.property)

lemma Placed.label_lift (h : Placed p z C) (lab : f ∈ labels a j C) (hv : v ∈ band a j) :
    liftAt p z (repLabel a j p f v) = f v := by
  obtain ⟨x,hx,eq⟩ := lab.2.1 v hv
  rw [repLabel,ite_eq_left hv,eq,h.lift hx]

lemma Placed.repLabel_mem (h : Placed p z C) (lab : f ∈ labels a j C) :
    repLabel a j p f ∈ labels a j (down p C) := by
  refine ⟨?_,?_,fun _ hv => ite_eq_right hv⟩
  · intro u hu w hw eq
    apply lab.1 hu hw
    rw [← h.label_lift lab hu,← h.label_lift lab hw,eq]
  intro i hi
  obtain ⟨x,hx,eq⟩ := lab.2.1 i hi
  exact ⟨Swap.End.rep p x,Finset.mem_image_of_mem _ hx,by rw [repLabel,ite_eq_left hi,eq]; rfl⟩

theorem Placed.label_equiv (h : Placed p z C) (a : Params) (j : ℕ) :
    ∃ E : ↥(labels a j C) ≃ ↥(labels a j (down p C)),
      ∀ f, (E f).val = repLabel a j p f.val := by
  let F : labels a j C → labels a j (down p C) := fun f => ⟨_,h.repLabel_mem f.property⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩,fun _ => rfl⟩
  · intro f g eq
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ band a j
    · rw [← h.label_lift f.property hi,← h.label_lift g.property hi]
      exact congrArg (liftAt p z) (congrFun (congrArg Subtype.val eq) i)
    exact (f.property.2.2 i hi).trans (g.property.2.2 i hi).symm
  intro f
  let g : Patch := fun i => if i ∈ band a j then liftAt p z (f.val i) else 0
  have back (i) (hi : i ∈ band a j) : p.wrap (g i) = f.val i := by
    obtain ⟨x,hx,eq⟩ := f.property.2.1 i hi
    simp only [g,ite_eq_left hi,eq,Swap.wrap_liftAt z (down_dom p C x hx)]
  have hg : g ∈ labels a j C := by
    refine ⟨?_,?_,fun _ hi => ite_eq_right hi⟩
    · intro i hi k hk eq
      apply f.property.1 hi hk
      rw [← back i hi,← back k hk,eq]
    intro i hi
    obtain ⟨x,hx,eq⟩ := f.property.2.1 i hi
    rw [← h.undo]
    exact ⟨(liftAt p z x.1,x.2),Finset.mem_image.mpr ⟨x,hx,rfl⟩,by simp only [g,ite_eq_left hi,eq]⟩
  refine ⟨⟨g,hg⟩,Subtype.ext ?_⟩
  change repLabel a j p g = f.val
  funext i
  by_cases hi : i ∈ band a j
  · exact (ite_eq_left hi).trans (back i hi)
  exact (ite_eq_right hi).trans (f.property.2.2 i hi).symm

lemma view_axis (hp : Placed p z C) (hq : Placed q (e z) (act e C))
    (b : Bool) (lab : f ∈ labels a j C) (hv : v ∈ band a j) :
    liftAt q (e z) (repLabel a j q (twist a j e b f) (axis b v)) =
      e (liftAt p z (repLabel a j p f v)) := by
  rw [hq.label_lift (twist_label e b lab) ((axis_band b).mpr hv),
    hp.label_lift lab hv,twist_axis _ _ _ hv]

end Orient.Evo.Volume
