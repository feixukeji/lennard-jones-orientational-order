import Order.VolumeSceneDefs

/-! Lifting and separation for unwrapped clouds in the common disc.
The radius is small enough to recover individual representatives but
need not make all pairwise distances the shortest periodic distances. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

variable {p q : Period} {z : Plane} {X C A : Cloud} {η : ℝ}
  {e : Plane ≃ᵢ Plane} {x : Plane × Bits}

def imagePoint (e : Plane ≃ᵢ Plane) (x : Plane × Bits) : Plane × Bits := (e x.1,x.2)

lemma imagePoint_injective (e : Plane ≃ᵢ Plane) : Function.Injective (imagePoint e) :=
  fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (Prod.mk.inj h).2

lemma act_mem (e : Plane ≃ᵢ Plane) (hx : x ∈ X) : imagePoint e x ∈ act e X :=
  Finset.mem_image_of_mem (imagePoint e) hx

lemma act_iff : imagePoint e x ∈ act e X ↔ x ∈ X := by
  change imagePoint e x ∈ X.image (imagePoint e) ↔ _
  simp only [Finset.mem_image,(imagePoint_injective e).eq_iff,exists_eq_right]

lemma act_union (e : Plane ≃ᵢ Plane) (C A : Cloud) : act e (C ∪ A) = act e C ∪ act e A :=
  Finset.image_union ..

lemma act_sub (e : Plane ≃ᵢ Plane) (h : C ⊆ X) : act e C ⊆ act e X :=
  Finset.image_mono _ h

lemma act_separation (e : Plane ≃ᵢ Plane) (h : separated none η X) :
    separated none η (act e X) := by
  intro a ha b hb ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  change η < ‖e u.1-e v.1‖
  rw [← dist_eq_norm,e.dist_eq,dist_eq_norm]
  exact h _ hu _ hv (by rintro rfl; contradiction)

lemma act_disjoint (e : Plane ≃ᵢ Plane) (h : Disjoint C A) : Disjoint (act e C) (act e A) := by
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.disjoint_left.mp h hx (act_iff.mp hb)

lemma act_sites (e : Plane ≃ᵢ Plane) (X : Cloud) (u : Plane) :
    e u ∈ (act e X).image Prod.fst ↔ u ∈ X.image Prod.fst := by
  simp only [act,Finset.image_image,Finset.mem_image,Function.comp_apply,e.injective.eq_iff]

namespace Placed

lemma sub (h : Placed p z X) (inc : C ⊆ X) : Placed p z C :=
  ⟨h.1,fun _ m => h.2 _ (inc m)⟩

lemma lift_near (h : Placed p z X) {y : Plane} (hy : ‖y-z‖ ≤ 3*p.L/10) :
    liftAt p z (p.wrap y) = y := by
  simpa only [recenter,p.fold_id h.1,sub_self,add_zero] using short_lift hy

lemma lift (h : Placed p z X) (hx : x ∈ X) : liftAt p z (p.wrap x.1) = x.1 :=
  h.lift_near (h.2 _ hx)

lemma undo (h : Placed p z X) : Swap.up p z (down p X) = X := by
  rw [Swap.up,down,Run.move,Finset.image_image]
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  exact fun _ hx => Prod.ext (h.lift hx) rfl

lemma inj (h : Placed p z X) : InjOn p.wrap (↑(X.image Prod.fst) : Set Plane) := by
  intro u hu v hv eq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  exact (h.lift ha).symm.trans ((congrArg (liftAt p z) eq).trans (h.lift hb))

lemma injective (h : Placed p z X) : InjOn (Swap.End.rep p) ↑X := by
  intro a ha b hb eq
  exact Prod.ext (h.inj (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    (congrArg Prod.fst eq)) (Prod.mk.inj eq).2

lemma rep_mem (h : Placed p z X) (sub : C ⊆ X) (hx : x ∈ X) :
    Swap.End.rep p x ∈ down p C ↔ x ∈ C := by
  rw [down_rep]
  refine ⟨fun m => ?_,Finset.mem_image_of_mem _⟩
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp m
  exact h.injective (sub ha) hx eq ▸ ha

lemma disjoint (h : Placed p z (C ∪ A)) :
    Disjoint (down p C) (down p A) ↔ Disjoint C A := by
  constructor
  · intro d
    exact Finset.disjoint_left.mpr fun _ hc ha => Finset.disjoint_left.mp d
      (Finset.mem_image_of_mem (Swap.End.rep p) hc) (Finset.mem_image_of_mem (Swap.End.rep p) ha)
  intro d
  refine Finset.disjoint_left.mpr fun _ hc ha => ?_
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hc
  exact Finset.disjoint_left.mp d ma
    ((h.rep_mem Finset.subset_union_right (Finset.mem_union_left _ ma)).mp ha)

lemma plane (h : Placed p z X) (sep : separated p η (down p X)) : separated none η X := by
  intro a ha b hb ne
  have d := sep _ (Finset.mem_image_of_mem (Swap.End.rep p) ha)
    _ (Finset.mem_image_of_mem (Swap.End.rep p) hb) (fun eq => ne (h.injective ha hb eq))
  change η < sepDist p (p.wrap a.1) (p.wrap b.1) at d
  rw [p.sep_wrap] at d
  exact d.trans_le (p.sep_le_norm _ _)

lemma separation_of_lt (h : Placed p z X) (small : η < 2*p.L/5) (sep : separated none η X) :
    separated p η (down p X) := by
  intro u hu v hv ne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  change η < sepDist p (p.wrap a.1) (p.wrap b.1)
  rw [p.sep_wrap]
  have apart : η < ‖a.1-b.1‖ := sep _ ha _ hb (by rintro rfl; contradiction)
  refine lt_of_lt_of_le (lt_min apart small) ?_
  apply le_ciInf
  intro i
  by_cases hi : i = 0
  · rw [hi,p.shift_zero,add_zero]
    exact min_le_left _ _
  refine (min_le_right _ _).trans ?_
  have d := norm_sub_le (a.1-z) (b.1-z)
  rw [sub_sub_sub_cancel_right] at d
  have t := norm_sub_le (a.1-b.1+p.shift i) (a.1-b.1)
  rw [add_sub_cancel_left] at t
  linarith only [d,t,h.2 _ ha,h.2 _ hb,p.shift_lower hi]

lemma separation (h : Placed p z X) (small : η ≤ p.L/4) (sep : separated none η X) :
    separated p η (down p X) :=
  h.separation_of_lt (by linarith only [small,p.pos]) sep

lemma supported (h : Placed p z X) {u : Plane} (d : ‖u-z‖ ≤ 3*p.L/10) :
    u ∈ Concrete.support p (down p X) ↔ u ∈ X.image Prod.fst := by
  constructor
  · intro m
    obtain ⟨a,ha,eq⟩ := Code.support_wrap m
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_image.mpr ⟨b,hb,?_⟩
    exact (h.lift hb).symm.trans ((congrArg (liftAt p z) eq).trans (h.lift_near d))
  intro m
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp m
  have hm : Swap.End.rep p a ∈ down p X := Finset.mem_image_of_mem _ ha
  have hit := Swap.in_support hm (down_dom _ _ _ hm) z
  change liftAt p z (p.wrap a.1) ∈ _ at hit
  rwa [h.lift ha] at hit

lemma near_site (h : Placed p z X) {u : Plane} (hu : u ∈ X.image Prod.fst) :
    ‖u-z‖ ≤ 3*p.L/10 := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  exact h.2 _ ha

lemma support_site (h : Placed p z X) {u : Plane} (hu : u ∈ X.image Prod.fst) :
    u ∈ Concrete.support p (down p X) := (h.supported (h.near_site hu)).mpr hu

end Placed
end Orient.Evo.Volume
