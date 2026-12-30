import Order.RawPull
import Order.RelativeJets

/-! Moving only part of a separated cloud. Rebasing at a nearby position
acts as the identity on the fixed particles. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {p : Period} {X Y C A : Cloud} {η : ℝ} {u : Map} {k : ℕ} {g : Fun} {K : ℝ}

lemma Here.subset (h : Here X u k g K) (sub : Y ⊆ X) : Here Y u k g K := by
  induction k generalizing g with
  | zero => exact h
  | succ k ih =>
    rw [Here] at h ⊢
    refine ⟨h.1,fun i hi => ?_⟩
    obtain ⟨x,m,e⟩ := hi
    obtain ⟨d,b⟩ := h.2 i ⟨x,sub m,e⟩
    exact ⟨d,ih b⟩

lemma separation_near (hη : 0 < η) (hs : separated p η X) :
    ∀ᶠ u in 𝓝 (id : Map), Ready p X u ∧ separated p η (Run.move p u X) := by
  have near : ∀ᶠ u in 𝓝 (id : Map), ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      η < sepDist p (p.wrap (u x.1)) (p.wrap (u y.1)) := by
    refine X.eventually_all.mpr fun x hx => X.eventually_all.mpr fun y hy => ?_
    by_cases e : x = y
    · exact .of_forall fun _ ne => (ne e).elim
    exact (near_sep (hs _ hx _ hy e)).mono fun _ h _ => h
  filter_upwards [near] with u hu
  constructor
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    by_contra ne
    have l := (hu a ha b hb (fun h => ne (congrArg Prod.fst h))).trans_le (sep_norm p _ _)
    change p.wrap (u a.1) = p.wrap (u b.1) at he
    rw [he,sub_self,norm_zero] at l
    exact hη.not_ge l.le
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact hu a ha b hb (fun e => ne (by rw [e]))

lemma distinct_sites (hη : 0 < η) (hs : separated p η (C ∪ A)) (dis : Disjoint C A)
    {x y : Plane × Bits} (hx : x ∈ C) (hy : y ∈ A) : x.1 ≠ y.1 := by
  have ne : x ≠ y := fun e => Finset.disjoint_left.mp dis hx (e.symm ▸ hy)
  have le := (hs _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_right _ hy) ne).trans_le
    (sep_norm p _ _)
  intro e
  rw [e,sub_self,norm_zero] at le
  exact hη.not_ge le.le

def mobile (C : Cloud) (u : Map) : Map :=
  fun x => if x ∈ C.image Prod.fst then u x else x

lemma mobile_limit (C : Cloud) : Tendsto (mobile C) (𝓝 id) (𝓝 id) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  by_cases h : x ∈ C.image Prod.fst
  · simp only [mobile,ite_eq_left h]
    exact (continuous_apply x).tendsto id
  simp only [mobile,ite_eq_right h]
  exact tendsto_const_nhds

lemma move_mobile (hη : 0 < η) (hs : separated p η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain) (u : Map) :
    Run.move p (mobile C u) (C ∪ A) = Run.move p u C ∪ A := by
  rw [Run.move,Finset.image_union]
  refine congrArg₂ (· ∪ ·) (Finset.image_congr fun x hx =>
    Prod.ext (congrArg p.wrap (ite_eq_left (Finset.mem_image_of_mem Prod.fst hx))) rfl) ?_
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  intro x hx
  have ne : x.1 ∉ C.image Prod.fst := by
    rintro m
    obtain ⟨_,hy,e⟩ := Finset.mem_image.mp m
    exact distinct_sites hη hs dis hy hx e
  exact Prod.ext (show p.wrap (mobile C u x.1) = x.1 by
    rw [mobile,ite_eq_right ne,wrap_id (dom x hx)]) rfl

lemma mixed_near (hη : 0 < η) (hs : separated p η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain) :
    ∀ᶠ u in 𝓝 (id : Map), Ready p C u ∧ separated p η (Run.move p u C ∪ A) ∧
      Disjoint (Run.move p u C) A := by
  have h : separated p η C := fun _ hx _ hy => hs _ (Finset.mem_union_left _ hx)
    _ (Finset.mem_union_left _ hy)
  filter_upwards [separation_near hη h,(mobile_limit C).eventually (separation_near hη hs)]
    with u hc hu
  have m := move_mobile hη hs dis dom u
  refine ⟨hc.1,m ▸ hu.2,Finset.disjoint_left.mpr ?_⟩
  intro b hb ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  have hx' := Finset.mem_image_of_mem Prod.fst hx
  let y := (p.wrap (u x.1),x.2)
  have hy : y.1 ∉ C.image Prod.fst := by
    intro mem
    obtain ⟨_,hy,e⟩ := Finset.mem_image.mp mem
    exact distinct_sites hη hs dis hy ha e
  have eq : (p.wrap ∘ mobile C u) x.1 = (p.wrap ∘ mobile C u) y.1 := by
    simp only [Function.comp_apply,mobile,ite_eq_left hx',ite_eq_right hy,wrap_id (dom y ha)]
    rfl
  exact distinct_sites hη hs dis hx ha (hu.1
    (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))
    (Finset.mem_image_of_mem _ (Finset.mem_union_right _ ha)) eq)

lemma rebase_fixed (hη : 0 < η) (hs : separated p η (Run.move p u C ∪ A))
    (dis : Disjoint (Run.move p u C) A) (dom : ∀ x ∈ A, x.1 ∈ p.domain) (v : Map) :
    Run.move p (rebase p C u v) A = A := by
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  intro y hy
  have n : ¬ ∃ x ∈ C.image Prod.fst, p.wrap (u x) = y.1 := by
    rintro ⟨x,hx,e⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact distinct_sites hη hs dis (Finset.mem_image_of_mem _ hb) hy e
  exact Prod.ext (show p.wrap (rebase p C u v y.1) = y.1 by
    rw [rebase,dite_eq_right n,wrap_id (dom y hy)]) rfl

lemma mixed_here {F : Cloud → ℝ} (hη : 0 < η) (hs : separated p η (C ∪ A))
    (dis : Disjoint C A) (dom : ∀ x ∈ A, x.1 ∈ p.domain)
    (jets : ∀ Y, separated p η Y → (∀ x ∈ Y, x.1 ∈ p.domain) →
      Here Y id k (fun u => F (Run.move p u Y)) K) :
    ∀ᶠ u in 𝓝 (id : Map), Here X u k (fun v => F (Run.move p v C ∪ A)) K := by
  filter_upwards [mixed_near hη hs dis dom] with u h
  let Y := Run.move p u C ∪ A
  have dy : ∀ x ∈ Y, x.1 ∈ p.domain := by
    intro x hx
    rcases Finset.mem_union.mp hx with m|m
    · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m
      exact wrap_mem ..
    exact dom x m
  have e : (fun v => F (Run.move p v C ∪ A)) = (fun v => F (Run.move p v Y)) ∘ rebase p C u := by
    funext v
    rw [Function.comp_apply,show Run.move p (rebase p C u v) Y =
      Run.move p (rebase p C u v) (Run.move p u C) ∪ Run.move p (rebase p C u v) A
      from Finset.image_union ..,move_rebase h.1 (Finset.Subset.refl C),
      rebase_fixed hη h.2.1 h.2.2 dom]
  rw [e]
  exact Here.pull h.1 ((jets Y h.2.1 dy).subset Finset.subset_union_left)

end Orient.Swap.Jet
