import Order.JetBoundary

/-! The erased cloud and the labelled exterior are reindexed together.
The variables of integration remain fixed. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {r : Run} {j d : ℕ} {p : Period} {z : Plane} {C D A X : Cloud} {u : Map}
  {t : ℝ}

lemma Ready.sub (h : Ready p X u) (s : C ⊆ X) : Ready p C u :=
  h.mono (Finset.coe_subset.mpr (Finset.image_mono _ s))

lemma Ready.disjoint (h : Ready p (C ∪ D) u) (e : Disjoint C D) :
    Disjoint (Run.move p u C) (Run.move p u D) := by
  apply Finset.disjoint_left.mpr
  intro b hb hd
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hd
  have h₂ := congrArg Prod.snd eq
  have same : y = x := Prod.ext
    (h (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hy))
      (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)) (congrArg Prod.fst eq))
    h₂
  exact Finset.disjoint_left.mp e hx (same ▸ hy)

lemma move_rebase (h : Ready p X u) (s : C ⊆ X) (v : Map) :
    Run.move p (rebase p X u v) (Run.move p u C) = Run.move p v C := by
  rw [Run.move,Run.move,Finset.image_image]
  exact Finset.image_congr fun x hx => Prod.ext
    (rebase_apply h (Finset.mem_image_of_mem _ (s hx)) v) rfl

lemma raw_rebase (h : Ready p (C ∪ D) u) (z : Plane) (t : ℝ) (A : Cloud)
    (f : r.labels j C) :
    raw r j p z t C D f.val A =
      raw r j p z t (Run.move p u C) (Run.move p u D) (relabel r j p f.val u) A ∘
        rebase p (C ∪ D) u := by
  funext v
  have lab : relabel r j p (relabel r j p f.val u) (rebase p (C ∪ D) u v) =
      relabel r j p f.val v := by
    funext i
    by_cases hi : i ∈ r.band j
    · obtain ⟨x,hx,g⟩ := f.property.2.1 i hi
      simp only [relabel,ite_eq_left hi,g]
      exact rebase_apply h (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)) v
    simp [relabel,hi]
  have channel : moved r j p z (Run.move p u C) (relabel r j p f.val u)
      (rebase p (C ∪ D) u v) = moved r j p z C f.val v :=
    Prod.ext rfl (Prod.ext (move_rebase h Finset.subset_union_left v) lab)
  simp only [Function.comp_apply,raw,channel,move_rebase h Finset.subset_union_left v,
    move_rebase h Finset.subset_union_right v]

def interiorJets (r : Run) (j d : ℕ) (p : Period) (z : Plane) :=
  ∀ C A, r.sectorOK j p C → (∀ x ∈ A, x.1 ∈ p.domain) →
    separated p r.a.η (C ∪ A) → Disjoint C A → ∀ f : r.labels j C,
      (let g := integrand r j p z C f.val A
       Here C id 8 g (loss (r.a.R j) d |g id| * |g id|)) ∧
      ∀ D, r.sectorOK j p (C ∪ D) → Disjoint C D → ∀ t ∈ Icc (0:ℝ) 1,
        let g := raw r j p z t C D f.val A
        Here (C ∪ D) id 8 g (loss (r.a.R j) d |g id| * |g id|)

lemma interiorJets.pull (w : interiorJets r j d p z)
    (hx : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain) (f : r.labels j C) (ht : t ∈ Icc (0:ℝ) 1)
    (η : 0 < r.a.η) :
    let g := integrand r j p z C f.val A
    let h := raw r j p z t C D f.val A
    ∀ᶠ u in 𝓝 (id : Map),
      let B := Run.move p u C
      separated p r.a.η B ∧
      (separated p r.a.η (B ∪ A) ∧ Disjoint B A →
        Here C u 8 g (loss (r.a.R j) d |g u| * |g u|) ∧
        Here (C ∪ D) u 8 h (loss (r.a.R j) d |h u| * |h u|)) := by
  intro g h
  filter_upwards [sector_near hx η] with u hu
  intro B
  let E := Run.move p u D
  have h₁ : Ready p C u := hu.1.sub Finset.subset_union_left
  have valid : r.sectorOK j p (B ∪ E) := by
    simpa only [B,E,Run.move,Finset.image_union] using hu.2
  have bc := sector_sub valid (C := B) Finset.subset_union_left
  refine ⟨bc.1,fun good => ?_⟩
  let f' : r.labels j B := ⟨_,label_ready h₁ f⟩
  obtain ⟨a,b⟩ := w B A bc dom good.1 good.2 f'
  constructor
  · have eq : g = integrand r j p z B f'.val A ∘ rebase p C u :=
      funext (integrand_rebase h₁ z A f)
    rw [eq,Function.comp_apply,rebase_self]
    exact Here.pull h₁ a
  have eq : h = raw r j p z t B E f'.val A ∘ rebase p (C ∪ D) u := raw_rebase hu.1 z t A f
  rw [eq,Function.comp_apply,rebase_self]
  apply Here.pull hu.1
  rw [show Run.move p u (C ∪ D) = B ∪ E from Finset.image_union ..]
  exact b E valid (hu.1.disjoint dis) t ht

end Orient.Swap.Jet
