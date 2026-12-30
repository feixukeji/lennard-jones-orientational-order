import Order.VolumeEnergyDefs

/-! A single numbering in the comparison disc, before either period
takes representatives. Thus both observations use the same deletion. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Energy
open Concrete Thin Swap.End Flow.Restrict

variable {r : Run} {j k m : ℕ} {d : Disc} {x : Args k} {σ : Fin k → Bits}
  {I J : Finset (Fin k)} {A C : Cloud} {o : Op k} {u : Plane}

def raw (x : Args k) (σ : Fin k → Bits) (I : Finset (Fin k)) : Cloud :=
  I.image fun i => (x i,σ i)

structure Tuple (r : Run) (j : ℕ) (d : Disc) (x : Args k) (σ : Fin k → Bits) : Prop where
  ball : ∀ i, x i ∈ Metric.closedBall d.z d.R
  sep : ∀ i l, i ≠ l → r.a.η < ‖x i-x l‖
  col : SectorSpace.coloured r j σ

lemma tuple (h : admissible r j d x σ o) : Tuple r j d x σ :=
  ⟨h.1,h.2.1,h.2.2.1⟩

structure Valid (r : Run) (j : ℕ) (d : Disc) (x : Args k) (σ : Fin k → Bits)
    (J : Finset (Fin k)) (A : Cloud) : Prop where
  col : ∀ a ∈ A, ∀ i ∈ a.2, i ≤ r.a.topBit j
  ball : ∀ a ∈ A, a.1 ∈ Metric.closedBall d.z d.R
  sep : separated none r.a.η (raw x σ J ∪ A)
  dis : Disjoint (raw x σ J) A

lemma valid (h : alignedChange r j d u x σ I J A) : Valid r j d x σ J A :=
  ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

lemma Valid.sub (h : Valid r j d x σ J A) (s : I ⊆ J) (t : C ⊆ A) :
    Valid r j d x σ I C := by
  have inc : raw x σ I ⊆ raw x σ J := Finset.image_mono _ s
  have both := Finset.union_subset_union inc t
  exact ⟨fun _ m => h.col _ (t m),fun _ m => h.ball _ (t m),
    fun _ ma _ mb => h.sep _ (both ma) _ (both mb),h.dis.mono inc t⟩

lemma Tuple.empty (h : Tuple r j d x σ) (I : Finset (Fin k)) : Valid r j d x σ I ∅ := by
  refine ⟨by simp,by simp,?_,by simp⟩
  rw [Finset.union_empty]
  intro a ha b hb ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
  exact h.sep i l (by rintro rfl; contradiction)

lemma Valid.number (v : Valid r j d x σ J A) (h : Tuple r j d x σ)
    (e : Numbering J A m) : Tuple r j d (coords e x) (colours e σ) := by
  have old (i : J) : (x i.val,σ i.val) ∈ raw x σ J := Finset.mem_image_of_mem _ i.property
  have apart (a : Plane × Bits) (ha : a ∈ raw x σ J ∪ A)
      (b : Plane × Bits) (hb : b ∈ raw x σ J ∪ A) (ne : a ≠ b) :
      r.a.η < ‖a.1-b.1‖ := v.sep a ha b hb ne
  have cross (i : J) (a : A) : r.a.η < ‖x i.val-a.val.1‖ :=
    apart (x i.val,σ i.val) (Finset.mem_union_left _ (old i)) a.val
      (Finset.mem_union_right _ a.property)
      (fun t => Finset.disjoint_left.mp v.dis (old i) (t.symm ▸ a.property))
  constructor
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    rcases a with i|a
    · rw [coords_old]; exact h.ball _
    rw [coords_new]; exact v.ball _ a.property
  · intro i l ne
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective l
    rcases a with i|a <;> rcases b with l|b <;> simp only [coords_old,coords_new]
    · exact h.sep i.val l.val fun t => ne (by rw [show i = l from Subtype.ext t])
    · exact cross i b
    · rw [norm_sub_rev]; exact cross l a
    exact apart a.val (Finset.mem_union_right _ a.property) b.val (Finset.mem_union_right _ b.property)
      (fun t => ne (by rw [show a = b from Subtype.ext t]))
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  rcases a with i|a
  · rw [colours_old]; exact h.col _
  rw [colours_new]; exact v.col _ a.property

lemma vertex_change (h : alignedChange r j d u x σ I J A) (F T : Finset (Fin k)) :
    alignedChange r j d u x σ (Flow.vertex I F T) (Flow.vertex J F T) A := by
  have v := (valid h).sub (I := Flow.vertex J F T) Finset.sdiff_subset (Finset.Subset.refl _)
  refine ⟨Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _),?_,h.2.2.1,
    v.col,v.ball,v.sep,v.dis⟩
  intro i hi
  obtain ⟨m,out⟩ := Finset.mem_sdiff.mp hi
  exact h.2.1 i (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp m).1,
    fun t => out (Finset.mem_sdiff.mpr ⟨t,(Finset.mem_sdiff.mp m).2⟩)⟩)

end Orient.Evo.Volume.Energy
