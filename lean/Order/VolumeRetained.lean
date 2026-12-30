import Order.VolumeOverlap

/-! The common index fixes the same set of retained particles in the
two projected configurations. All distances to the centre here are
short enough to exclude a competing period image. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Aligned
open Concrete Swap.Jet Thin Flow

variable {r : Run} {j k : ℕ} {p : Period} {u : Plane}
  {x : Args k} {σ : Fin k → Bits} {o : Op k} {i : Flow.Index}
  {d : Disc} {b : Bool} {A : Cloud} {I J K : Finset (Fin k)}

lemma unproject (hp : fitsAt p u (full σ x)) (m : fits r j (full σ x) i)
    (e : Plane ≃ᵢ Plane) (b : Bool)
    (del : sites p σ (e ∘ x) I = (projectIndex r j p e b i).1) :
    base σ x I = i.1 := by
  have a := Finset.image_injOn_powerset_of_injOn (ready_act hp e).pairs
  rw [← base_project] at del
  exact a (Finset.mem_powerset.mpr (base_sub σ x I)) (Finset.mem_powerset.mpr m.1) del

lemma same_set (η : 0 < r.a.η) (ok : admissible r j d x σ o)
    (hu : u ∈ common r.a j d) (m : fits r j (full σ x) i) (sj : J ⊆ I) (sk : K ⊆ I)
    (left : sites d.p σ x (I \ J) = (movedIndex r j d.p id i).1)
    (right : sites d.q σ (d.e ∘ x) (I \ K) = (projectIndex r j d.q d.e b i).1) :
    K = J := by
  have eq₁ := unproject (I := I \ J) (small (move_room d.left hu ok).self_of_nhds) m
    (IsometryEquiv.refl Plane) false left
  have eq₂ := unproject (small (move_room (large_right d) hu ok).self_of_nhds) m d.e b right
  have inj : Function.Injective (fun l => (x l,σ l)) := by
    intro l n h
    by_contra ne
    have sep := ok.2.1 _ _ ne
    rw [(Prod.mk.inj h).1,sub_self,norm_zero] at sep
    exact η.not_ge sep.le
  have eq : I \ K = I \ J := Finset.image_injective inj (eq₂.trans eq₁.symm)
  ext l
  have t := Finset.ext_iff.mp eq l
  simp only [Finset.mem_sdiff] at t
  have := @sj l
  have := @sk l
  tauto

lemma change (ok : admissible r j d x σ o) (hu : u ∈ common r.a j d)
    (ha : ∀ a ∈ A, a.1 ∈ Metric.closedBall u (nearRadius r.a j))
    (col : ∀ a ∈ A, ∀ l ∈ a.2, l < r.a.topBit j+1)
    (reg : regional r j d.p (d.p.wrap u) x σ I J (Swap.End.down d.p A)) :
    alignedChange r j d u x σ I J A := by
  have hw := Volume.Source.common_sub _ _ _ hu
  have norm (w) (h : w ∈ Metric.closedBall d.z d.R) :
      sepDist d.p (d.p.wrap w) (d.p.wrap u) = ‖w-u‖ := by
    rw [d.p.sep_wrap,d.p.sep_symm]
    exact Rec.short_sep (by linarith [close_pair d.left h hw,d.p.pos])
  have placed : fitsAt d.p u (base σ x J ∪ A) := by
    intro a ma
    rcases Finset.mem_union.mp ma with old|new
    · exact small (move_room d.left hu ok).self_of_nhds a (base_sub σ x J old)
    exact small (deep_room d.left hu ha) a new
  have ready := inj placed
  obtain ⟨sub,old,new,_,sep,dis⟩ := reg
  refine ⟨sub,?_,?_,fun a m l hl => Nat.lt_succ_iff.mp (col a m l hl),
    fun a m => depth_sample hu (ha a m),?_,?_⟩
  · intro l hl
    rw [← norm _ (ok.1 l),Far.sep_site (d.p.wrap_spec _).1]
    exact old _ hl
  · intro a m
    rw [← norm _ (depth_sample hu (ha a m))]
    exact new (Swap.End.rep d.p a) (Finset.mem_image_of_mem _ m)
  · rw [← base_down,← Swap.End.down_union] at sep
    intro a ma c mc ne
    have h := sep (Swap.End.rep d.p a) (Finset.mem_image_of_mem _ ma)
      (Swap.End.rep d.p c) (Finset.mem_image_of_mem _ mc) (fun e => ne (ready.pairs ma mc e))
    change r.a.η < sepDist d.p (d.p.wrap a.1) (d.p.wrap c.1) at h
    rw [d.p.sep_wrap] at h
    exact h.trans_le (d.p.sep_le_norm ..)
  rw [← base_down] at dis
  exact Finset.disjoint_left.mpr fun a h m => Finset.disjoint_left.mp dis
    (Finset.mem_image_of_mem (Swap.End.rep d.p) h) (Finset.mem_image_of_mem (Swap.End.rep d.p) m)

lemma left_sample (p : Period) {n : ℕ} (v : Sample n) :
    cloud (Samples.project p (IsometryEquiv.refl Plane) v) = Swap.End.down p (cloud v) := by
  rw [Samples.project_cloud,← project]
  rfl

end Orient.Evo.Volume.Aligned
