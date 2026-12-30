import Order.TileScale

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma positive_active (hl : 0 < l) (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (card : (b.placed p y).card = b.fixed+b.free)
    (s : G.Sites) (pos : 0 < G.distance s) : s.1 ∈ G.ext.active := by
  cases h : G.label s.1 with
  | inl j =>
    have mem : p.wrap (b.pin j) ∈ b.K := by
      rw [fixed]
      exact mem_image_of_mem _ (mem_univ j)
    have bound : G.distance s ≤ sepDist p (G.ext.layout.lift s.1) (p.wrap (b.pin j))/l :=
      div_le_div_of_nonneg_right
        (ciInf_le (Finite.bddBelow_range _) (⟨_,mem⟩ : ↥b.K)) hl.le
    rw [G.label_dist,h,show b.pos y (.inl j) = b.pin j from rfl,
      ← p.sep_wrap,p.wrap_eq (p.wrap_spec _).1,p.sep_self,zero_div] at bound
    exact (pos.not_ge bound).elim
  | inr j =>
    exact mem_image.mpr ⟨j,mem_univ _,G.label_injective ((G.label_map card j).trans h.symm)⟩

lemma distance_gap (hl : 0 < l) (pin : b.K.Nonempty) (s : G.Sites) (v : Lattice) :
    |G.distance (move G.frame v s)-G.distance s| ≤ 2*hex v := by
  obtain ⟨z,hz⟩ := pin
  let : Nonempty ↥b.K := ⟨⟨z,hz⟩⟩
  have depth_le (x y : Plane) :
      depth p b.K l x - depth p b.K l y ≤ sepDist p x y / l := by
    rw [sub_le_iff_le_add']
    unfold depth
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hl.le
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun i => sub_le_iff_le_add.mpr ?_
    rw [add_comm]
    exact (ciInf_le (Finite.bddBelow_range _) i).trans (p.sep_triangle x y i.val)
  have travel := (div_le_iff₀ hl).mpr (move_dist G.frame hl s v)
  unfold distance
  refine abs_sub_le_iff.mpr ⟨(depth_le _ _).trans ?_,(depth_le _ _).trans travel⟩
  rw [p.sep_symm]
  exact travel

lemma depth_chart (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    {s : G.Sites} {N : ℕ} (hn : 1 ≤ N) (hd : 50*N ≤ G.distance s) :
    G.chartAt s N := by
  refine G.chart_of_room hl hq tc fixed pin (r := N) (by exact_mod_cast hn) le_rfl ?_
  intro z hz
  have bound : G.distance s ≤ sepDist p (G.ext.layout.lift s.1) z / l :=
    div_le_div_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) (⟨z,hz⟩ : ↥b.K)) hl.le
  exact (le_div_iff₀ hl).mp (hd.trans bound)

end Orient.Vib.Pinned.Net
