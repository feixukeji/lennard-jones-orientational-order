import Order.ChartWindow
import Order.PinSpokes

noncomputable section
open LJ LJ.Local Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete

lemma extended_zone {a : Params} {i : ℕ} (hr : LargeR a) :
    (↑(extend (patch (a.R i) true)) : Set Lattice) ⊆ {x | ringZone (a.R i) x} := by
  intro v m
  rcases mem_union.mp m with h|h
  · exact patch_zone hr h
  obtain ⟨⟨w,k⟩,g,rfl⟩ := mem_image.mp h
  exact zone_spoke hr (mem_product.mp g).1 k

theorem missing_chart : Uniform D fun r B =>
    ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧ ∃ N, Hierarchy p (step r j) (active r j p X) N ∧
      ∃ u ∈ allRings r j p X N, ¬vacant r j p X u ∧ ¬commonChart r j p X u.1 u.2 ∧
      let γ := precision r.a
      let b := B.encode γ j p X
      ∃ Q, OnPiece B r γ j p b Q ∧
        bandError r j p (b.placed p (∫ z, z ∂Q)) u < 20*r.a.geometryBound*r.a.c₂ := by
  obtain ⟨C,hc,rig⟩ := Fibre.Mesh.square_rigidity rigidity
  intro w
  filter_upwards [window_failure (readConstant C) (readConstant_pos C) w,
    Fibre.context Rigid.charts w,large_R w,strip_positive w,Vib.free_uniform w,
    Vib.Pinned.analytic_precision w] with a fail ctxt large strip free tol
  intro num v cold U hu j inp bad
  obtain ⟨p,X,hx,N,net,u,mem,dense,low,gap⟩ := fail num v cold U hu j inp bad
  refine ⟨p,X,hx,N,net,u,mem,dense,?_,low⟩
  intro chart
  have ct := ctxt num v cold U hu j (free num v cold U hu j inp).2
  have big : 1024 ≤ a.R u.1 := by
    exact_mod_cast (show (1024:ℝ) ≤ a.R u.1 by linarith only [(large u.1).2])
  obtain ⟨P,ring,anch,inj,A,ha,θ,bound⟩ := chart_estimate hc rig ct hx (in_rings.mp mem).1
    (centre_fixed hx net mem) big (tol.trans (by norm_num)) (strip num u.1) chart
  obtain ⟨m,hm,μ,onP,lt⟩ := gap P ring anch (inj.mono (extended_zone large)) A ha θ
  exact (bound m hm μ onP).not_gt lt

end Orient.Rec
