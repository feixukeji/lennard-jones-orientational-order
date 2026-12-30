import Order.ListReindex
import Order.ActiveChart
import Order.NetLabels
import Order.Unshield

noncomputable section
open LJ hiding phi
open Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y x : b.Space} {l q L t : ℝ} {a : Params}
  {U : Correction} {v : b.Label → b.Label → Lattice} (G : Net b p y l q)

theorem true_item (hl : 0 < l) (mar : Margin a (l/2)) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) (hq : q ≤ 1/100)
    (hb : 5 ≤ listRadius a) (size : 5 ≤ listRadius a*l)
    (choice : Root.LiftChoice p b y v t) (hr : 8*t ≤ p.L) (reg : Regular a.η L U)
    (card : (b.placed p y).card = b.fixed+b.free) (sy : separated p a.η (b.placed p y))
    (rel : b.rel p a.pairTol y x) (sep : separated p a.η (b.placed p x))
    (cx : (b.placed p x).card = b.fixed+b.free)
    {k : ℕ} (le : 2^k ≤ t) {i : Fin b.free}
    (m : i ∈ interiorSites p b y (listRadius a) l k) (j : Fin 6) :
    let s : G.Sites := (G.ext.map i,j)
    G.item true a U k s (√a.β • (x-y)) =
      Root.contribution p U b y v k (.inr i) +
      fderiv ℝ (G.raw a U k s) 0 (x-y) - Root.contribution p U b x v k (.inr i) := by
  intro s
  let V := offsets (listRadius a*2^k)
  obtain ⟨c,σ,coord⟩ := G.active_chart hl hb tc fixed good hq m j
  let z := G.reference true s
  let D := fun r => G.diff true r s
  have origin : G.ext.layout.lift s.1 = y i := G.ext.positions _
  have base (w) (hw : w ∈ insert 0 V) :
      c.atIndex (σ.σ w) = y i + z w := (coord w hw).1
  have moved (r : b.Space) (w) (hw : w ∈ insert 0 V) :
      Root.displace p b y r (c.atIndex (σ.σ w)) -
        Root.displace p b y r (y i) = z w + D (r-y) w := by
    have root : p.wrap (y i) = p.wrap (G.ext.layout.lift s.1) := by rw [origin]
    rw [G.displaced card r (coord w hw).2,G.displaced card r root,base w hw]
    change _ = _ + G.diff true (r-y) s w
    rw [G.diff_eq]
    change y i + z w + _ - _ = z w +
      (G.lift (r-y) (move G.frame w s).1-G.lift (r-y) s.1)
    abel
  have small : a.pairTol ≤ 1/2 := by linarith only [mar.small]
  have eq (r : b.Space) (relative : b.rel p a.pairTol y r)
      (sp : separated p a.η (b.placed p r)) (count : (b.placed p r).card = b.fixed+b.free) :
      G.raw a U k s (r-y) = Root.contribution p U b r v k (.inr i) := by
    rw [Root.contribution_eq choice hr reg mar.eta.le card relative small sp count k le
      hl hb size i c (LinearIsometryEquiv.refl ℝ Plane)]
    exact reindex_phi U k _ _ _ σ (fun w hw => (moved r w (mem_insert_of_mem hw)).symm)
  have same : b.rel p a.pairTol y y := by
    intro i j w
    simp only [sub_self,norm_zero]
    exact mul_nonneg mar.tol.le (norm_nonneg _)
  have e₀ := eq y same sy card
  rw [sub_self] at e₀
  have mem : s ∈ G.core (listRadius a) k :=
    mem_product.mpr ⟨mem_image_of_mem _ m,mem_univ _⟩
  have apart := (G.core_geometry hl hb tc fixed good hq mem true).2
  rw [G.unshield mar reg k s (x-y) apart,e₀,eq x rel sep cx]
  have inside (w) (hw : w ∈ insert 0 V) :
      c.atIndex (σ.σ w) ∈ lifted b p y := by
    have sz : ‖pt w‖ ≤ listRadius a*2^k := by
      rcases mem_insert.mp hw with rfl|h
      · rw [pt,triPoint_zero,norm_zero]
        have : 0 < listRadius a := by linarith
        positivity
      exact ((offsets_iff _ _).mp h).2
    exact (c.image (a := σ.σ w) (by
      rw [← show pt = triPoint 1 from rfl,σ.comm,LinearIsometryEquiv.norm_map]
      unfold Root.chartSize
      linarith only [sz,norm_nonneg (pt w)])).1.1
  intro w hw v hv
  have bound := Root.displace_bound card rel (inside w hw) (inside v hv)
  rw [sub_sub_sub_comm,← sub_sub_sub_cancel_right (Root.displace p b y x (c.atIndex (σ.σ w)))
      (Root.displace p b y x (c.atIndex (σ.σ v))) (Root.displace p b y x (y i)),
    moved x w hw,moved x v hv,base w hw,base v hv,add_sub_add_left_eq_sub,
    add_sub_add_comm,add_sub_cancel_left] at bound
  exact bound

end Orient.Vib.Pinned.Net
