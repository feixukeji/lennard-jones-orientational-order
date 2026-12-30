import Order.DriveItem
import Order.SlotNorm
import Order.ListPrices
import Order.ObservedRoots
import Order.SeriesVector

/-! Sum over the roots that can see the observation patch. The sum of
the squared forces is taken over the entire patch before integration;
the graph law need not be translation invariant. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl Block

variable {b : Record} {p : Period} {y : b.Space} {l q c C t H A : ℝ}
    {G : Net b p y l q} {m n M N k : ℕ} {I : Finset (TestIndex b m)}
    {a : Params} {U : Correction} {F : b.Space → ℝ}
    {D : Finset Lattice} {s : G.Sites} {f : Lattice → Fin N}
    {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}

lemma drive_restrict (mar : Margin a l) (reg : Regular a.η H U)
    (openP : G.openAt s M) (sub : D ⊆ ball M) (read : G.Reads D s f E)
    (k : ℕ) (z : InputVec b) (i : Index D) :
    G.itemDrive a U k (G.core (listRadius a) k) z (E (Block.coord D f i)) =
      G.itemDrive a U k (G.observedRoots s M (listRadius a) k) z (E (Block.coord D f i)) := by
  let v := (Block.slot D i).1
  let w := E (Block.coord D f i)
  have hv : v ∈ D := slot_mem _ _
  obtain ⟨j,_,mapped⟩ := mem_image.mp (openP.2 v (sub hv))
  have single : singleSite j w := (read_single read hv mapped (Block.slot D i).2).1
  rw [itemDrive,itemDrive,smul_apply,smul_apply,_root_.sum_apply,_root_.sum_apply]
  congr 1
  symm
  refine sum_subset (filter_subset _ _) fun r hr miss => ?_
  have off (d : Lattice) (hd : d ∈ Mod.listSites (listRadius a) k) :
      G.sampleMap false r d w = 0 := by
    have outside (u) (hu : u ∈ Mod.listSites (listRadius a) k) :
        move G.frame u r ∉ G.atFree j := by
      intro h
      have eq := mem_singleton.mp (mem_product.mp h).1
      exact miss (mem_filter.mpr ⟨hr,u,hu,v,sub hv,eq.trans mapped⟩)
    have zero := outside 0 (mem_insert_self ..)
    rw [move_zero] at zero
    exact G.sample_off single (by
      intro h
      rcases mem_union.mp h with mem|mem
      · exact zero mem
      obtain ⟨a,ha,e⟩ := mem_image.mp mem
      exact outside d hd (by rwa [← e,Equiv.apply_symm_apply]))
  have same (u : ℝ) : G.itemAt a U k r (z+u • w) = G.itemAt a U k r z := by
    obtain ⟨_,i,L,eq,agree⟩ := G.relative_item a U k r
    rw [eq,Function.comp_apply,Function.comp_apply]
    apply Mod.remainder_agree
    intro d hd
    rw [agree _ _ hd,agree _ _ hd,map_add,map_smul,off _ hd,smul_zero,add_zero]
  have h := Mod.Line.along ((G.itemAt_smooth mar reg k r).contDiffAt (x := z)) w
  exact h.first.unique ((hasDerivAt_const (0:ℝ) (G.itemAt a U k r z)).congr_of_eventuallyEq
    (.of_forall same))

set_option maxHeartbeats 1000000 in
theorem force_patch (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (mar : Margin a l)
    (reg : Regular a.η H U) (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (ha : 1 ≤ A) (hb : 5 ≤ listRadius a) (hm : 0 < M) (upper : G.distance s ≤ A*M)
    (openP : G.openAt s M) (sub : D ⊆ ball M) (read : G.Reads D s f E)
    (k : ℕ) (hess : ∀ {L : ℕ} (i : Vib.Sites L) (u v : Field L),
      ∃ d ∈ Mod.listSites (listRadius a) k,
        |Mod.D₂ (Mod.item a U l k i) u v v| ≤ (1/15:ℝ)^k*‖relative i v d‖^2) :
    ∃ g, Budget (probability (P.energy t)) g
        (seriesPrice c A (listRadius a) * M^2 * ((k:ℝ)+1)^2 * (1/50:ℝ)^k) ∧
      ∀ z, normSq (fun i => G.itemDrive a U k (G.core (listRadius a) k) z
        (E (Block.coord D f i))) ≤ g z := by
  let B := listRadius a
  let J := G.observedRoots s M B k
  have bp : 0 ≤ B := by unfold B; linarith only [hb]
  have atlas (r) (hr : r ∈ J) :=
    G.core_room hl hq tc fixed pin hb (mem_filter.mp hr).1
  choose! R pay large using fun r hr => list_moment bound hc hC P ht
    (by positivity : 0 ≤ B*2^k) r (atlas r hr) 1
  have total := Budget.sum (s := J) (fun r hr => (pay r hr).mono (moment_price hc hb k))
  let K := 96*((1/15:ℝ)^k)^2*(Mod.listSites B k).card
  have kn : 0 ≤ K := by unfold K; positivity
  refine ⟨_,(total.mul kn).mono ?_,fun z => ?_⟩
  · rw [sum_const,nsmul_eq_mul]
    exact list_price hc hb k M (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Mod.list_count bp k)
      (G.observed_count hl hq card pin ha hb hm s upper k)
  simp_rw [drive_restrict mar reg openP sub read]
  have nn : 0 ≤ ∑ r ∈ J, R r z := sum_nonneg fun r hr => (large r hr z).1.le
  exact slot_norm (reads_inj openP sub read) E (G.itemDrive a U k J z)
    (mul_nonneg kn nn) (fun w => G.drive_squared mar reg (by positivity : 0 ≤ (1/15:ℝ)^k)
      hess J z w (fun r => R r z) (fun r hr => large r hr z))

end Orient.Vib.Pinned.Net
