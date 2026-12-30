import Order.ColourSet
import Order.WallProduct

/-! Sum over the colours that give the same record at the prescribed
positions. Each forced bit pays for the full list of tests at its site
and scale. This argument does not require a positive all-zero weight. -/
noncomputable section
open LJ Real Finset
open scoped Classical ENNReal
namespace Orient.Rec

variable {b : Record} {p : Period} {r : Run} {j : ℕ} {B : Book} {γ : ℝ}
    {x y : b.Space}

lemma paint_member {n : ℕ} (σ : Paint b n) (u : b.Label) :
    (p.wrap (b.pos x u),colourAt σ u) ∈ paintRecord b p x σ :=
  mem_image_of_mem (fun i => (p.wrap (b.pos x i),colourAt σ i)) (mem_univ u)

lemma paint_points {n : ℕ} (σ : Paint b n) :
    (points (paintRecord b p x σ)).val = (points (b.placed p x)).val := by
  rw [← paint_zero (p := p) σ x]
  ext z
  simp [points]

lemma excluded (walls : DeepWalls B r γ j p b y)
    {σ : Paint b (r.a.topBit j+1)} (hσ : σ ∈ colours B r γ j p b x)
    {i : Fin b.free} {k : ℕ} (hd : deep r j p b y i k) : k ∉ colourAt σ (Sum.inr i) := by
  obtain ⟨adm,eq⟩ := (mem_filter.mp hσ).2
  exact (walls i k hd _ adm x eq).2.1 _ (paint_member (p := p) (x := x) σ (Sum.inr i)) rfl

set_option maxHeartbeats 950000 in
theorem deep_factors (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (gates : Gates r j) (hp : r.a.minL j ≤ p.L) (he : 0 < r.a.η)
    (walls : DeepWalls B r γ j p b y) (mem : x ∈ B.piece r γ j p b) :
    let L := B.walls r j p b y
    (∀ i : Fin L.length, L.get i x ≠ ⊤) ∧
    (∑ σ ∈ colours B r γ j p b x,
      r.bits j p (paintRecord b p x σ) (paintRecord b p x σ)) ≤
        exp (-(∑ i : Fin L.length, (L.get i x).toReal)) := by
  intro L
  obtain ⟨inj,sep,fill⟩ := colour_geometry enc lo hi he mem
  obtain ⟨Z,hZ,eZ⟩ := mem
  obtain ⟨σ,hσ,rfl⟩ := fill Z hZ eZ
  let Y := b.placed p x
  let X := paintRecord b p x σ
  let t := fun i : b.Label × Fin (r.a.topBit j+1) =>
    r.gate p Y (p.wrap (b.pos x i.1)) i.2.val * (1-r.survival p Y (p.wrap (b.pos x i.1)) i.2.val)
  have ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1 := (record_law gates hp he inj sep σ).1
  have hz (τ) (hτ : τ ∈ colours B r γ j p b x) (u) (hu : u ∈ zeros r j p b y) :
      τ u = false := by
    obtain ⟨⟨i,k⟩,m,rfl⟩ := mem_image.mp hu
    apply Bool.eq_false_iff.mpr
    intro onBit
    exact excluded walls hτ (mem_filter.mp m).2
      (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,onBit⟩,rfl⟩)
  have summed : (∑ τ ∈ colours B r γ j p b x, r.bits j p (paintRecord b p x τ)
      (paintRecord b p x τ)) ≤ ∏ u ∈ zeros r j p b y, (1-t u) := by
    refine le_trans (le_of_eq ?_) (forced_bits ht hz)
    exact sum_congr rfl fun τ _ => (record_law gates hp he inj sep τ).2
  have okX : r.sectorOK j p X := ⟨hZ.2.2.2.2,hZ.2.2.2.1⟩
  have okY : r.sectorOK j p Y := by
    refine ⟨sep,?_⟩
    rw [show Y = _ from Record.placed_eq (b := b) p x]
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact ⟨(p.wrap_spec (b.pos x u)).1,fun _ v => (notMem_empty _ v).elim⟩
  have g := gates p hp X okX
  have perm (i k) (hd : deep r j p b y i k) := walls i k hd X hZ x eZ
  have atom (i : Fin b.free) : (p.wrap (x i),colourAt σ (Sum.inr i)) ∈ X :=
    paint_member σ (Sum.inr i)
  have factors (i) (k : Fin (r.a.topBit j+1)) (hd : deep r j p b y i k.val) :
      1-t (Sum.inr i,k) = ((B.tests j p b i k.val).map (fun f => wallWeight (f x))).prod := by
    obtain ⟨gate,surv⟩ := g.2.1 Y okY (paint_points σ) _ (atom i) k.val hd.1
    obtain ⟨one,_,matchList⟩ := perm i _ hd
    change 1-r.gate p Y (p.wrap (x i)) k.val*(1-r.survival p Y (p.wrap (x i)) k.val) = _
    dsimp only at gate surv one matchList
    rw [← gate,← surv,one,one_mul,sub_sub_cancel,Run.survival]
    simpa only [List.map_map,Function.comp_def] using (matchList.map wallWeight).prod_eq.symm
  have safe (i) (k : Fin (r.a.topBit j+1)) (hd : deep r j p b y i k.val)
      (f) (hf : f ∈ B.tests j p b i k.val) : f x < 1 := by
    obtain ⟨one,_,matchList⟩ := perm i _ hd
    exact (g.2.2.1 _ (atom i) k.val hd.1).2.2.2.1 one (excluded walls hσ hd) hZ.2.2.1 _
      (matchList.mem_iff.mp (List.mem_map.mpr ⟨f,hf,rfl⟩))
  obtain ⟨finite,eq⟩ := wall_product (B := B) (r := r) (j := j) (p := p) (y := y) (x := x)
    t factors safe
  exact ⟨finite,summed.trans_eq eq⟩

end Orient.Rec
