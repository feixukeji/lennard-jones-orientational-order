import Order.OldTestJetsRegions

noncomputable section
open LJ LJ.Local Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

private def ProductRule (R : ℝ) (d D : ℕ) := ∀ {ι : Type} (I : Finset ι)
    (X : Cloud) (g : ι → Fun), I.card ≤ R^4 →
    (∀ i ∈ I, TwoCuts X R d (g i)) → TwoCuts X R D (fun u => ∏ i ∈ I, g i u)

private lemma products (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop, ProductRule R d D :=
  both_jets d 4

private lemma list_product {R : ℕ} {d D : ℕ} {X : Cloud} (rule : ProductRule R d D)
    {ι : Type} (L : List ι) (g : ι → Fun) (count : L.length ≤ R^4)
    (h : ∀ i ∈ L, TwoCuts X R d (g i)) :
    TwoCuts X R D (fun u => (L.map fun i => g i u).prod) := by
  have eq (u) : (L.map fun i => g i u).prod = ∏ i : Fin L.length, g (L.get i) u := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod ((congrArg (List.map fun i => g i u) (List.ofFn_get L)).symm.trans
      List.map_ofFn)
  simp_rw [eq]
  exact rule Finset.univ X (fun i => g (L.get i))
    (by rw [Finset.card_univ,Fintype.card_fin]; exact_mod_cast count)
    (fun i _ => h _ (List.get_mem _ _))

variable {a : Params} {j d : ℕ} {l : ℝ} {X : Cloud} {Z W : Map → Patch}

def Differences (a : Params) (j : ℕ) (X : Cloud) (d : ℕ) (Z W : Map → Patch) :=
  ∀ i ∈ extend (patch (a.R j) true), V X (a.R j) d (fun u => (Z u-W u) i)

private lemma disp_rule {m n : ℕ} (s : Scale a j l) (arg : Differences a j X d Z W)
    (cap' : CapRule (a.R j) d m) (prod : ProductRule (a.R j) m n) :
    TwoCuts X (a.R j) n (fun u => ∏ v ∈ extend (patch (a.R j) true),
      cap (a.C₁*a.lam*(a.R j:ℝ)^(1/8:ℝ)) ‖(Z u-W u) v‖) := by
  refine prod _ X (fun i u => cap _ ‖(Z u-W u) i‖)
    (by exact_mod_cast (region_counts s.big).1) ?_
  exact fun i hi => cap' X _ (arg i hi) _ (s.factor s.one le_rfl)

private def edgeTest (a : Params) (j : ℕ) (g : Patch) (vi : Lattice × Fin 6) :=
  let v := vi.1
  let w := v+eu vi.2
  let u := v+eu (vi.2+1)
  if ∃ y ∈ ({v,w,u} : Finset Lattice), 9*a.R j ≤ 10*rad y ∧ 10*rad y ≤ 61*a.R j then
    cap (a.c₁*a.τ) ‖g v-g w‖ else 1

private lemma edge_rule {m n : ℕ} (s : Scale a j l) (arg : Differences a j X d Z W)
    (cap' : CapRule (a.R j) (d+1) m) (prod : ProductRule (a.R j) m n) :
    TwoCuts X (a.R j) n (fun u => ∏ vi ∈ faces (patch (a.R j) true),
      edgeTest a j (Z u-W u) vi) := by
  refine prod _ X (fun i u => edgeTest a j (Z u-W u) i)
    (by exact_mod_cast (region_counts s.big).2.2) ?_
  intro vi hi
  have mv := (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
  have mw := (Finset.mem_filter.mp hi).2.1
  have r : 2 ≤ (a.R j:ℝ) := by linarith only [s.hr]
  unfold edgeTest
  dsimp only
  split_ifs
  · exact cap' X _ ((arg _ (in_extended mv)).sub (arg _ (in_extended mw)) r) _
      (WidthOK.simple r ⟨s.edge.1,s.edge.2.trans s.one⟩)
  exact fixed_cuts X s.one m ⟨zero_le_one,le_rfl⟩

private lemma rect_rule {m n e : ℕ} (s : Scale a j l) (arg : Differences a j X d Z W)
    (cap' : CapRule (a.R j) d m) (prod : ProductRule (a.R j) m n)
    (outer : ProductRule (a.R j) n e) :
    TwoCuts X (a.R j) e (fun u => ∏ k ∈ Finset.Icc 1 (last a j),
      ((rectangles a (a.R j) k).map fun D =>
        cap (a.C₁*a.lam*((a.R j:ℝ)/mesh a (a.R j) k)^(1/8:ℝ)) ‖mean D (Z u-W u)‖).prod) := by
  let g := fun k D u => cap (a.C₁*a.lam*((a.R j:ℝ)/mesh a (a.R j) k)^(1/8:ℝ))
    ‖mean D (Z u-W u)‖
  refine outer _ X (fun k u => ((rectangles a (a.R j) k).map fun D => g k D u).prod) ?_ ?_
  · rw [Nat.card_Icc]
    have b : last a j + 1 - 1 ≤ a.R j := by have := s.levels; omega
    exact (Nat.cast_le.mpr b).trans (le_self_pow₀ s.one (by decide))
  intro k hk
  have h := (Finset.mem_Icc.mp hk).1
  refine list_product prod _ (g k) (rectangle_count a s.big h) ?_
  intro D hd
  have sub := (Rec.strip_members h (s.mesh_pos k hk) hd).1
  exact cap' X _ (V.mean (F := fun u => Z u-W u) s.one
    (fun i hi => arg i (in_extended (sub hi)))) _ (s.rect hk)

private def margins (a : Params) (j : ℕ) (Z : Map → Patch) (v : Lattice) (k : ℕ) (u : Map) :=
  ((lengths (Z u) v k).map fun t => rise 1 2 ((a.R j:ℝ)*(1-√(2^k)*t/a.b))).prod

private lemma margin_rule (w : Window) :
    ∃ e : ℕ, ∀ᶠ a in table w, ∀ j l p z Y C M f F, Data a j l p z Y C M f F →
      ∀ X, let Z := shiftedPatch p M (extend (patch (a.R j) true)) F
      TwoCuts X (a.R j) e (fun u => ∏ v ∈ (patch (a.R j) true).filter
        (fun v => 2*a.R j ≤ rad v ∧ 4*rad v ≤ 23*a.R j),
        ∏ k ∈ Finset.range (a.topBit j+1), margins a j Z v k u) := by
  obtain ⟨m,c⟩ := contrast_jets 2
  obtain ⟨n,prod⟩ := products m
  obtain ⟨e,outer⟩ := products n
  refine ⟨e,?_⟩
  filter_upwards [large_radius w (c.and (prod.and outer))] with a rules
  intro j l p z Y C M f F h X Z
  obtain ⟨cut,inner,all⟩ := rules h.num j
  refine all _ X (fun v u => ∏ k ∈ Finset.range (a.topBit j+1), margins a j Z v k u) ?_ ?_
  · exact_mod_cast (Finset.card_filter_le ..).trans (region_counts h.big).2.1
  intro v hv
  obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp hv
  have count := bit_count (a := a) (j := j) h.one
  refine inner _ X (margins a j Z v) ?_ ?_
  · rw [Finset.card_range]
    exact (Nat.cast_le.mpr (count.1.trans count.2)).trans (le_self_pow₀ h.one (by decide))
  intro k hk
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have high : (a.R j:ℝ) ≤ (a.R j:ℝ)^2 := le_self_pow₀ h.one (by decide)
  have two : (2:ℝ)^k ≤ a.R j := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans count.2
  have b := (cut X _ (field_coord h X) k (two.trans high) a.b
    ((inv_anti₀ (zero_lt_one.trans_le h.one) high).trans h.b.1)
    (h.b.2.trans (h.one.trans high)) v).2
  refine b.congr (.of_forall fun u => ?_)
  change margins a j (relativeField a j p M z F) v k u = margins a j Z v k u
  rw [margins,margins,← lengths_eq h.toScale lo hi le]

theorem regular_jets (w : Window) (d : ℕ) :
    ∃ D : ℕ, ∀ᶠ a in table w, ∀ j l p z Y C M f F, Data a j l p z Y C M f F →
      ∀ X W, let Z := shiftedPatch p M (extend (patch (a.R j) true)) F
      Differences a j X d Z W →
      RelativeCut X (a.R j) D (fun u => regularity a j (Z u) (W u)) := by
  obtain ⟨m,cap'⟩ := cap_jets d
  obtain ⟨n,prod⟩ := products m
  obtain ⟨e,outer⟩ := products n
  obtain ⟨b,edge⟩ := cap_jets (d+1)
  obtain ⟨k,faces'⟩ := products b
  obtain ⟨t,margin⟩ := margin_rule w
  refine ⟨8+(8+(8+n+k)+t)+e,?_⟩
  filter_upwards [large_radius w (cap'.and (prod.and (outer.and (edge.and faces')))),margin]
    with a rules marg
  intro j l p z Y C M f F h X W Z arg
  obtain ⟨c,i,o,ce,ie⟩ := rules h.num j
  have r : 2 ≤ (a.R j:ℝ) := by linarith only [h.hr]
  have d₁ := (disp_rule h.toScale arg c i).1
  have d₂ := (edge_rule h.toScale arg ce ie).1
  have d₃ := (marg j l p z Y C M f F h X).1
  have d₄ := (rect_rule h.toScale arg c i o).1
  exact ((d₁.mul r d₂).mul r d₃).mul r d₄

end Orient.Swap.Jet.OldTest
