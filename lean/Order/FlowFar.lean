import Order.FlowFarGerm

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

namespace Far

variable {a : Params} {U : Correction} {j k : ℕ} {p : Period} {z : Plane} {t : ℝ}
  {x : Args k} {σ : Fin k → Bits} {I : Finset (Fin k)} {i : Index} {A X : Cloud}

lemma kept (inj : Function.Injective (p.wrap ∘ x)) (sub : X ⊆ sites p σ x I) :
    ∃ J ⊆ I, sites p σ x J = sites p σ x I \ X ∧ sites p σ x (I \ J) = X := by
  have m : sites p σ x I \ X ∈ (sites p σ x I).powerset :=
    Finset.mem_powerset.mpr Finset.sdiff_subset
  rw [sites,Finset.powerset_image] at m
  obtain ⟨J,hj,e⟩ := Finset.mem_image.mp m
  have le := Finset.mem_powerset.mp hj
  change sites p σ x J = sites p σ x I \ X at e
  refine ⟨J,le,e,?_⟩
  have tags : Function.Injective (fun l => (p.wrap (x l),σ l)) :=
    fun _ _ eq => inj (congrArg Prod.fst eq)
  have diff : sites p σ x (I \ J) = sites p σ x I \ sites p σ x J :=
    Finset.image_sdiff_of_injOn tags.injOn le
  rw [diff,e]
  ext b
  simp only [Finset.mem_sdiff]
  exact ⟨fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩,
    fun h => ⟨sub h,fun out => out.2 h⟩⟩

lemma selected (q : FlowLocal.Data a U j p) (ok : (run a U).sectorOK j p X)
    (active : channel (run a U) j p t z A X i id ≠ 0) :
    fits (run a U) j X i ∧ FlowLocal.Selected a j p z (X \ i.1) A i.2 ∧
      FlowLocal.Near a j p z i.1 := by
  let r := run a U
  have fit : fits r j X i := by
    by_contra h
    exact active (ite_eq_right h)
  let f : r.labels j (X \ i.1) := ⟨_,fit.2⟩
  have on' : r.coeff j p z t (X \ i.1) i.1 f.val A id ≠ 0 := by
    rwa [channel,ite_eq_left fit] at active
  rw [Swap.coeff_id (Swap.sector_sub ok Finset.sdiff_subset) (Swap.sector_sub ok fit.1) f] at on'
  split at on'
  case isFalse => contradiction
  simp only [mul_ne_zero_iff] at on'
  have old : Concrete.old a r.spacing j p (z,X \ i.1,i.2) A ≠ 0 := on'.1.1.1.1.2
  have fill : weight a r.spacing j p (z,X \ i.1,i.2) i.1 false ≠ 0 := on'.1.1.2
  exact ⟨fit,q.selected (show weight a r.spacing j p (z,X \ i.1,i.2) A true ≠ 0 from
    (div_ne_zero_iff.mp old).1),(q.selected fill).near⟩

lemma support (q : FlowLocal.Data a U j p) (hz : z ∈ p.domain)
    (hx : x ∈ SectorSpace.domain (run a U) p k) (col : SectorSpace.coloured (run a U) j σ)
    (active : coeffAt (run a U) j p t x σ i z A I x ≠ 0) :
    ∃ J ⊆ I, sites p σ x (I \ J) = i.1 ∧
      (∀ l ∈ I \ J, sepDist p (x l) z ≤ 2*K₀ a*a.R j) ∧
      (∀ b ∈ A, sepDist p b.1 z ≤ 2*K₀ a*a.R j) ∧
      (∀ b ∈ A, b.1 ∈ p.domain) ∧
      separated p a.η (sites p σ x J ∪ A) ∧ Disjoint (sites p σ x J) A := by
  change channel (run a U) j p t z A (sites p σ x I) i (SectorPartials.record p x x) ≠ 0 at active
  rw [record_self] at active
  obtain ⟨fit,sel,near⟩ := selected q (sites_ok hx col I) active
  obtain ⟨J,sub,eq,del⟩ := kept (σ := σ) (I := I) (SectorPartials.distinct q.valid.2.2.1 hx) fit.1
  refine ⟨J,sub,del,fun l hl => ?_,fun b hb => FlowLocal.close_dist (sel.near b hb),
    fun b hb => sel.ok.dom b (Finset.mem_union_right _ hb),?_,?_⟩
  · have m : (p.wrap (x l),σ l) ∈ i.1 := by
      rw [← del]
      exact Finset.mem_image_of_mem (fun b => (p.wrap (x b),σ b)) hl
    rw [← sep_site hz]
    exact FlowLocal.close_dist (near (p.wrap (x l),σ l) m)
  · rw [eq]; exact sel.ok.sep
  rw [eq]; exact sel.dis

end Far

theorem flow_far (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → let r := run a U
    ∀ z ∈ p.domain, ∀ t ∈ Icc (0:ℝ) 1,
    ∀ k (x : Args k) (σ : Fin k → Bits), x ∈ SectorSpace.domain r p k →
      SectorSpace.coloured r j σ → ∀ i : Index, ∀ A : Cloud,
      ∀ I F : Finset (Fin k), (∀ l ∈ F, outer r j p z x l) →
      let g := coeffAt r j p t x σ i z A
      (∀ B, g (vertex I F B) =ᶠ[𝓝 x] g I) ∧
      (∀ l, outer r j p z x l → ∀ᶠ y in 𝓝 x, ∀ᶠ v in 𝓝 (y l),
        g I (Function.update y l v) = g I y) ∧
      (g I x ≠ 0 → ∃ J ⊆ I, sites p σ x (I \ J) = i.1 ∧
        (∀ l ∈ I \ J, sepDist p (x l) z ≤ 2*K₀ a*a.R j) ∧
        (∀ b ∈ A, sepDist p b.1 z ≤ 2*K₀ a*a.R j) ∧
        (∀ b ∈ A, b.1 ∈ p.domain) ∧
        separated p a.η (sites p σ x J ∪ A) ∧ Disjoint (sites p σ x J) A) := by
  filter_upwards [Swap.local_scale w,Swap.fill_size w,FlowLocal.scales w] with a sc fill size
  intro n v cold U _ j _ sp p hp r z hz t _ k x σ hx col i A I F far g
  have q : FlowLocal.Data a U j p :=
    ⟨n,v,cold,sc,sp,fill n v U j sp,size.1,
      (mul_le_mul_of_nonneg_right size.2 (Nat.cast_nonneg _)).trans hp⟩
  refine ⟨fun B => ?_,fun l hl => Far.replace q hz hx col hl,
    Far.support (I := I) (i := i) (t := t) (A := A) q hz hx col⟩
  refine Far.delete (J := vertex I F B) (I := I) q hz hx col Finset.sdiff_subset fun l hl => far l ?_
  obtain ⟨hI,out⟩ := Finset.mem_sdiff.mp hl
  by_contra h
  exact out (Finset.mem_sdiff.mpr ⟨hI,fun m => h (Finset.mem_sdiff.mp m).1⟩)

end Orient.Evo.Flow
