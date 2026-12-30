import Order.PrelimJetsCount
import Order.PrelimJetsSum
import Orient.Swap.Loc.Locality

/-! Reindex the preliminary selection on a fixed sector. The derivative
directions still come from the original cloud, before truncating colours. -/
noncomputable section
open LJ LJ.Local Finset Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.Prelim
open Concrete

variable {a : Params} {U : Correction} {i d : ℕ} {p : Period} {z : Plane}
  {Y : Cloud}

lemma kept_sector (a : Params) (U : Correction) (i : ℕ) (sep : separated p a.η Y)
    (dom : ∀ x ∈ Y, x.1 ∈ p.domain) :
    (run a U).sectorOK i p (keepBits (a.topBit i) Y) := by
  refine ⟨keep_sep sep _,fun x hx => ⟨keep_domain dom _ x hx,?_⟩⟩
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact fun _ hk => (mem_filter.mp hk).2

private lemma relative (weights : weightJets a U i d p) (hy : (run a U).sectorOK i p Y)
    (z : Plane) (b : OutputIndex (run a U) i Y) (X : Cloud) :
    RelativeCut X (a.R i) d (value a U i p z Y b) := by
  have eq := sdiff_union_of_subset (mem_powerset.mp b.1.property)
  refine weights z (Y \ b.1.val) b.1.val ?_ sdiff_disjoint ?_ b.2 true true X
  · rw [eq]
    exact hy.1
  rw [eq]
  exact fun x hx => (hy.2 x hx).1

private lemma expand (a : Params) (U : Correction) (i : ℕ) (p : Period) (z : Plane) (Y : Cloud) :
    ∃ S : Finset (OutputIndex (run a U) i Y), ∀ u, Ready p Y u →
      total a (run a U).spacing i p z (Run.move p u Y) =
        ∑ b ∈ S, value a U i p z Y b u := by
  let r := run a U
  let lab (A : Cloud) : Fintype ↥(r.labels i A) :=
    @Fintype.ofFinite _ (finite_labels a i A)
  let fam (A : Y.powerset) : Fintype ↥(r.labels i (Y \ A.val)) := lab _
  refine ⟨(univ : Finset (Σ A : Y.powerset, r.labels i (Y \ A.val))),fun u hu => ?_⟩
  rw [moved_total a U i z hu,Fintype.sum_sigma]
  rw [← sum_attach Y.powerset,attach_eq_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [tsum_fintype]
  rfl

theorem at_level (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (sc : SpokeScale (wider a)) (wide : SpokeScale (wider (wider a)))
    (hl : (run a U).spacing i ∈ Set.Ioc (0:ℝ) (K₀ a))
    (weights : weightJets a U i d p) (hy : (run a U).sectorOK i p Y)
    (loss_le : ∀ x ∈ Set.Icc (0:ℝ) 1, loss (a.R i) d x * x ≤ (a.R i:ℝ)^degree d)
    (z : Plane) (X : Cloud) :
    Bound X 8 (fun u => total a (run a U).spacing i p z (Run.move p u Y))
      ((a.R i:ℝ)^(6+degree d)) := by
  obtain ⟨S,eq⟩ := expand a U i p z Y
  let g := value a U i p z Y
  let T := S.filter fun b => 0 < g b id
  have cnt : T.card ≤ (a.R i)^6 :=
    count (z := z) rs n v sc wide hl hy T (fun _ h => (mem_filter.mp h).2)
  have b := sparse_sum (X := X) S g (Nat.cast_nonneg _) loss_le
    (fun b _ => relative weights hy z b X) (by exact_mod_cast cnt)
  refine b.congr ?_
  filter_upwards [separation_near v.2.2.1 hy.1] with u hu
  exact (eq u hu.1).symm

end Orient.Swap.Jet.Prelim
