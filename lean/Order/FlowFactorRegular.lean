import Order.FlowFactorDefs

/-! Regularity on the labelled chart. At a zero of the coefficient the
eighth-order bound is zero, while continuity uses the uniform nearby bound. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow.Factor
open Concrete Swap.Jet Thin SectorSpace

variable {r : Run} {j k : ℕ} {p : Period} {z : Plane} {t K : ℝ} {C D A : Cloud}
  {x y : Args k} {σ : Fin k → Bits} {I : Finset (Fin k)} {i : Index}

lemma coeff_regular (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (ok : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (f : r.labels j C)
    (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1) (A : Cloud) :
    Action.RegularAt (C ∪ D) 7 (r.coeff j p z t C D f.val A) K := by
  refine Action.regular_of_next (Action.coeff_reads f A D z t p) ?_
  filter_upwards [h.nearby ok dis hz f A ht ht false η] with u hu
  have jet := hu.1
  rw [show Action.price false t t = 1 from rfl,mul_one] at jet
  exact jet

lemma pull_chart {G : Fun} (η : 0 < r.a.η) (hx : x ∈ domain r p k)
    (ok : r.sectorOK j p C) (read : Action.Reads C G) (reg : Action.RegularAt C 7 G K) :
    SectorPartials.Data K x 7 (G ∘ SectorPartials.record p x) := by
  refine SectorPartials.pull _ (SectorPartials.record_cont p x).continuousAt (record_self p x) ?_
    (words_large ok η read reg (SectorPartials.cloud p (fun _ => ∅) x))
  intro a
  exact ⟨(p.wrap (x a.1),a.2),⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ a.1),rfl⟩,
    SectorPartials.record_line (SectorPartials.distinct η hx) a⟩

private lemma coeff_data (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hx : x ∈ domain r p k) (hy : y ∈ domain r p k) (col : coloured r j σ)
    (sub : C ∪ D ⊆ SectorPartials.cloud p σ x) (dis : Disjoint C D)
    (f : r.labels j C) (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1) (A : Cloud) :
    SectorPartials.Data K y 7 (r.coeff j p z t C D f.val A ∘ SectorPartials.record p x) := by
  have ix := SectorPartials.distinct η hx
  have iy := SectorPartials.distinct η hy
  let u := SectorPartials.record p x y
  have ready : Ready p (C ∪ D) u := (record_ready ix iy σ).sub sub
  let V := Run.move p u C
  let W := Run.move p u D
  have e : Run.move p u (C ∪ D) = V ∪ W := Finset.image_union ..
  have ok : r.sectorOK j p (V ∪ W) := by
    have incl : Run.move p u (C ∪ D) ⊆ Run.move p u (SectorPartials.cloud p σ x) :=
      Finset.image_mono _ sub
    rw [e,show Run.move p u (SectorPartials.cloud p σ x) = SectorPartials.cloud p σ y from
      SectorPartials.record_move ix σ y] at incl
    exact Swap.sector_sub (SectorPartials.cloud_valid hy col) incl
  let lab : r.labels j V := ⟨_,label_ready (ready.sub Finset.subset_union_left) f⟩
  let G := r.coeff j p z t V W lab.val A
  have read : Action.Reads (V ∪ W) G := Action.coeff_reads lab A W z t p
  have eq : r.coeff j p z t C D f.val A ∘ SectorPartials.record p x =
      G ∘ SectorPartials.record p y := by
    rw [Action.coeff_rebase ready f]
    funext v
    refine read _ _ ?_
    have link := record_chain ix iy sub v
    rw [e] at link
    exact link
  rw [eq]
  exact pull_chart η hy ok read (coeff_regular h η ok (ready.disjoint dis) lab hz ht A)

lemma coeff_smooth (h : Action.coefficientControl r j p K) (kn : 1 ≤ K)
    (η : 0 < r.a.η) (hx : x ∈ domain r p k) (col : coloured r j σ)
    (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1) (fit : fits r j (sites p σ x I) i) (A : Cloud) :
    ContDiffOn ℝ 7 (coeffAt r j p t x σ i z A I) (domain r p k) := by
  let Y := sites p σ x I
  let f : r.labels j (Y \ i.1) := ⟨_,fit.2⟩
  have sub : Y \ i.1 ∪ i.1 ⊆ SectorPartials.cloud p σ x := by
    rw [Finset.sdiff_union_of_subset fit.1]
    exact sites_sub ..
  have eq : coeffAt r j p t x σ i z A I =
      r.coeff j p z t (Y \ i.1) i.1 f.val A ∘ SectorPartials.record p x :=
    funext fun _ => ite_eq_left fit
  rw [eq]
  exact (SectorPartials.to_bound (domain_open r p k) (zero_le_one.trans kn)
    (fun y hy => coeff_data h η hx hy col sub Finset.sdiff_disjoint f hz ht A)).1

lemma fit_of_active (active : coeffAt r j p t x σ i z A I x ≠ 0) :
    fits r j (sites p σ x I) i := by
  by_contra off
  exact active (ite_eq_right off)

lemma coeff_pos (h : Action.coefficientControl r j p K) (hx : x ∈ domain r p k)
    (col : coloured r j σ) (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (active : coeffAt r j p t x σ i z A I x ≠ 0) : 0 < coeffAt r j p t x σ i z A I x := by
  have fit := fit_of_active active
  have ok : r.sectorOK j p (sites p σ x I \ i.1 ∪ i.1) := by
    rw [Finset.sdiff_union_of_subset fit.1]
    exact sites_ok hx col I
  refine lt_of_le_of_ne ?_ active.symm
  simp only [coeffAt,ite_eq_left fit,record_self]
  exact (h _ _ ok Finset.sdiff_disjoint z hz ⟨_,fit.2⟩ A t ht).1

end Orient.Evo.Flow.Factor
