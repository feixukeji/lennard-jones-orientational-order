import Order.SeamMasks
import Orient.Rec.Period

noncomputable section
open LJ LJ.Local Set Real MeasureTheory
open scoped Classical
namespace Orient.Swap.End
open Concrete

def prior (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  ∑ i ∈ Finset.range j, r.exitRate i p X

private lemma intensity_mixed {a : Params} {U : Correction} {i : ℕ} {b : Period}
    {A C F : Cloud} {d : ℝ} (test : TestScale a) (hr : 1 ≤ (a.R i:ℝ))
    (hl : (run a U).spacing i ∈ Ioc (0:ℝ) (K₀ a)) (hd : 0 < d) (scale : 4*reach a i ≤ d)
    (sep : separated b a.η (A ∪ (C ∪ F))) (dom : ∀ x ∈ A ∪ (C ∪ F), x.1 ∈ b.domain)
    (far : ∀ x ∈ A, ∀ y ∈ F, d ≤ sepDist b y.1 x.1) (w : Plane) :
    let f := fun X => intensity a U i b X w
    f (A ∪ (C ∪ F)) - f (C ∪ F) = f (A ∪ C) - f C := by
  intro f
  have drop {D Y : Cloud} (sub : D ∪ Y ⊆ A ∪ (C ∪ F))
      (away : ∀ y ∈ D, reach a i < sepDist b w y.1) : f (D ∪ Y) = f Y := by
    have ag : Agree b w (reach a i) (D ∪ Y) Y := by
      rintro y ⟨v,hv⟩
      have out : y ∉ D := by
        intro hy
        rw [add_sub_right_comm] at hv
        exact (away y hy).not_ge ((b.sep_symm w y.1).trans_le ((b.sep_le y.1 w v).trans hv))
      simp only [Finset.mem_union,out,false_or]
    have sy : Y ⊆ A ∪ (C ∪ F) := Finset.subset_union_right.trans sub
    have local_eq := prelim_local test hr hl ag
      (fun _ hx _ hy => sep _ (sub hx) _ (sub hy)) (fun _ hx _ hy => sep _ (sy hx) _ (sy hy))
      (fun _ hx => dom _ (sub hx)) (fun _ hx => dom _ (sy hx))
    simp only [f,intensity,local_eq]
  by_cases away : ∀ y ∈ A, reach a i < sepDist b w y.1
  · have sub : A ∪ C ⊆ A ∪ (C ∪ F) :=
      Finset.union_subset_union (Finset.Subset.refl A) Finset.subset_union_left
    rw [drop (Y := C ∪ F) (Finset.Subset.refl _) away,drop sub away,sub_self,sub_self]
  push Not at away
  obtain ⟨x,hx,near⟩ := away
  have out : ∀ y ∈ F, reach a i < sepDist b w y.1 := by
    intro y hy
    rw [b.sep_symm]
    linarith only [far x hx y hy,b.sep_triangle y.1 w x.1,near,scale,hd]
  rw [← Finset.union_assoc A C F,Finset.union_comm (A ∪ C) F,Finset.union_comm C F]
  exact congrArg₂ (· - ·)
    (drop (by rw [Finset.union_comm F,Finset.union_assoc]) out)
    (drop (by rw [Finset.union_comm F]; exact Finset.subset_union_right) out)

private lemma Context.prior_mixed {a : Params} {U : Correction} {j : ℕ} {p q : Period}
    {ν : Channel} (c : Context a U j p q ν) (scale : ∀ i < j, 4*reach a i ≤ width a j)
    {A C F : Cloud} {b : Period}
    (sep : separated b a.η (A ∪ (C ∪ F))) (dom : ∀ x ∈ A ∪ (C ∪ F), x.1 ∈ b.domain)
    (far : ∀ x ∈ A, ∀ y ∈ F, width a j ≤ sepDist b y.1 x.1) :
    let H := prior (run a U) j b
    H (A ∪ (C ∪ F)) - H (C ∪ F) = H (A ∪ C) - H C := by
  dsimp only [prior]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ij := Finset.mem_range.mp hi
  let f := intensity a U i b
  have int (X : Cloud) : IntegrableOn (f X) b.domain := intensity_int c.valid c.cold
  have mixed : (fun w => f (A ∪ (C ∪ F)) w - f (C ∪ F) w) =
      (fun w => f (A ∪ C) w - f C w) :=
    funext (intensity_mixed c.test (c.scale.1.trans (radius_ge c.num i))
      (spacing_range c.valid c.spaced ij.le) (c.η.trans_le c.bounds.1) (scale i ij) sep dom far)
  have rate (X : Cloud) : (run a U).exitRate i b X =
      (∫ w in b.domain, f X w)/(a.R i:ℝ)^2 := rfl
  simp only [rate,← sub_div]
  rw [← integral_sub (int _) (int _),← integral_sub (int _) (int _),mixed]

theorem Context.layout_rates {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : Context a U j p q ν) (scale : ∀ i < j, 4*reach a i ≤ width a j)
    {s : Parts} {b : Period} {z : Plane}
    (h : Layout s b z a.η (width a j) (length (run a U) j)) :
    let H := prior (run a U) j b
    H s.whole = H s.ann + (H (s.D ∪ s.I)-H s.I) + (H (s.O ∪ s.F)-H s.O) := by
  have sub : (s.I ∪ s.M) ∪ (s.O ∪ s.F) ⊆ s.whole := by
    rw [Finset.union_assoc]
    exact Finset.subset_union_right
  have inner := c.prior_mixed scale (A := s.D) (C := s.I) h.sep h.dom h.farD
  have outer := c.prior_mixed scale (C := s.O) (b := b)
    (fun _ hx _ hy => h.sep _ (sub hx) _ (sub hy)) (fun _ hx => h.dom _ (sub hx)) h.farF
  dsimp only [Parts.whole,Parts.ann] at inner outer ⊢
  rw [Finset.union_assoc s.I s.M] at outer
  linarith only [inner,outer]

end Orient.Swap.End
