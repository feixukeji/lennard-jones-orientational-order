import Order.Sections

noncomputable section
open LJ Metric Set
namespace Orient.Rigid

open Patch

variable {q u : ℝ} {S : Set Plane} {z : Plane}

private lemma extend_patch (h₀ : 0 ≤ q) (hq : q ≤ 1/10000) (hu : 10 ≤ u)
    (good : Safe q S z u) {p y : Plane} {A : Patch} (ha : Valid q S p A)
    (hy : y ∈ closedBall z (3*u)) (hd : dist p y ≤ 1/100) :
    ∃ B, Valid q S y B ∧ Match q A B := by
  obtain ⟨w,hw,dw⟩ := next_site (by linarith) ha.1 y (by
    linarith [ha.2, dist_triangle y p A.site, dist_comm p y])
  have site : Good 1 q S w := by
    refine good w ⟨hw, mem_closedBall.mpr ?_⟩
    linarith [mem_closedBall.mp hy, dist_triangle w y z, dist_comm y w]
  obtain ⟨B,hB,hf,hm⟩ := align h₀ hq ha.1 site (by
    linarith [ha.2, dist_triangle4 w y p A.site, dist_comm p y, dist_comm y w])
  exact ⟨B, ⟨hf, by rwa [hB]⟩, hm⟩

private lemma field_center (h₀ : 0 ≤ q) (hq : q ≤ 1/10000) (hu : 10 ≤ u)
    (good : Safe q S z u) {A : Patch} (ha : Valid q S z A) :
    ∃ g, Field q S z u g ∧ g z = A := by
  obtain ⟨g,hg⟩ := spread (R := 3*u) (by linarith) (h := 1/100) (by norm_num)
    (Valid q S) (fun _ A _ B => Match q A B) ha (fun _ B _ => self_match h₀ B)
    (fun _ _ _ _ hf _ hp _ hy hd => extend_patch h₀ hq hu good (hf.valid _ hp) hy hd)
    (link_square h₀ hq)
  exact ⟨g, ⟨rfl, hg.valid, hg.link⟩, hg.start⟩

theorem field_root (h₀ : 0 ≤ q) (hq : q ≤ 1/10000) (hu : 10 ≤ u)
    (good : Safe q S z u) (hne : (S ∩ closedBall z u).Nonempty) :
    ∃ g, Field q S z u g ∧ (g z).label = 0 := by
  obtain ⟨w,hw,hw'⟩ := hne
  obtain ⟨a,ha⟩ := some_fit h₀ (by linarith)
    (good w ⟨hw, closedBall_subset_closedBall (by linarith) hw'⟩)
  have sub : closedBall z u ⊆ closedBall z (3*u) := closedBall_subset_closedBall (by linarith)
  have fill : ∀ p ∈ closedBall z u, ∃ A, Valid q S p A := by
    refine propagate (convex_closedBall _ _) (h := 1/100) (by norm_num) hw'
      ⟨⟨w,0,a⟩, ha, by norm_num⟩ ?_
    rintro p _ y hy hd ⟨A,hA⟩
    obtain ⟨B,hB,_⟩ := extend_patch h₀ hq hu good hA (sub hy) hd
    exact ⟨B,hB⟩
  obtain ⟨A,hA⟩ := fill z (mem_closedBall_self (by linarith))
  have init : Valid q S z ⟨A.site,0,A.angle⟩ := ⟨hA.1,hA.2⟩
  obtain ⟨g,hg,hz⟩ := field_center h₀ hq hu good init
  exact ⟨g, hg, by rw [hz]⟩

theorem field_seed (h₀ : 0 ≤ q) (hq : q ≤ 1/10000) (hu : 10 ≤ u)
    (good : Safe q S z u) {y : Plane} (hy : y ∈ closedBall z (3*u))
    {B : Patch} (hb : Patch.Valid q S y B) :
    ∃ g, Field q S z u g ∧ Patch.Match q (g y) B := by
  let P (x : Plane) := ∀ D, Valid q S x D → ∃ g, Field q S z u g ∧ Match q (g x) D
  have hz : z ∈ closedBall z (3*u) := mem_closedBall_self (by linarith)
  refine propagate (convex_closedBall _ _) (h := 1/100) (by norm_num) (P := P)
    hz ?_ ?_ y hy B hb
  · intro A hA
    obtain ⟨g,hg,he⟩ := field_center h₀ hq hu good hA
    exact ⟨g, hg, by rw [he]; exact self_match h₀ A⟩
  · intro p hp x hx hd ih D hD
    obtain ⟨A,hA,hDA⟩ := extend_patch h₀ hq hu good hD hp (by rwa [dist_comm])
    have hAD : Match q A D := by
      have ds : dist D.site A.site ≤ 1.3 := by
        linarith [hA.2, hD.2, dist_triangle4 D.site x p A.site, dist_comm x D.site, dist_comm p x]
      apply improve h₀ hq hA.1 hD.1 ds
      · rw [dist_comm]
        linarith [hDA.1]
      · rw [dist_comm]
        linarith [Match.close h₀ hDA (p := D.site) (by linarith)]
    obtain ⟨g,hg,hm⟩ := ih A hA
    exact ⟨g, hg, link_square h₀ hq p (g p) p A x (g x) x D
      (hg.valid _ hp) hA (hg.valid _ hx) hD hd hd (by norm_num) (by norm_num)
      (hg.link _ hp _ hx hd) hAD hm⟩

end Orient.Rigid
