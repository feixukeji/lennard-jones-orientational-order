import Order.Sections

noncomputable section
open LJ Metric Set
namespace Orient.Rigid

variable {q u v : ℝ} {S : Set Plane} {z w t : Plane} {f g : Plane → Patch}

def translated (t : Plane) (B : Patch) : Patch := {B with site := B.site-t}

theorem shifted_field (ht : ∀ x, x ∈ S ↔ x+t ∈ S) (hg : Field q S w v g) :
    Field q S (w-t) v (fun x => translated t (g (x+t))) := by
  have back {x : Plane} (hx : x ∈ S) : x-t ∈ S :=
    (ht _).mpr (by simpa using hx)
  have diff (x y : Plane) : y+t-x = y-(x-t) := by abel
  have forward {x y : Plane} (h : near 1 (x-t) y) : near 1 x (y+t) :=
    ⟨fun e => h.1 (eq_sub_iff_add_eq.mpr e), by rw [diff]; exact h.2⟩
  have fit {x : Plane} {a : ℝ} (h : Fit q S x a) : Fit q S (x-t) a := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨hx, b, inj, mem, all, tests⟩ := h.good
      refine ⟨back hx, fun i => b i-t, fun _ _ e => inj (sub_left_inj.mp e),
        fun i => ⟨back (mem i).1, by simpa [near] using (mem i).2⟩, ?_, by simpa using tests⟩
      intro y hy hn
      obtain ⟨i, hi⟩ := all _ ((ht y).mp hy) (forward hn)
      exact ⟨i, sub_eq_iff_eq_add.mpr hi⟩
    · intro y hy hn
      simpa only [diff] using h.to_unit _ ((ht y).mp hy) (forward hn)
    · intro k
      obtain ⟨y, hy, hn, hd⟩ := h.from_unit k
      exact ⟨y-t, back hy, by simpa [near] using hn, by simpa using hd⟩
  have d (x y : Plane) : dist (x+t) y = dist x (y-t) := by
    rw [dist_eq_norm, dist_eq_norm, diff]
  have ball {x : Plane} (hx : x ∈ closedBall (w-t) (3*v)) : x+t ∈ closedBall w (3*v) := by
    rwa [mem_closedBall, d, ← mem_closedBall]
  unfold Field at hg ⊢
  refine ⟨rfl, ?_, ?_⟩
  · intro x hx
    have h := hg.valid _ (ball hx)
    exact ⟨fit h.1, by simpa only [translated, d] using h.2⟩
  · intro x hx y hy hd
    simpa only [translated, Patch.Match, Patch.dir, sub_sub_sub_cancel_right] using
      hg.link _ (ball hx) _ (ball hy) (by rwa [dist_add_right])

theorem match_labels (h₀ : 0 ≤ q) (hq : q ≤ 1/10000)
    (hf : Field q S z u f) (hg : Field q S w v g)
    {y : Plane} (ha : y ∈ closedBall z (3*u)) (hb : y ∈ closedBall w (3*v))
    (he : Patch.Match q (f y) (g y)) :
    ∀ x ∈ S ∩ closedBall z (3*u) ∩ closedBall w (3*v), (f x).label = (g x).label := by
  unfold Field at hf hg
  have agree : ∀ p ∈ closedBall z (3*u) ∩ closedBall w (3*v), Patch.Match q (f p) (g p) := by
    refine propagate ((convex_closedBall _ _).inter (convex_closedBall _ _))
      (h := 1/100) (by norm_num) (x := y) ⟨ha, hb⟩ he ?_
    intro p hp r hr hd hm
    exact link_square h₀ hq p (f p) p (g p) r (f r) r (g r)
      (hf.valid _ hp.1) (hg.valid _ hp.2) (hf.valid _ hr.1) (hg.valid _ hr.2)
      hd hd (by norm_num) (by norm_num)
      (hf.link _ hp.1 _ hr.1 hd) (hg.link _ hp.2 _ hr.2 hd) hm
  rintro x ⟨⟨hx, hz⟩, hw⟩
  have point {A : Patch} (h : Patch.Valid q S x A) : A.site = x := by
    by_contra ne
    linarith [site_sep (by linarith) h.1.good hx (Ne.symm ne), h.2]
  have hd := (agree x ⟨hz, hw⟩).2
  rw [← Patch.at_site] at hd
  simp only [Patch.val, point (hf.valid _ hz), point (hg.valid _ hw),
    sub_self, map_zero, add_zero] at hd
  exact lattice_sep (hd.trans_lt (by linarith))

end Orient.Rigid
